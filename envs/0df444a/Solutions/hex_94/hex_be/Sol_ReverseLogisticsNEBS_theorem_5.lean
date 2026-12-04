-- Prove2me | solution 1 for ReverseLogisticsNEBS.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T20:25:11.496323+00:00
-- url     : https://prove2.me/submissions/343285f3-ab96-48be-8641-627a941fb373

import Mathlib
import Definitions.hex_e5.hex_10.Def_ReverseLogisticsNEBS_comps

open MeasureTheory ProbabilityTheory ReverseLogisticsNEBS

private lemma gamma_antitone {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model N Ω) (hM : M.Standing) (t : ℕ) (ω : Ω) {u v : ℝ} (huv : u ≤ v) :
    M.gamma t ω v ≤ M.gamma t ω u := by
  have : IsMarkovKernel (M.κ t) := hM.markov t
  have : IsProbabilityMeasure (M.κ t ω) := inferInstance
  have hint : ∀ c : ℝ, Integrable (fun z : ℝ × Ω => max (z.1 - c) 0) (M.κ t ω) := fun c => by
    have hd := hM.demand_integrable t ω
    exact (hd.sub (integrable_const c)).sup (integrable_const 0)
  have hmono : ∫ z, max (z.1 - v) 0 ∂(M.κ t ω) ≤ ∫ z, max (z.1 - u) 0 ∂(M.κ t ω) := by
    apply integral_mono (hint v) (hint u)
    intro z
    exact max_le_max_right 0 (by linarith)
  have hcoef : 0 ≤ M.p + M.Hext 0 := by
    unfold Model.Hext
    split_ifs with h
    · linarith [hM.p_nonneg, hM.H_nonneg ⟨0, h⟩]
    · linarith [hM.p_nonneg]
  unfold Model.gamma
  have hmul : (M.p + M.Hext 0) * ∫ z, max (z.1 - v) 0 ∂(M.κ t ω) ≤
      (M.p + M.Hext 0) * ∫ z, max (z.1 - u) 0 ∂(M.κ t ω) :=
    mul_le_mul_of_nonneg_left hmono hcoef
  linarith

private lemma fMinus_antitone {f : ℝ → ℝ} (hmin : HasMin f) : Antitone (fMinus f) := by
  rcases hmin with ⟨S, hS⟩
  intro x y hxy
  unfold fMinus
  have hsub : f '' Set.Iic x ⊆ f '' Set.Iic y :=
    Set.image_mono (fun z hz => le_trans hz hxy)
  have hne : (f '' Set.Iic x).Nonempty := ⟨f x, x, Set.mem_Iic.mpr le_rfl, rfl⟩
  have hbdd : BddBelow (f '' Set.Iic y) := ⟨f S, by rintro _ ⟨z, _, rfl⟩; exact hS z⟩
  have hle : sInf (f '' Set.Iic y) ≤ sInf (f '' Set.Iic x) := csInf_le_csInf hbdd hne hsub
  linarith

private lemma fPlus_eq_min_of_le {f : ℝ → ℝ} {S x : ℝ} (hS : ∀ z, f S ≤ f z) (hxS : x ≤ S) :
    fPlus f x = f S := by
  unfold fPlus
  apply le_antisymm
  · exact csInf_le ⟨f S, by rintro _ ⟨z, _, rfl⟩; exact hS z⟩ ⟨S, hxS, rfl⟩
  · exact le_csInf ⟨f S, ⟨S, hxS, rfl⟩⟩ (by rintro _ ⟨z, _, rfl⟩; exact hS z)

private lemma supArgmin_le_add_antitone {g h : ℝ → ℝ} (hh : Antitone h)
    (hu_min : HasMin (fun Y => h Y + fPlus g Y)) :
    supArgmin g ≤ supArgmin (fun Y => h Y + fPlus g Y) := by
  unfold supArgmin
  apply sSup_le
  rintro _ ⟨S, hS, rfl⟩
  rcases hu_min with ⟨R, hR⟩
  rcases le_total S R with hSR | hRS
  · have hSR' : (S : EReal) ≤ (R : EReal) := EReal.coe_le_coe_iff.mpr hSR
    exact hSR'.trans (le_sSup ⟨R, hR, rfl⟩)
  · have hS_mem : S ∈ argminSet (fun Y => h Y + fPlus g Y) := by
      intro Y
      have hfpR : fPlus g R = g S := fPlus_eq_min_of_le hS hRS
      have hfpS : fPlus g S = g S := fPlus_eq_min_of_le hS le_rfl
      have hhle : h S ≤ h R := hh hRS
      have hRY := hR Y
      linarith
    exact le_sSup ⟨S, hS_mem, rfl⟩

theorem solution {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] (M : Model N Ω) (hM : M.Standing) (hcR : M.RevRegNonneg)
    (T : ℕ) (fT : Fin N → Ω → ℝ → ℝ) (hfT : ∀ j ω, ConvexOn ℝ Set.univ (fT j ω)) (t : ℕ)
    (ht : 1 ≤ t) (htT : t ≤ T) (hnd : M.Nondeg T fT t) :
    ∀ j ω, M.St T fT t ω j ≤ M.SRt T fT t ω j := by
  intro j ω
  have hnd_j := hnd t le_rfl htT j ω
  unfold Model.St Model.SRt
  by_cases hj0 : j.val = 0
  · have hu_eq : M.uT T fT t j ω =
        fun Y => (M.gamma t ω Y - M.cR j * Y) + fPlus (M.gT T fT t j ω) Y := by
      funext Y
      simp [Model.uT, Model.uF, Model.gT, hj0]
    have hh : Antitone (fun Y => M.gamma t ω Y - M.cR j * Y) := by
      intro x y hxy
      have hg := gamma_antitone M hM t ω hxy
      have hm := mul_le_mul_of_nonneg_left hxy (hcR j)
      linarith
    rw [hu_eq]
    exact supArgmin_le_add_antitone hh (by rw [← hu_eq]; exact hnd_j.2.1)
  · have hprev_lt : j.val - 1 < N := lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
    have hnd_prev := hnd t le_rfl htT ⟨j.val - 1, hprev_lt⟩ ω
    have hu_eq : M.uT T fT t j ω =
        fun Y => (-M.cR j * Y + fMinus (M.gT T fT t ⟨j.val - 1, hprev_lt⟩ ω) Y) +
          fPlus (M.gT T fT t j ω) Y := by
      funext Y
      simp only [Model.uT, Model.uF, Model.gT, hj0, ↓reduceDIte]
      ring
    have hh : Antitone (fun Y => -M.cR j * Y + fMinus (M.gT T fT t ⟨j.val - 1, hprev_lt⟩ ω) Y) := by
      intro x y hxy
      have hm := mul_le_mul_of_nonneg_left hxy (hcR j)
      have hfm := fMinus_antitone hnd_prev.1 hxy
      linarith
    rw [hu_eq]
    exact supArgmin_le_add_antitone hh (by rw [← hu_eq]; exact hnd_j.2.1)
