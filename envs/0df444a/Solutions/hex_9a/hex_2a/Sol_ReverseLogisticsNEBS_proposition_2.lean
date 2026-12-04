-- Prove2me | solution 1 for ReverseLogisticsNEBS.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T20:18:28.445291+00:00
-- url     : https://prove2.me/submissions/9717e861-092f-4dc1-9322-f502d900af3e

import Mathlib
import Definitions.hex_92.hex_71.Def_ReverseLogisticsNEBS_Inst
import Theorems.hex_8d.hex_43.Thm_ReverseLogisticsNEBS_proposition_1

open MeasureTheory ProbabilityTheory ReverseLogisticsNEBS

private lemma gamma_antitone {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model N Ω) (hM : M.Standing) (t : ℕ) (ω : Ω) {u v : ℝ} (huv : u ≤ v) :
    M.gamma t ω v ≤ M.gamma t ω u := by
  have : IsMarkovKernel (M.κ t) := hM.markov t
  have : IsProbabilityMeasure (M.κ t ω) := inferInstance
  have hint : ∀ c : ℝ, Integrable (fun z : ℝ × Ω => max (z.1 - c) 0) (M.κ t ω) := fun c => by
    have hd := hM.demand_integrable t ω
    have hsub : Integrable (fun z : ℝ × Ω => z.1 - c) (M.κ t ω) := hd.sub (integrable_const c)
    exact hsub.sup (integrable_const 0)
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

theorem solution {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] (M : Model N Ω) (hM : M.Standing) (t : ℕ)
    (G : Ω → (Fin N → ℝ) → ℝ) (ω : Ω) (x : Fin N → ℝ) (hx : ∀ j : Fin N, 0 < j.val → 0 ≤ x j)
    (relaxed : Bool) (a : Inst N) (ha : Inst.Feas relaxed x a) :
    (∀ j, 0 ≤ a.semiReduce.uniReduce.XE j ∧ 0 ≤ a.semiReduce.uniReduce.XR j ∧
      0 ≤ a.semiReduce.uniReduce.X j) ∧
    (∀ j, (a.semiReduce.uniReduce.XE j = 0 ∧ a.semiReduce.uniReduce.X j = 0) ∨
      a.semiReduce.uniReduce.XR j = 0) ∧
    (∀ j, a.semiReduce.uniReduce.XR j ≤ a.semiReduce.XR j ∧ a.semiReduce.XR j ≤ a.XR j ∧
      a.semiReduce.uniReduce.X j ≤ a.semiReduce.X j ∧ a.semiReduce.X j ≤ a.X j) ∧
    Inst.Feas relaxed x a.semiReduce.uniReduce ∧
    (∀ d, Inst.next x a.semiReduce.uniReduce d = Inst.next x a.semiReduce d) ∧
    (M.RevRegNonneg →
      M.instObj t G ω x a.semiReduce.uniReduce ≤ M.instObj t G ω x a.semiReduce) ∧
    (M.RevRegNonneg → (∃ j, 0 < a.semiReduce.XR j ∧ 0 < a.semiReduce.X j ∧ 0 < M.cR j) →
      M.instObj t G ω x a.semiReduce.uniReduce < M.instObj t G ω x a.semiReduce) := by
  have hp1 := proposition_1 M hM t G ω x hx relaxed a ha
  rcases hp1 with ⟨hâ_nn, hâ_semi, hâ_le, hâ_feas, _, _, _⟩
  set â := a.semiReduce
  set ã := â.uniReduce
  set m : Fin N → ℝ := fun j => min (â.XR j) (â.X j)
  have hm_nn : ∀ j, 0 ≤ m j := fun j => le_min (hâ_nn j).2.1 (hâ_nn j).2.2
  have hã_XE : ∀ j, ã.XE j = â.XE j := fun _ => rfl
  have hã_XR : ∀ j, ã.XR j = â.XR j - m j := fun j => by
    change max (â.XR j - â.X j) 0 = â.XR j - min (â.XR j) (â.X j)
    rcases le_total (â.XR j) (â.X j) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; linarith
    · rw [min_eq_right h, max_eq_left (by linarith)]
  have hã_X : ∀ j, ã.X j = â.X j - m j := fun j => by
    change max (â.X j - â.XR j) 0 = â.X j - min (â.XR j) (â.X j)
    rcases le_total (â.XR j) (â.X j) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]; linarith
  have h1 : ∀ j, 0 ≤ ã.XE j ∧ 0 ≤ ã.XR j ∧ 0 ≤ ã.X j := fun j =>
    ⟨(hâ_nn j).1, le_max_right _ _, le_max_right _ _⟩
  have h2 : ∀ j, (ã.XE j = 0 ∧ ã.X j = 0) ∨ ã.XR j = 0 := fun j => by
    rcases hâ_semi j with hE | hR
    · rcases le_total (â.XR j) (â.X j) with h | h
      · right; change max (â.XR j - â.X j) 0 = 0; exact max_eq_right (by linarith)
      · left; exact ⟨hE, by change max (â.X j - â.XR j) 0 = 0; exact max_eq_right (by linarith)⟩
    · right
      change max (â.XR j - â.X j) 0 = 0
      exact max_eq_right (by linarith [(hâ_nn j).2.2])
  have h3 : ∀ j, ã.XR j ≤ â.XR j ∧ â.XR j ≤ a.XR j ∧ ã.X j ≤ â.X j ∧ â.X j ≤ a.X j := fun j =>
    ⟨by linarith [hã_XR j, hm_nn j], (hâ_le j).2, by linarith [hã_X j, hm_nn j], le_rfl⟩
  have h4 : Inst.Feas relaxed x ã := by
    rcases hâ_feas with ⟨_, _, _, hXE_up, hXR0, hXRi, hX_up⟩
    refine ⟨fun j => (h1 j).1, fun j => (h1 j).2.1, fun j => (h1 j).2.2, ?_, ?_, ?_, ?_⟩
    · exact hXE_up
    · intro j hj
      exact (h3 j).1.trans (hXR0 j hj)
    · intro i j hij
      exact (h3 i).1.trans (hXRi i j hij)
    · intro i j hij
      have horig := hX_up i j hij
      cases relaxed with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at horig ⊢
        linarith [(h3 j).2.2.1, (h3 i).1, hã_XE i, hã_XE j]
      | true =>
        simp only [↓reduceIte] at horig ⊢
        linarith [hã_XR j, hã_X j, (h3 i).1, hã_XE i, hã_XE j]
  have h5 : ∀ d, Inst.next x ã d = Inst.next x â d := fun d => by
    funext j
    unfold Inst.next Inst.below
    have hsub : ã.X j - ã.XR j = â.X j - â.XR j := by linarith [hã_X j, hã_XR j]
    by_cases h0 : 0 < j.val
    · have hsub' : ã.X ⟨j.val - 1, by omega⟩ - ã.XR ⟨j.val - 1, by omega⟩ =
          â.X ⟨j.val - 1, by omega⟩ - â.XR ⟨j.val - 1, by omega⟩ := by
        linarith [hã_X ⟨j.val - 1, by omega⟩, hã_XR ⟨j.val - 1, by omega⟩]
      simp only [h0, ↓reduceDIte]
      linarith [hã_XE j, hã_XE ⟨j.val - 1, by omega⟩]
    · simp only [h0, ↓reduceDIte]
      linarith [hã_XE j]
  have hobj_diff : M.instObj t G ω x ã - M.instObj t G ω x â =
      -(∑ j, M.cR j * m j) +
      (M.gamma t ω (firstLoc x + firstLoc ã.XE - firstLoc ã.XR) -
        M.gamma t ω (firstLoc x + firstLoc â.XE - firstLoc â.XR)) := by
    unfold Model.instObj
    have hcont : ∫ z, G z.2 (Inst.next x ã z.1) ∂(M.κ t ω) =
        ∫ z, G z.2 (Inst.next x â z.1) ∂(M.κ t ω) := by
      congr 1; funext z; rw [h5 z.1]
    rw [hcont]
    have hsum : ∑ j, ((M.kE j + M.h j) * ã.XE j + (M.kR j - M.h j) * ã.XR j + M.k j * ã.X j + M.H j * x j) -
        ∑ j, ((M.kE j + M.h j) * â.XE j + (M.kR j - M.h j) * â.XR j + M.k j * â.X j + M.H j * x j) =
        -(∑ j, M.cR j * m j) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold Model.cR
      rw [hã_XE j, hã_XR j, hã_X j]
      ring
    linarith
  have hgamma : M.gamma t ω (firstLoc x + firstLoc ã.XE - firstLoc ã.XR) ≤
      M.gamma t ω (firstLoc x + firstLoc â.XE - firstLoc â.XR) := by
    apply gamma_antitone M hM t ω
    have hfl : firstLoc ã.XR ≤ firstLoc â.XR := by
      unfold firstLoc
      split_ifs with h
      · exact (h3 ⟨0, h⟩).1
      · exact le_rfl
    have hflE : firstLoc ã.XE = firstLoc â.XE := rfl
    linarith
  have h6 : M.RevRegNonneg → M.instObj t G ω x ã ≤ M.instObj t G ω x â := fun hcR => by
    have hsum_nn : 0 ≤ ∑ j, M.cR j * m j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hcR j) (hm_nn j)
    linarith
  have h7 : M.RevRegNonneg → (∃ j, 0 < â.XR j ∧ 0 < â.X j ∧ 0 < M.cR j) →
      M.instObj t G ω x ã < M.instObj t G ω x â := fun hcR ⟨j₀, hR0, hX0, hcR0⟩ => by
    have hsum_pos : 0 < ∑ j, M.cR j * m j :=
      Finset.sum_pos' (fun j _ => mul_nonneg (hcR j) (hm_nn j))
        ⟨j₀, Finset.mem_univ j₀, mul_pos hcR0 (lt_min hR0 hX0)⟩
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
