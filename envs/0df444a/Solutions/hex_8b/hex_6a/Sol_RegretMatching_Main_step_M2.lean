-- Prove2me | solution 1 for RegretMatching.Main.step_M2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:50:05.554768+00:00
-- url     : https://prove2.me/submissions/52afd2df-9ba9-4bb6-995f-4a10bb1888d0

import Mathlib
import Definitions.hex_59.hex_e8.Def_RegretMatching_Main_Setting

open MeasureTheory ProbabilityTheory Filter Topology RegretMatching.Main

theorem solution
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (u : ι → (∀ i, S i) → ℝ) (M : ι → ℝ) (hM : ∀ i s, |u i s| ≤ M i)
    (μ : ℝ) (hμ : ∀ i, 2 * M i * ((Fintype.card (S i) : ℝ) - 1) < μ)
    (p₁ : ∀ i, S i → ℝ) (hp₁ : ∀ i, p₁ i ∈ stdSimplex ℝ (S i))
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (play : ℕ → Ω → (∀ i, S i)) (hplay : IsPlay (rmMixed u μ p₁) P play)
    (i : ι) (t w : ℕ) (ht : 1 ≤ t) (hw : 1 ≤ w) (h : Fin t → (∀ i, S i))
    (hh : P {ω | hist play t ω = h} ≠ 0) :
    ∑ p ∈ (Finset.univ : Finset (S i)).offDiag,
        regretR u h i p.1 p.2 *
          condExpHist P play h (fun ω => regretA u i (play (t + w - 1) ω) p.1 p.2)
      = μ * ∑ s : (∀ i, S i), alpha u μ P play h i w (s i) s * u i s := by
  classical
  let X := play (t + w - 1)
  let B (s : ∀ j, S j) : Set Ω := {ω | X ω = s}
  let H : Set Ω := {ω | hist play t ω = h}
  let Q : Measure Ω := P[|H]
  let q (s : ∀ j, S j) := (Q (B s)).toReal
  let T := PiMat u μ h i
  have hB (s : ∀ j, S j) : MeasurableSet (B s) := hplay.1 _ s
  haveI : IsFiniteMeasure Q := by
    first
    | infer_instance
    | constructor
      have hinv : (P H)⁻¹ ≠ ⊤ := by
        first | simpa [H] using hh | exact ENNReal.inv_ne_top.mpr hh
      change (((P H)⁻¹ • P.restrict H) Set.univ) < ⊤
      rw [Measure.smul_apply]
      change (P H)⁻¹ * (P.restrict H) Set.univ < ⊤
      first
      | exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hinv) (measure_lt_top _ _)
      | exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hinv (measure_ne_top _ _))
  have hexpand (f : (∀ j, S j) → ℝ) :
      condExpHist P play h (fun ω => f (X ω)) = ∑ s, q s * f s := by
    let g (s : ∀ j, S j) := (B s).indicator (fun _ : Ω => f s)
    have hpoint (ω : Ω) : f (X ω) = ∑ s, g s ω := by
      simp [g, B, Set.indicator_apply]
    have hg (s : ∀ j, S j) : Integrable (g s) Q :=
      (integrable_const (f s)).indicator (hB s)
    change (∫ ω, f (X ω) ∂Q) = _
    calc
      _ = ∫ ω, ∑ s, g s ω ∂Q := integral_congr_ae (Eventually.of_forall hpoint)
      _ = ∑ s, ∫ ω, g s ω ∂Q := by
        first
        | exact integral_finsetSum _ (fun s _ => hg s)
        | exact integral_finsetSum (fun s _ => hg s)
        | exact integral_finset_sum _ (fun s _ => hg s)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        dsimp only [g]
        rw [integral_indicator (hB s), setIntegral_const] <;> rfl
  have hM₀ : 0 ≤ M i := (abs_nonneg _).trans (hM i (h ⟨0, by omega⟩))
  have hcard : (1 : ℝ) ≤ Fintype.card (S i) := by
    exact_mod_cast (show 1 ≤ Fintype.card (S i) from Fintype.card_pos)
  have hlower : 0 ≤ 2 * M i * ((Fintype.card (S i) : ℝ) - 1) :=
    mul_nonneg (mul_nonneg (by norm_num) hM₀) (sub_nonneg.mpr hcard)
  have hμ₀ : μ ≠ 0 := ne_of_gt (hlower.trans_lt (hμ i))
  have hscale (a b : S i) (hab : a ≠ b) : regretR u h i a b = μ * T a b := by
    rw [show T a b = regretR u h i a b / μ from if_neg hab.symm]
    field_simp [hμ₀] <;> ring
  have hrow (a : S i) : ∑ b, T a b = 1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    have herase : ∑ b ∈ Finset.univ.erase a, T a b =
        ∑ b ∈ Finset.univ.erase a, regretR u h i a b / μ := by
      apply Finset.sum_congr rfl
      intro b hb
      exact if_neg (Finset.mem_erase.mp hb).1
    have hd : T a a = 1 - ∑ b ∈ Finset.univ.erase a, regretR u h i a b / μ := if_pos rfl
    rw [herase, hd]
    ring
  have hself (s : ∀ j, S j) : Function.update s i (s i) = s := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update, hj, Ne.symm hj]
  have hback (s : ∀ j, S j) (a : S i) :
      Function.update (Function.update s i a) i (s i) = s := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update, hj, Ne.symm hj]
  have hdiag (s : ∀ j, S j) (a : S i) : regretA u i s a a = 0 := by
    by_cases ha : s i = a
    · subst a
      simp [regretA, hself]
    · simp [regretA, ha]
  have hprofile (s : ∀ j, S j) :
      ∑ p ∈ (Finset.univ : Finset (S i)).offDiag,
          regretR u h i p.1 p.2 * (q s * regretA u i s p.1 p.2) =
        μ * ((∑ b, T (s i) b * q s * u i (Function.update s i b)) - q s * u i s) := by
    calc
      _ = μ * ∑ p ∈ (Finset.univ : Finset (S i)).offDiag,
          T p.1 p.2 * q s * regretA u i s p.1 p.2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        have hne : p.1 ≠ p.2 := by simpa [Finset.mem_offDiag] using hp
        rw [hscale _ _ hne]
        ring
      _ = μ * ∑ p : S i × S i, T p.1 p.2 * q s * regretA u i s p.1 p.2 := by
        apply congrArg (μ * ·)
        apply Finset.sum_subset (Finset.subset_univ _)
        intro p _ hp
        have heq : p.1 = p.2 := by
          by_contra hn
          exact hp (by simp [Finset.mem_offDiag, hn])
        rw [heq, hdiag, mul_zero]
      _ = μ * ∑ b, T (s i) b * q s * (u i (Function.update s i b) - u i s) := by
        apply congrArg (μ * ·)
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (s i)]
        · simp [regretA]
        · intro a _ ha
          simp [regretA, Ne.symm ha]
        · simp
      _ = _ := by
        apply congrArg (μ * ·)
        have hcost : (∑ b, T (s i) b * q s * u i s) = q s * u i s := by
          simp_rw [mul_assoc]
          rw [← Finset.sum_mul, hrow, one_mul]
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, hcost]
  let swap : ((∀ j, S j) × S i) ≃ ((∀ j, S j) × S i) :=
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := by rintro ⟨s, a⟩; simp [hback, hself]
      right_inv := by rintro ⟨s, a⟩; simp [hback, hself] }
  have hinflow : (∑ s : (∀ j, S j), ∑ b, T (s i) b * q s * u i (Function.update s i b)) =
      ∑ s : (∀ j, S j), ∑ b, T b (s i) * q (Function.update s i b) * u i s := by
    let f (p : (∀ j, S j) × S i) := T p.2 (p.1 i) * q (Function.update p.1 i p.2) * u i p.1
    simpa [Fintype.sum_prod_type, swap, f, hback, hself] using swap.sum_comp f
  have halpha (s : ∀ j, S j) : alpha u μ P play h i w (s i) s * u i s =
      (∑ b, T b (s i) * q (Function.update s i b) * u i s) - q s * u i s := by
    change ((∑ b, T b (s i) * q (Function.update s i b)) - q (Function.update s i (s i))) *
      u i s = _
    rw [hself, sub_mul, Finset.sum_mul]
  calc
    _ = ∑ p ∈ (Finset.univ : Finset (S i)).offDiag, ∑ s,
        regretR u h i p.1 p.2 * (q s * regretA u i s p.1 p.2) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [hexpand (fun s => regretA u i s p.1 p.2), Finset.mul_sum]
    _ = ∑ s, ∑ p ∈ (Finset.univ : Finset (S i)).offDiag,
        regretR u h i p.1 p.2 * (q s * regretA u i s p.1 p.2) := Finset.sum_comm
    _ = ∑ s : (∀ j, S j), μ * ((∑ b, T (s i) b * q s * u i (Function.update s i b)) -
        q s * u i s) := Finset.sum_congr rfl (fun s _ => hprofile s)
    _ = _ := by
      simp_rw [halpha]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hinflow, Finset.sum_sub_distrib]
