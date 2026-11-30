-- Prove2me | solution 1 for SeqDiagnosis.BeliefRecon.Supplement.vertex_mem_gamma
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:25:16.67298+00:00
-- url     : https://prove2.me/submissions/b6262bb4-ea26-47cb-820e-c03b0d6074d9

import Mathlib
import Definitions.hex_c9.hex_4b.Def_SeqDiagnosis_BeliefRecon_Supplement_Value

open SeqDiagnosis
open SeqDiagnosis.BeliefRecon
open SeqDiagnosis.BeliefRecon.Supplement

/-- Proof of Theorem 2, p. ec13: if `a_ii < a_ij` for all `j ≠ i`, the vertex `v_i` lies in
`Γ_{it}` for every period `t ≤ T`. -/
theorem solution {Y : Type*} [MeasurableSpace Y] {N p : ℕ}
    (M : Model Y N p) (hS : M.Standing) (hETM : M.ETM)
    (C : Costs N) (hC : C.Standing) (T : ℕ) :
    ∀ i : Fin (N + 1), (∀ j, j ≠ i → C.a i i < C.a i j) →
      ∀ t : ℕ, t ≤ T → (Pi.single i 1 : Fin (N + 1) → ℝ) ∈ Gamma M C T t i := by
        intro i hi t _
        obtain ⟨_, hpos, hint0, hintg⟩ := hS
        have hstop : ∀ j, stopValue C j (Pi.single i 1 : Fin (N + 1) → ℝ) = C.a i j := by
          intro j
          simp [stopValue, Pi.single_apply]
        have hterm : termValue C (Pi.single i 1 : Fin (N + 1) → ℝ) = C.a i i := by
          unfold termValue
          apply le_antisymm
          · exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (hstop i).le
          · apply Finset.le_inf'
            intro j _
            rw [hstop j]
            by_cases hj : j = i
            · rw [hj]
            · exact (hi j hj).le
        have hfpos : ∀ y, 0 < M.f i y := by
          intro y
          induction i using Fin.cases with
          | zero => exact hpos y
          | succ k =>
            rw [hETM k y]
            exact mul_pos (hpos y) (Real.exp_pos _)
        have hfint : ∫ y, M.f i y ∂M.μ = 1 := by
          clear hfpos hterm hstop hi
          induction i using Fin.cases with
          | zero => exact hint0
          | succ k =>
            have hμ : M.μ ≠ 0 := by
              intro h
              rw [h] at hint0
              simp at hint0
            have hI : 0 < ∫ y, Real.exp (dotProduct (M.beta k) (M.h y)) * M.f 0 y ∂M.μ := by
              rw [MeasureTheory.integral_pos_iff_support_of_nonneg
                (fun y => (mul_pos (Real.exp_pos _) (hpos y)).le) (hintg k)]
              have hs : Function.support
                  (fun y => Real.exp (dotProduct (M.beta k) (M.h y)) * M.f 0 y) = Set.univ := by
                ext y
                simpa using ((hpos y).ne')
              rw [hs]
              exact (MeasureTheory.Measure.measure_univ_pos).2 hμ
            have he : ∀ y, M.f k.succ y = Real.exp (M.normConst (M.beta k)) *
                (Real.exp (dotProduct (M.beta k) (M.h y)) * M.f 0 y) := by
              intro y
              rw [hETM k y, Real.exp_add]
              ring
            simp_rw [he]
            rw [MeasureTheory.integral_const_mul]
            unfold Model.normConst
            rw [Real.exp_neg, Real.exp_log hI]
            exact inv_mul_cancel₀ hI.ne'
        have hsum : ∀ y, ∑ l, (Pi.single i 1 : Fin (N + 1) → ℝ) l * M.f l y = M.f i y := by
          intro y
          simp [Pi.single_apply]
        have hbayes : ∀ y, bayes M.f (Pi.single i 1 : Fin (N + 1) → ℝ) y = Pi.single i 1 := by
          intro y
          funext j
          unfold bayes
          rw [hsum y]
          by_cases hj : j = i
          · subst hj
            simp [(hfpos y).ne']
          · simp [hj]
        have hval : ∀ k, valueToGo M C k (Pi.single i 1 : Fin (N + 1) → ℝ) = C.a i i := by
          intro k
          induction k with
          | zero => exact hterm
          | succ k ih =>
            have hw : waitValue M C (valueToGo M C k) (Pi.single i 1 : Fin (N + 1) → ℝ)
                = C.c i + C.a i i := by
              unfold waitValue
              simp_rw [hbayes, hsum, ih]
              rw [MeasureTheory.integral_const_mul, hfint, mul_one]
              simp [Pi.single_apply]
            show min _ _ = _
            rw [hterm, hw]
            exact min_eq_left (by linarith [hC.2 i])
        refine ⟨single_mem_stdSimplex ℝ i, ?_⟩
        unfold value
        rw [hval, hstop]
