-- Prove2me | solution 1 for ChoresWMMS.wmms_ptas
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:56:14.512735+00:00
-- url     : https://prove2.me/submissions/aed76aa1-24a7-43ce-acdf-283a619046bf

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model
import Theorems.hex_15.hex_16.Thm_HochbaumShmoys_Uniform_polynomial_approximation_scheme

namespace ChoresWMMS.PTAS

open Finset HochbaumShmoys.Uniform

/-- The unfairness of an allocation from agent `i`'s view is the makespan of the corresponding
schedule on related machines (jobs `v_i(e)`, speeds `w_j`). -/
theorem unfairness_eq_makespan {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (i : Fin n)
    (A : Fin m → Fin n) : unfairness I i A = makespan (I.v i) I.w A := by
  unfold unfairness makespan machineTime
  rw [Finset.sup'_univ_eq_ciSup]
  congr 1
  ext j
  unfold Instance.cost bundle
  rw [Finset.sum_div]

end ChoresWMMS.PTAS

open ChoresWMMS HochbaumShmoys.Uniform in
theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
      ∀ i : Fin n, (∀ e, 0 < I.v i e) →
      ∀ D : (Fin m → ℝ) → (Fin n → ℝ) → Option (Fin m → Fin n), IsAllPackResolution N D →
        WMMS I i ≤ I.w i * makespan (I.v i) I.w
            (binarySearch D (I.v i) I.w (NeZero.pos n) (iterationCount n ε)) ∧
          I.w i * makespan (I.v i) I.w
            (binarySearch D (I.v i) I.w (NeZero.pos n) (iterationCount n ε)) ≤
            (1 + ε) * WMMS I i := by
  obtain ⟨N, hN, C, d, hHS⟩ := polynomial_approximation_scheme ε hε
  refine ⟨N, hN, ?_⟩
  intro n m _ I hI i hpos D hD
  have hwi : 0 < I.w i := hI.1 i
  set σ := binarySearch D (I.v i) I.w (NeZero.pos n) (iterationCount n ε) with hσ
  obtain ⟨τ, _, hτ⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin m → Fin n))
    (fun A => unfairness I i A)
  have hW : WMMS I i = I.w i * makespan (I.v i) I.w τ := by
    unfold WMMS; rw [hτ, PTAS.unfairness_eq_makespan]
  have happrox := (hHS n m (NeZero.pos n) I.w (I.v i) hI.1 hpos).1 D hD τ
  constructor
  · unfold WMMS
    apply mul_le_mul_of_nonneg_left _ hwi.le
    rw [← PTAS.unfairness_eq_makespan]
    exact Finset.inf'_le _ (Finset.mem_univ σ)
  · rw [hW]
    have := mul_le_mul_of_nonneg_left happrox hwi.le
    linarith
