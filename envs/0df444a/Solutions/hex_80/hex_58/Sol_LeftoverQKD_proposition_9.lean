-- Prove2me | solution 1 for LeftoverQKD.proposition_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:37:41.377391+00:00
-- url     : https://prove2.me/submissions/7b1c84ce-b286-4a1b-8abb-5b0c900aae97

import Mathlib
import Definitions.hex_25.hex_19.Def_LeftoverQKD_Sampling

open scoped ENNReal

set_option autoImplicit false

open LeftoverQKD

/-- **Proposition 9** (arXiv:2609.38306v1, p. 22). Let `Z = (Z_1, …, Z_m)` be binary random variables
with an arbitrary law `P` on `{0,1}^m` (`m = k + n`) and let `Π` be a uniformly random `k`-subset of
`[m]`, independent of `Z` (the joint law is `P ⊗ uniform`). Then
`Pr[(1/k) Σ_{i∈Π} Z_i < Q_tol and (1/n) Σ_{i∉Π} Z_i ≥ Q_tol + ν] ≤ ε_pe(ν)` (B2). -/
theorem solution (k n : ℕ) (Qtol ν : ℝ) (P : PMF (Fin (k + n) → Bool)) :
    (P.bind fun z => (uniformSubset k n).map fun s => (z, s)).toOuterMeasure
        {p | failEvent k n Qtol ν p.1 p.2.1} ≤ epsPe k n Qtol ν := by
  rw [PMF.toOuterMeasure_bind_apply]
  have hz : ∀ z : Fin (k + n) → Bool,
      ((uniformSubset k n).map fun s => (z, s)).toOuterMeasure
        {p | failEvent k n Qtol ν p.1 p.2.1} = failProb k n Qtol ν z := by
    intro z
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  simp_rw [hz]
  calc ∑' z, P z * failProb k n Qtol ν z ≤ ∑' z, P z * epsPe k n Qtol ν := by
        refine ENNReal.tsum_le_tsum (fun z => ?_)
        gcongr
        exact le_iSup (fun z => failProb k n Qtol ν z) z
    _ = epsPe k n Qtol ν := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
