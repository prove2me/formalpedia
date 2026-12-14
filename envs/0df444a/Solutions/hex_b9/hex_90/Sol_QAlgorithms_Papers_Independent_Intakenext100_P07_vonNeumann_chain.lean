-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P07.vonNeumann_chain
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:34.71705+00:00
-- url     : https://prove2.me/submissions/298e322c-9bb4-4e94-803f-424af2df3e18

import Definitions.hex_a9.hex_94.Def_QAlgorithms_Papers_Independent_Intakenext100_P07

noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P07
open scoped BigOperators Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator Topology

attribute [local instance] Classical.propDecidable Classical.decEq

private lemma vnEntropy_reindex {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (r : paperMat I) (hr : r.IsHermitian) :
    vnEntropy (Matrix.reindex e e r) = vnEntropy r := by
  let φ : paperMat I →⋆ₐ[ℝ] paperMat J :=
    { (Matrix.reindexAlgEquiv ℝ ℂ e).toAlgHom with map_star' := fun _ => rfl }
  have hφ : Continuous φ := φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have htr (M : paperMat I) : (φ M).trace = M.trace :=
    e.symm.sum_comp (fun i => M i i)
  let f := fun x : ℝ => x * Real.logb 2 x
  change -(cfc f (φ r)).trace.re = -(cfc f r).trace.re
  rw [← φ.map_cfc f r (Matrix.finite_real_spectrum.continuousOn f) hφ
    hr.isSelfAdjoint (hr.isSelfAdjoint.map φ), htr]

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

theorem solution [Nonempty A] [Nonempty B] [Nonempty C] (r : paperMat ((A × B) × C))
    (hr : IsDensityMatrix r) : conditionalVN r = conditionalVN (paperRegroup r)+conditionalVN (paperMarginalBC r) := by
  have hABC : vnEntropy (paperRegroup r) = vnEntropy r :=
    vnEntropy_reindex (Equiv.prodAssoc A B C) r hr.1.isHermitian
  have hC : traceLeft (paperMarginalBC r) = traceLeft r := by
    ext c c'
    simp only [paperMarginalBC, traceLeft, Matrix.of_apply, paperRegroup, Fintype.sum_prod_type]
    exact Finset.sum_comm
  unfold conditionalVN
  rw [hABC, hC, ← paperMarginalBC, sub_add_sub_cancel]

end
