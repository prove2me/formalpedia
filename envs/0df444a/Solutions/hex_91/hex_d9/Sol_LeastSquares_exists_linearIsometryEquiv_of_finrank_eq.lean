-- Prove2me | solution 1 for LeastSquares.exists_linearIsometryEquiv_of_finrank_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:57:11.056604+00:00
-- url     : https://prove2.me/submissions/0bd1eca1-b49c-40ff-bf28-4389fa1f4629

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Theorems.hex_13.hex_b9.Thm_LeastSquares_euclideanToEmpirical_empiricalToEuclidean
import Theorems.hex_c0.hex_9d.Thm_LeastSquares_empiricalToEuclidean_euclideanToEmpirical
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply


attribute [local simp] LeastSquares.euclideanToEmpirical_empiricalToEuclidean
attribute [local simp] LeastSquares.empiricalToEuclidean_euclideanToEmpirical

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hd : 0 < d) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hV : Module.finrank ℝ V = d) :
    Nonempty (V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  haveI : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (hV ▸ hd)
  -- Get an orthonormal basis for V, indexed by Fin (finrank ℝ V)
  let b := stdOrthonormalBasis ℝ V
  -- We need an equiv from Fin (finrank ℝ V) to Fin d
  have hcard : Fintype.card (Fin (Module.finrank ℝ V)) = Fintype.card (Fin d) := by
    simp only [Fintype.card_fin, hV]
  -- Reindex the basis to use Fin d, then use repr to get the isometry equivalence
  let b' := b.reindex (Fintype.equivOfCardEq hcard)
  -- b'.repr gives V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)
  exact ⟨b'.repr⟩
end LeastSquares
