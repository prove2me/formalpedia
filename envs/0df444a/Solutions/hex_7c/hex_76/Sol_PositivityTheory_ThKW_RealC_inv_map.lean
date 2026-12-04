-- Prove2me | solution 1 for PositivityTheory.ThKW.RealC.inv_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:21:40.519598+00:00
-- url     : https://prove2.me/submissions/171989b6-19ec-4167-ab92-904222820b78

import Mathlib
import Definitions.hex_ee.hex_49.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsBis
import Definitions.hex_0c.hex_d5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousTheta
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.RealC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.ThKW.RealC
theorem _root_.solution {σ : E →ₐ[F] E} (τ : E →+* ℂ) {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (hJ : IsHermND σ J) : (J.map τ)⁻¹ = J⁻¹.map τ := by
  refine inv_eq_right_inv ?_
  rw [← Matrix.map_mul, mul_nonsing_inv _ hJ.2.isUnit, Matrix.map_one _ (map_zero _) (map_one _)]
end PositivityTheory.ThKW.RealC
