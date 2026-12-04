-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.rAdj_pb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:51:41.488702+00:00
-- url     : https://prove2.me/submissions/6affa157-5436-4583-be98-9fe3ebe1e814

import Definitions.hex_15.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSCoordAdj
import Definitions.hex_b7.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSIpInt
import Definitions.hex_f1.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CsliceContDiffAt
import Definitions.hex_df.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPAdj
import Theorems.hex_b8.hex_55.Thm_Formalism_FourierDecayAlt_P_CutSE_rTest_op
import Theorems.hex_aa.hex_d0.Thm_Formalism_FourierDecayAlt_P_CutSE_rTest_neg
import Theorems.hex_85.hex_70.Thm_Formalism_FourierDecayAlt_P_CutSE_pa_left
import Theorems.hex_c5.hex_8f.Thm_Formalism_FourierDecayAlt_P_CutSE_pa_right
import Theorems.hex_41.hex_9c.Thm_Formalism_FourierDecayAlt_P_CutSE_radIp_neg_left
import Theorems.hex_65.hex_2f.Thm_Formalism_FourierDecayAlt_P_CutSE_radIp_neg_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [FiniteDimensional ℂ Wp]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (X : ActualOps k r z z' π π') {μ : Measure (Mt k r)} (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ)
    (l : Fin r) : RAdj μ (mkP (X.op l 3) (-X.op l 0)) := by
  refine ⟨fun Ψ h => rTest_op X l 3 h, fun Ψ h => ?_, fun Φ Ψ h => ?_, fun Φ Ψ h => ?_⟩
  · show RTest ((-X.op l 0) Ψ)
    rw [LinearMap.neg_apply]; exact rTest_neg (rTest_op X l 0 h)
  · show radIp μ (X.op l 3 Φ) Ψ = radIp μ Φ ((-X.op l 0) Ψ)
    rw [LinearMap.neg_apply, radIp_neg_right hμ _ _ (rTest_op X l 0 h), pa_right X hμ l Φ Ψ h, neg_neg]
  · show radIp μ ((-X.op l 0) Φ) Ψ = radIp μ Φ (X.op l 3 Ψ)
    rw [LinearMap.neg_apply, radIp_neg_left hμ _ _ h, pa_left X hμ l Φ Ψ h, neg_neg]
end Formalism.FourierDecayAlt.P.CutSE
