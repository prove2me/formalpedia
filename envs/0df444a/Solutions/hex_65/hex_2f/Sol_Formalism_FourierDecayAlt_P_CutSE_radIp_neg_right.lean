-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.radIp_neg_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:36:30.181953+00:00
-- url     : https://prove2.me/submissions/6223e91b-0153-483f-b435-e1f7c6781d15

import Definitions.hex_15.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSCoordAdj
import Definitions.hex_b7.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSIpInt
import Definitions.hex_f1.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CsliceContDiffAt
import Definitions.hex_df.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPAdj
import Theorems.hex_aa.hex_d0.Thm_Formalism_FourierDecayAlt_P_CutSE_rTest_neg
import Theorems.hex_ae.hex_83.Thm_Formalism_FourierDecayAlt_P_CutSE_ipF_neg_right
import Theorems.hex_6d.hex_3e.Thm_Formalism_FourierDecayAlt_P_CutSE_radIp_eq_prod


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
theorem _root_.solution {μ : Measure (Mt k r)} (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ)
    (U V : RadSp k r z z' π π') (hV : RTest V) : radIp μ U (-V) = -radIp μ U V := by
  rw [radIp_eq_prod hμ _ _ (rTest_neg hV), radIp_eq_prod hμ _ _ hV, ipF_neg_right, ← integral_neg]
  rfl
end Formalism.FourierDecayAlt.P.CutSE
