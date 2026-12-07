-- Prove2me | solution 1 for GlobalTheory.NegModel.smTEquiv_symm_tprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:11:51.122283+00:00
-- url     : https://prove2.me/submissions/b6029e45-9cd2-4149-8fae-abc24f20fb5a

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_fc.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsDiscreteSeriesNegSignatureOfIsDiscreteSeriesStatement
import Definitions.hex_bd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwistStatement
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_fd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNegatedSpaceDiscreteSeriesModelTransport
import Theorems.hex_28.hex_79.Thm_GlobalTheory_NegModel_smTEquiv_tprod
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.NegModel
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (θ : InfFam D) (hθ : IsInfFam θ)
namespace GlobalTheory.NegModel
theorem _root_.solution (v : M.Vec) :
    (smTEquiv M θ hθ).symm (PiTensorProduct.tprod ℂ v) = PiTensorProduct.tprod ℂ fun τ => (smEquiv M θ hθ τ).symm (v τ) := by
  rw [LinearEquiv.symm_apply_eq, smTEquiv_tprod]
  exact congrArg (PiTensorProduct.tprod ℂ) (funext fun τ => (LinearEquiv.apply_symm_apply (smEquiv M θ hθ τ) (v τ)).symm)
end GlobalTheory.NegModel
