-- Prove2me | solution 1 for GlobalTheory.NegModel.eq_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:30:25.634231+00:00
-- url     : https://prove2.me/submissions/d210b6ae-06fe-4245-964a-315a91c4aa5f

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_fc.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsDiscreteSeriesNegSignatureOfIsDiscreteSeriesStatement
import Definitions.hex_bd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwistStatement
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_fd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNegatedSpaceDiscreteSeriesModelTransport
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm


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
open Classical
namespace GlobalTheory.NegModel
theorem _root_.solution (v : (negM M).Vec) (τ : D.what₂.Tau) (w : (negM M).sm τ) :
    (fun ρ => smEquiv M θ hθ ρ (Function.update v τ w ρ)) = Function.update (fun ρ => smEquiv M θ hθ ρ (v ρ)) τ (smEquiv M θ hθ τ w) :=
  funext fun ρ => Function.apply_update (fun ρ (u : (negM M).sm ρ) => smEquiv M θ hθ ρ u) v τ w ρ
end GlobalTheory.NegModel
