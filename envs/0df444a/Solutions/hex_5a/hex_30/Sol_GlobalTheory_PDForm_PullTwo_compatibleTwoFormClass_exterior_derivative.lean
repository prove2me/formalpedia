-- Prove2me | solution 1 for GlobalTheory.PDForm.PullTwo.compatibleTwoFormClass_exterior_derivative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:51:28.523225+00:00
-- url     : https://prove2.me/submissions/5f1ecffe-f146-4c42-b09f-267b03b00d3c

import Mathlib
import Definitions.hex_11.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JoinedPre
import Definitions.hex_aa.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftFormsBijectiveDegreeOneTwoStatement
import Definitions.hex_bb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamDegreeTwoClassPullbackOfCoboundary
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_36.hex_0a.Thm_GlobalTheory_CechDR_SemiHom_mOm_dOne
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.PullTwo
variable {D : Data} (Λ : Lift D)
namespace GlobalTheory.PDForm.PullTwo
theorem _root_.solution (U : AffOp D.X) (ω : Ω[Sec D.s U.unop.1⁄D.R]) :
    j2 Λ U (dOne D.R _ ω) = kd1 D.R (Λ.L.obj U).δ (j1 Λ U ω) := by
  show (Submodule.Quotient.mk ((Λ.semi U).mOm 2 (dOne D.R _ ω)) : K D.R (Λ.L.obj U).δ 2) =
    kd1 D.R (Λ.L.obj U).δ (Submodule.Quotient.mk ((Λ.semi U).m1 ω))
  rw [SemiHom.mOm_dOne, divPowerCompatOneFormDerivative_mk]
end GlobalTheory.PDForm.PullTwo
