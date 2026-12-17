-- Prove2me | solution 1 for GlobalTheory.T.crystallineForms_restriction_affineLift_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:08:17.873414+00:00
-- url     : https://prove2.me/submissions/6dfb5873-4621-49fb-b059-6c1386d6f358

import Mathlib
import Definitions.hex_04.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineFormsRestrictionAffineLiftBijective
import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_da.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineFormsRestrictionAffineLiftBijectiveStatement
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_16.hex_ac.Thm_GlobalTheory_PDForm_levLift_resMap_bij__16ac27
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Data) (Λ : Lift D) (n : ℕ) (h : ∀ U, LevE D.κ D.t D.i (n + 1) (Λ.toE.obj U)), ((((KK D.κ D.t).res (pE D.κ D.t D.i)).res (LevE D.κ D.t D.i (n + 1)).ι).resMap ((LevE D.κ D.t D.i (n + 1)).lift Λ.toE h)).Bij := by
  first | exact @GlobalTheory.PDForm.levLift_resMap_bij | exact GlobalTheory.PDForm.levLift_resMap_bij | (intros; apply GlobalTheory.PDForm.levLift_resMap_bij <;> assumption)
end _root_.GlobalTheory.T
