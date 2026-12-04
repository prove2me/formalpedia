-- Prove2me | solution 1 for GlobalTheory.T.abelianScheme_laws_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:36:46.565493+00:00
-- url     : https://prove2.me/submissions/face7339-2dcf-41cf-8cab-211cba47b3f2

import Mathlib
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditionalStatement
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Laws ∧ Laws2 := by
  first | exact @GlobalTheory.abelianSchemeLaws_all | exact GlobalTheory.abelianSchemeLaws_all | (intros; apply GlobalTheory.abelianSchemeLaws_all <;> assumption)
end _root_.GlobalTheory.T
