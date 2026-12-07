-- Prove2me | solution 2 for GlobalTheory.St.WittT.wittExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:25:36.299207+00:00
-- url     : https://prove2.me/submissions/a62af4ed-be4e-4521-a641-588b60a0eb13

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_db.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WittExistsHolds
import Theorems.hex_b8.hex_0b.Thm_GlobalTheory_St_WittT_wittExists_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.St GlobalTheory.St.WittT
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.WittT
theorem _root_.solution : ∀ D : D7, WittExists D := wittExists_holds
end GlobalTheory.St.WittT
