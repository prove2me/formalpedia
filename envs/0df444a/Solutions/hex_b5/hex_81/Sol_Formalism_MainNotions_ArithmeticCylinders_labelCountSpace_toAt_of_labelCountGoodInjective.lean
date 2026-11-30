-- Prove2me | solution 1 for Formalism.MainNotions.ArithmeticCylinders.labelCountSpace_toAt_of_labelCountGoodInjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:02:56.857719+00:00
-- url     : https://prove2.me/submissions/6f2b13bc-1d1e-4455-a4c6-c241276986b7

import Definitions.hex_e6.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_FamilyStatementsLocal
import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Definitions.hex_c7.hex_2a.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_SqfCounts
import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders
open Formalism.BasicNotions Formalism.MainNotions Filter Topology Polynomial
variable {D : D7} {Dall Dgood : ℕ}
variable (D)
namespace Formalism.MainNotions.ArithmeticCylinders
theorem _root_.solution {D : D7} (A : AllRows D) (h : LabelCountGoodInjective A) : LabelCountSpace A.toAt := ⟨h.1, h.2.1, h.2.2.2⟩
end Formalism.MainNotions.ArithmeticCylinders
