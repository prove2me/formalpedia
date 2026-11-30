-- Prove2me | solution 1 for Formalism.MainNotions.ArithmeticCylinders.admissibleDeficitAt_toAt_of_adm2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:06:03.388922+00:00
-- url     : https://prove2.me/submissions/bae7106a-30a4-4040-8443-d2cd439e201b

import Definitions.hex_e6.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_FamilyStatementsLocal
import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Definitions.hex_c7.hex_2a.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_SqfCounts
import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
import Theorems.hex_b5.hex_81.Thm_Formalism_MainNotions_ArithmeticCylinders_labelCountSpace_toAt_of_labelCountGoodInjective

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
theorem _root_.solution {D : D7} (A : AllRows D) {n₀ : ℕ} {Alev C₃ c₃ cb CL : ℝ} (h : Adm2 D A n₀ Alev C₃ c₃ cb CL) :
    Adm2At D A.toAt n₀ Alev C₃ c₃ cb CL := ⟨h.1, h.2.1, labelCountSpace_toAt_of_labelCountGoodInjective A h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
end Formalism.MainNotions.ArithmeticCylinders
