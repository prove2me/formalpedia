-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.local_theorem_of_three_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:53:59.08337+00:00
-- url     : https://prove2.me/submissions/803334be-21f9-45db-a0cd-33c4b4639db8

import Definitions.hex_3a.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoremOfGoodExtensions
import Definitions.hex_3d.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalFormOfThreeInputs
import Theorems.hex_42.hex_04.Thm_Formalism_MainNotions_N_Ln34_local_form_of_three_inputs
import Theorems.hex_c3.hex_ee.Thm_Formalism_MainNotions_ElementDenominator_CongruenceModules_local_theorem_of_good_extensions


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (CA CB CK C : ℝ) (hC : 160 ≤ C)
    (hG : Adm1 D HW F Cm CA CB CK → genR D) (hL : Adm1 D HW F Cm CA CB CK → liftR D)
    (hK : Adm1 D HW F Cm CA CB CK → killR D) : IntegralityFromMetric D HW F Cm CA CB CK C :=
  fun hA => local_theorem_of_good_extensions D C hC (local_form_of_three_inputs D (hG hA) (hL hA) (hK hA))
end Formalism.MainNotions.N.Ln34
