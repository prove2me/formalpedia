-- Prove2me | solution 2 for GlobalTheory.T.gamma_sub_one_div_uniformiser_at_letter_of_conclusions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:56:30.291558+00:00
-- url     : https://prove2.me/submissions/dcc0c045-74e9-4013-ac08-99f5ee7fa0c6

import Mathlib
import Definitions.hex_bb.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaSubOneDivUniformiserAtLetterOfConclusions
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_c7.hex_8c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SemisimpleLetterIffForallMem
import Definitions.hex_ae.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaSubOneDivUniformiserAtLetterOfConclusionsStatement
import Theorems.hex_ad.hex_38.Thm_GlobalTheory_adm18_of_N1used


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), Formalism.MainNotions.DeltaInvariantLattices.DeltaInvariantNormBound D HW F Cm → Formalism.MainNotions.RamifiedCoefficientChains.adm18 D HW F := by
  first | exact @GlobalTheory.adm18_of_N1used | exact GlobalTheory.adm18_of_N1used | (intros; apply GlobalTheory.adm18_of_N1used <;> assumption)
end _root_.GlobalTheory.T
