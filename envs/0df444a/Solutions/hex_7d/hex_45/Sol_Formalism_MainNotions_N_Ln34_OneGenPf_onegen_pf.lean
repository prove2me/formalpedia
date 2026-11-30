-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.OneGenPf.onegen_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:48:14.717363+00:00
-- url     : https://prove2.me/submissions/859c062f-dd06-4c54-9386-278ec0c05f49

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_40.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_OneGenPf
import Theorems.hex_58.hex_a4.Thm_Formalism_MainNotions_LiftingTheory_liftb_HOne_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.OneGenPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34.OneGenPf
theorem _root_.solution : Formalism.MainNotions.N.Ln34.OneGenStep := by
  intro D HW F Cm CA CB CK _ l _ _ K LL hG
  obtain ⟨-, -, e, -, hspan, hφ, hγ⟩ := Formalism.MainNotions.LiftingTheory.liftb_HOne_holds D HW F l K 1 LL hG
  exact ⟨e, hspan, hφ, hγ⟩
end Formalism.MainNotions.N.Ln34.OneGenPf
