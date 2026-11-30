-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.module_clause_of_tools
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:05:50.350921+00:00
-- url     : https://prove2.me/submissions/fce881a6-35c2-4e4f-a741-eafe5ddf6684

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Theorems.hex_fb.hex_2b.Thm_Formalism_MainNotions_CrystallineLiftingInputs_RTool_of
import Theorems.hex_35.hex_90.Thm_Formalism_MainNotions_CrystallineLiftingInputs_RToolNum_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs
open Formalism.BasicNotions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.CrystallineLiftingInputs
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (h : ∀ (l : ℕ) [Fact l.Prime] (K LL : Loc.FinExt l) (hg : Loc.Good K 1 LL)
      [NeZero (Module.finrank ℚ_[l] ↥(Loc.K0 K))], RToolMod ((HW l).W K 1 LL hg)) :
    adm14 D HW F Cm := by
  intro l _ K LL hg _
  exact RTool_of _ (RToolNum_holds (D.loc l) (HW l) K LL hg) (h l K LL hg)
end Formalism.MainNotions.CrystallineLiftingInputs
