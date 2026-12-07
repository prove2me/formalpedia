-- Prove2me | solution 2 for GlobalTheory.T.wach_lattice_expansion_at_low_level_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:12:23.508601+00:00
-- url     : https://prove2.me/submissions/9ecb5c3b-88b0-43c6-8014-89855f537ae6

import Mathlib
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionAtLowLevelPoints
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_86.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionAtLowLevelPointsStatement
import Theorems.hex_36.hex_30.Thm_GlobalTheory_NL_LatLevel_lattice_at_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), P4 D HW F Cm := by
  first | exact @GlobalTheory.NL.LatLevel.lattice_at_level | exact GlobalTheory.NL.LatLevel.lattice_at_level | (intros; apply GlobalTheory.NL.LatLevel.lattice_at_level <;> assumption)
end _root_.GlobalTheory.T
