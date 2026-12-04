-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.wach_frobenius_lattice_unramified_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:12:43.295552+00:00
-- url     : https://prove2.me/submissions/10dde2e3-31c2-442e-bf19-ad0d8a276066

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Theorems.hex_15.hex_76.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_wach_frobenius_lattice_unramified_functor
import Theorems.hex_8a.hex_f3.Thm_P2M_Formalism_MainNotions_UnusedSlot80_caseA_of_unram__92712bd70041
import Theorems.hex_ad.hex_57.Thm_Formalism_MainNotions_UnusedSlot80_neZero_finrank_max_unramified
import Theorems.hex_23.hex_ca.Thm_Formalism_MainNotions_UnusedSlot80_eq_sum_herm_smul_frame_of_inW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
open WachFrobeniusLattice
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (h : FirstFiltrationHypotheses D HW F) :
    FirstFiltrationEtale D HW F := fun l _ K LL hA _ =>
  haveI := neZero_finrank_max_unramified K
  wach_frobenius_lattice_unramified_functor (caseA_of_unram' (D.loc l) (HW l) hA.2.2 hA.1 hA.2.1) (h.2.1 l K 1 LL hA.2.2)
    (h.2.2.1 l K 1 LL hA.2.2) (h.2.2.2.1 l K 1 LL hA.2.2) (h.2.2.2.2 l K 1 LL hA.2.2).2
    (eq_sum_herm_smul_frame_of_inW (D.loc l) K LL)
end Formalism.MainNotions.UnusedSlot80
