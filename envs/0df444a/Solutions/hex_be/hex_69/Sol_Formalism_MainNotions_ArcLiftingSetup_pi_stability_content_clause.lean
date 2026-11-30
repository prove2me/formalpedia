-- Prove2me | solution 1 for Formalism.MainNotions.ArcLiftingSetup.pi_stability_content_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:10:29.871749+00:00
-- url     : https://prove2.me/submissions/5b6ae151-9ba8-451d-aa9d-03ab9c2d368e

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_9f.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DivisibilityInvariantMulLinear
import Theorems.hex_3b.hex_22.Thm_Formalism_MainNotions_ArcLiftingSetup_lemma_M_prime_hypothesis
import Theorems.hex_50.hex_db.Thm_Formalism_MainNotions_ArcLiftingSetup_killerModL_of
import Theorems.hex_52.hex_f6.Thm_Formalism_MainNotions_RamifiedCoefficientChains_lemma_M_prime_hypothesis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.ArcLiftingSetup
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.ArcLiftingSetup
theorem _root_.solution (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) {C : ℝ} (hC : 8 ≤ C) (hLev : KillerLevL D.loc D.locA HW F)
    (h : AtCaseA fun l _ K LL hG => Pi0Stable ((HW l).W K 1 LL hG)) : adm8 D HW F C :=
  lemma_M_prime_hypothesis D HW F hC hLev (killerModL_of D.loc D.locA HW F h)
end Formalism.MainNotions.ArcLiftingSetup
