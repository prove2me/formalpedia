-- Prove2me | solution 2 for GlobalTheory.T.dDeRham_eq_dCris_of_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:44:37.492483+00:00
-- url     : https://prove2.me/submissions/4370d545-54c7-425f-b898-048572bf0ce7

import Mathlib
import Definitions.hex_5d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DDeRhamEqDCrisOfUnramified
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_fd.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DDeRhamEqDCrisOfUnramifiedStatement
import Theorems.hex_1a.hex_1b.Thm_GlobalTheory_FontaineAdmissibility_intersectionNumber_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, Formalism.MainNotions.TruncatedSeriesCountingBounds.adm15 D := by
  first | exact @GlobalTheory.FontaineAdmissibility.intersectionNumber_baseChange | exact GlobalTheory.FontaineAdmissibility.intersectionNumber_baseChange | (intros; apply GlobalTheory.FontaineAdmissibility.intersectionNumber_baseChange <;> assumption)
end _root_.GlobalTheory.T
