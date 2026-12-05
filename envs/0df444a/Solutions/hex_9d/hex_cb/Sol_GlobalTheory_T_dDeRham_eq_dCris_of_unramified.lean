-- Prove2me | solution 1 for GlobalTheory.T.dDeRham_eq_dCris_of_unramified
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:11:23.56464+00:00
-- url     : https://prove2.me/submissions/9839c3fa-1bdc-49f7-bfbe-e3719e75524f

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
theorem solution : ∀ D : D7, Formalism.MainNotions.TruncatedSeriesCountingBounds.adm15 D := by
  first | exact @GlobalTheory.FontaineAdmissibility.intersectionNumber_baseChange | exact GlobalTheory.FontaineAdmissibility.intersectionNumber_baseChange | (intros; apply GlobalTheory.FontaineAdmissibility.intersectionNumber_baseChange <;> assumption)
