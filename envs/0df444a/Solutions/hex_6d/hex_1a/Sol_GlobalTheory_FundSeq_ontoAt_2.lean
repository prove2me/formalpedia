-- Prove2me | solution 2 for GlobalTheory.FundSeq.ontoAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:27:03.639651+00:00
-- url     : https://prove2.me/submissions/744d914c-1380-47f3-8060-da0950e98584

import Mathlib
import Definitions.hex_15.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsCrisPOfIsCrisDR
import Definitions.hex_c2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsDataStatement
import Definitions.hex_c7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisOneSubFrobeniusSurjectiveStatement
import Definitions.hex_2a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalMapSurjectiveStatement
import Definitions.hex_b6.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SurjectiveHalf
import Theorems.hex_b4.hex_ac.Thm_GlobalTheory_FundSeq_ontoAt_of_core
import Theorems.hex_28.hex_57.Thm_GlobalTheory_T_bcris_one_sub_frobenius_surjective
import Theorems.hex_d9.hex_a9.Thm_GlobalTheory_T_fundamental_map_surjective
import Theorems.hex_74.hex_47.Thm_GlobalTheory_T_nonempty_localPeriodRingsData


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open GlobalTheory GlobalTheory.FundSeq
namespace GlobalTheory.FundSeq
theorem _root_.solution (l : ℕ) [Fact l.Prime] : OntoAt l := by
  obtain ⟨C⟩ := GlobalTheory.T.nonempty_localPeriodRingsData l
  exact ontoAt_of_core C (GlobalTheory.T.bcris_one_sub_frobenius_surjective l C) (GlobalTheory.T.fundamental_map_surjective l C)
end GlobalTheory.FundSeq
