-- Prove2me | solution 1 for GlobalTheory.T.conjGenerators_mem_framePrimes_trueColumns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:42:38.729348+00:00
-- url     : https://prove2.me/submissions/a924a9a5-6bba-4a0f-b1cb-4cdcd46f9912

import Mathlib
import Definitions.hex_8a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjGeneratorsMemFramePrimesTrueColumns
import Definitions.hex_d3.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldTies
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_a9.hex_20.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LargeFor
import Definitions.hex_86.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjGeneratorsMemFramePrimesTrueColumnsStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_32.hex_8d.Thm_GlobalTheory_AtMember_conj_gen_mem_frame
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_MemLoc_TateTwist_full


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Theta GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.AtMember
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : Bl.ColW B f T) (Z : w.Lt) (t : Bl.ColT w Z), HalfAt (Formalism.L2.Herm.toErrXS t.full.1) (Fr.at (w.st Z) f) := by
  first | exact @GlobalTheory.AtMember.conj_gen_mem_frame | exact GlobalTheory.AtMember.conj_gen_mem_frame | (intros; apply GlobalTheory.AtMember.conj_gen_mem_frame <;> assumption)
end _root_.GlobalTheory.T
