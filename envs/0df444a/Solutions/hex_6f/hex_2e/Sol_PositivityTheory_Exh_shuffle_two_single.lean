-- Prove2me | solution 1 for PositivityTheory.Exh.shuffle_two_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:54:07.040068+00:00
-- url     : https://prove2.me/submissions/37f102a0-06f5-49ba-a5b6-b93d1575440a

import Definitions.hex_cc.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtDefs
import Definitions.hex_5c.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPosStatement
import Definitions.hex_25.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordOccursOfSubquotientStatement
import Definitions.hex_ee.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleOfPermStatement
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_ae.hex_85.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtShl
import Theorems.hex_ea.hex_65.Thm_PositivityTheory_Exh_interleave_nil_right
import Theorems.hex_d7.hex_92.Thm_PositivityTheory_Exh_interleave_single
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
open PositivityTheory PositivityTheory.Exh
variable {T : Type*}
namespace PositivityTheory.Exh
theorem _root_.solution {a : T} {D w : List T} (h : Zc.Comb.Shuffle [[a], D] w) :
    ∃ P Q : List T, D = P ++ Q ∧ w = P ++ a :: Q := by
  cases h with
  | cons hs hi =>
    cases hs with
    | cons hs' hi' =>
      cases hs'
      rw [interleave_nil_right hi'] at hi
      exact interleave_single hi
end PositivityTheory.Exh
