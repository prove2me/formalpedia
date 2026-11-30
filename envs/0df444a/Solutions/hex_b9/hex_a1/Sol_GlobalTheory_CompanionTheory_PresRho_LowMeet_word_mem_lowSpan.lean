-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PresRho.LowMeet.word_mem_lowSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:19:17.700325+00:00
-- url     : https://prove2.me/submissions/c3058aad-3ba0-4810-90e9-aa6dfc27b1cc

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_27.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowSpanInfIdealLeSquareSpan
import Theorems.hex_01.hex_67.Thm_GlobalTheory_CompanionTheory_PresRho_LowMeet_canonSpan_lower_le
import Theorems.hex_04.hex_a6.Thm_GroundTheory_Automorphic_HarishChandra_closed_lower
import Theorems.hex_70.hex_d8.Thm_GroundTheory_Automorphic_HarishChandra_word_mem_canonSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Automorphic.HarishChandra GlobalTheory.CompanionTheory.PresRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho GlobalTheory.CompanionTheory.PresRho.LowMeet
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.PresRho.LowMeet
theorem _root_.solution {w : List (Fin n × Fin n)} (hw : ∀ a ∈ w, IsLower a) :
    word w ∈ lowSpan n :=
  canonSpan_lower_le _ _ (word_mem_canonSpan closed_lower w hw)
end GlobalTheory.CompanionTheory.PresRho.LowMeet
