-- Prove2me | solution 2 for GlobalTheory.T.heisenberg_preserves_schwartz_bruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:43:26.438301+00:00
-- url     : https://prove2.me/submissions/e31148c8-23b9-4901-8656-dc1ede30185c

import Mathlib
import Definitions.hex_dc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergPreservesSchwartzBruhat
import Mathlib
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_7d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergPreservesSchwartzBruhatStatement
import Theorems.hex_17.hex_17.Thm_GlobalTheory_FinHeis_heisFin_mem_SB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.FinHeis
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (ψ : AddChar (AF F) ℂ), Continuous ψ → ∀ (a b : κ → Af F), ∀ g ∈ SB (κ → Af F), heisFin F ψ a b g ∈ SB (κ → Af F) := by
  first | exact @GlobalTheory.FinHeis.heisFin_mem_SB | exact GlobalTheory.FinHeis.heisFin_mem_SB | (intros; apply GlobalTheory.FinHeis.heisFin_mem_SB <;> assumption)
end _root_.GlobalTheory.T
