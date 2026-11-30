-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.PContractBij.fixed_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:58:03.569341+00:00
-- url     : https://prove2.me/submissions/106c9531-2fd1-4cde-93ca-8ceec344228d

import Definitions.hex_22.hex_df.Def_Formalism_FrobeniusContraction_Statement
import Definitions.hex_12.hex_cd.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_ContractBij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.PContractBij
variable {R P : Type} [CommRing R] [AddCommGroup P] [Module R P] (I : Ideal R)
variable {I}
namespace Formalism.WachCohomologyFacts.PContractBij
theorem _root_.solution (f : P →+ P)
    (hf : ∀ k : ℕ, ∀ x ∈ (I ^ k • ⊤ : Submodule R P), f x ∈ (I ^ (k + 1) • ⊤ : Submodule R P))
    (d : P) (hd : f d = d) : ∀ k : ℕ, d ∈ (I ^ k • ⊤ : Submodule R P)
  | 0 => by simp
  | k + 1 => by
    rw [← hd]
    exact hf k _ (solution f hf d hd k)
end Formalism.WachCohomologyFacts.PContractBij
