-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.PContractBij.pow_smul_top_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:58:08.622217+00:00
-- url     : https://prove2.me/submissions/b9021cff-e34c-43c1-9405-a124adbd0009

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
namespace Formalism.WachCohomologyFacts.PContractBij
theorem _root_.solution {m n : ℕ} (h : m ≤ n) :
    (I ^ n • ⊤ : Submodule R P) ≤ (I ^ m • ⊤ : Submodule R P) :=
  Submodule.smul_mono_left (Ideal.pow_le_pow_right h)
end Formalism.WachCohomologyFacts.PContractBij
