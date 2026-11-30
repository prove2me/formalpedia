-- Prove2me | solution 1 for GlobalTheory.IntegralNormSmallIdeal.natCast_mem_smallIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:08:05.578288+00:00
-- url     : https://prove2.me/submissions/8abe17cc-c6e7-4673-a050-e1d738ed2ea0

import Mathlib
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPlaceOfEmbedding
import Theorems.hex_2b.hex_7f.Thm_GlobalTheory_IntegralNormSmallIdeal_norm_natCast_prime
import Theorems.hex_88.hex_36.Thm_GlobalTheory_IntegralNormSmallIdeal_mem_smallIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralNormSmallIdeal
open NumberField
namespace GlobalTheory.IntegralNormSmallIdeal
theorem _root_.solution {l : ℕ} [Fact (Nat.Prime l)] {E : Type} [Field E]
    (c : E →+* PadicAlgCl l) : ((l : ℕ) : 𝓞 E) ∈ smallIdeal c := by
  rw [mem_smallIdeal]
  have e : (((l : ℕ) : 𝓞 E) : E) = ((l : ℕ) : E) := map_natCast (algebraMap (𝓞 E) E) l
  rw [e, map_natCast]
  exact norm_natCast_prime
end GlobalTheory.IntegralNormSmallIdeal
