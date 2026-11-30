-- Prove2me | solution 1 for GlobalTheory.T.exists_conj_idempotent_mod_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T23:11:46.034637+00:00
-- url     : https://prove2.me/submissions/4dcee0e0-7ca7-4900-b4ca-7cd2fdd51e58

import Mathlib
import Definitions.hex_90.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjIdempotentModPrimePow
import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_a8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjIdempotentModPrimePowStatement
import Theorems.hex_5a.hex_b8.Thm_GlobalTheory_UPel_HT_SplitIdem_exists_conj_idem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (r : ℕ), ∃ ε u v : 𝓞 D.F, ε + D.bar ε = 1 + (p : 𝓞 D.F) ^ r * u ∧ ε * D.bar ε = (p : 𝓞 D.F) ^ r * v := by
  first | (exact @GlobalTheory.UPel.HT.SplitIdem.exists_conj_idem) | (exact GlobalTheory.UPel.HT.SplitIdem.exists_conj_idem) | (intros; apply GlobalTheory.UPel.HT.SplitIdem.exists_conj_idem  <;> assumption)
end _root_.GlobalTheory.T
