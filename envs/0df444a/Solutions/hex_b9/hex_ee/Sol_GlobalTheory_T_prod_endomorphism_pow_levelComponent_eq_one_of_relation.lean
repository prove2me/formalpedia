-- Prove2me | solution 1 for GlobalTheory.T.prod_endomorphism_pow_levelComponent_eq_one_of_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:49:51.035794+00:00
-- url     : https://prove2.me/submissions/f1db4dc5-2c5c-4cd0-8740-7dfbb4f1f961

import Mathlib
import Definitions.hex_85.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdEndomorphismPowLevelComponentEqOneOfRelation
import Mathlib
import Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
import Definitions.hex_c7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdEndomorphismPowLevelComponentEqOneOfRelationStatement
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b3.hex_d4.Thm_GlobalTheory_TateRel_prod_pow_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTLat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (M : Type) [CommGroup M] (l : ℕ) [Fact l.Prime] (n : ℕ) (φ : Fin n → (M →* M)) (c : Fin n → ℤ_[l]), ∑ i, c i • Tate.map l (φ i) = 0 → ∀ (N : ℕ) (m : Fin n → ℤ), (∀ i, PadicInt.toZModPow N (c i) = (m i : ZMod (l ^ N))) → ∀ t : Tate l M, ∏ i, φ i (t.lev N) ^ m i = 1 := by
  first | exact @GlobalTheory.TateRel.prod_pow_eq_one | exact GlobalTheory.TateRel.prod_pow_eq_one | (intros; apply GlobalTheory.TateRel.prod_pow_eq_one <;> assumption)
end _root_.GlobalTheory.T
