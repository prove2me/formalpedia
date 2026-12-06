-- Prove2me | solution 1 for GlobalTheory.T.exists_tateModule_levelComponent_eq_of_card_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:49:26.044486+00:00
-- url     : https://prove2.me/submissions/ae9e9359-e3e8-40e9-8dc3-3d0eacd2da6f

import Mathlib
import Definitions.hex_cb.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateModuleLevelComponentEqOfCardTorsion
import Mathlib
import Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
import Definitions.hex_f8.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateModuleLevelComponentEqOfCardTorsionStatement
import Theorems.hex_39.hex_61.Thm_GlobalTheory_exists_tate_lev_eq_of_card_torsion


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
theorem _root_.solution : ∀ (M : Type) [CommGroup M] (l : ℕ) [Fact l.Prime] (c : ℕ), (∀ k : ℕ, Nat.card {x : M // x ^ (l ^ k) = 1} = l ^ (c * k)) → ∀ (N : ℕ) (x : M), x ^ (l ^ N) = 1 → ∃ t : Tate l M, t.lev N = x := by
  first | exact @GlobalTheory.exists_tate_lev_eq_of_card_torsion | exact GlobalTheory.exists_tate_lev_eq_of_card_torsion | (intros; apply GlobalTheory.exists_tate_lev_eq_of_card_torsion <;> assumption)
end _root_.GlobalTheory.T
