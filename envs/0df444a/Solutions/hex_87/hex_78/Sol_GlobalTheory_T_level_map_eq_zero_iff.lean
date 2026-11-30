-- Prove2me | solution 1 for GlobalTheory.T.level_map_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:52:18.507845+00:00
-- url     : https://prove2.me/submissions/39421e3d-d1ca-4ee3-b532-125ab8a210b3

import Mathlib
import Definitions.hex_78.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapEqZeroIff
import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_c8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapEqZeroIffStatement
import Theorems.hex_d8.hex_82.Thm_GlobalTheory_SUCong_levMap_eq_zero_iff_mem_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (q k : ℕ), GoodRing S σ ϖ q → ∀ (g : GL n A), g ∈ congSU S σ H ϖ k → (levMap S ϖ k (g : Matrix n n A) = 0 ↔ g ∈ congSU S σ H ϖ (k + 1)) := by
  first | exact @GlobalTheory.SUCong.levMap_eq_zero_iff_mem_succ | exact GlobalTheory.SUCong.levMap_eq_zero_iff_mem_succ | (intros; apply GlobalTheory.SUCong.levMap_eq_zero_iff_mem_succ <;> assumption)
end _root_.GlobalTheory.T
