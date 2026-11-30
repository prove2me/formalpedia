-- Prove2me | solution 1 for GlobalTheory.LKMid.Pair.c_eq_or_eq_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:54:19.149558+00:00
-- url     : https://prove2.me/submissions/d9688994-3064-4a95-99f4-6d5bf652d160

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameElementSignAmbiguity
import Theorems.hex_85.hex_ac.Thm_GlobalTheory_LKMid_Pair_finiteQ
import Theorems.hex_20.hex_46.Thm_GlobalTheory_LKMid_Pair_norm_sim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid GlobalTheory.LKMid.Pair
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
namespace GlobalTheory.LKMid.Pair
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (P P' : Pair G), P'.γ = P.γ → P'.c = P.c ∨ P'.c = -P.c := by
  intro p _ G P P' hγ
  haveI := finiteQ G
  have h1 := norm_sim P
  have h2 := norm_sim P'
  rw [hγ, h1] at h2
  have hN : Module.finrank ℚ G.C ≠ 0 := Module.finrank_pos.ne'
  rcases (pow_eq_pow_iff_of_ne_zero hN).1 h2.symm with h | ⟨h, _⟩
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext (by rw [h, Units.val_neg]))
end GlobalTheory.LKMid.Pair
