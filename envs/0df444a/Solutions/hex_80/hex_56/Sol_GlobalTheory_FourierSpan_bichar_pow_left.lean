-- Prove2me | solution 1 for GlobalTheory.FourierSpan.bichar_pow_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:53:55.58807+00:00
-- url     : https://prove2.me/submissions/851fe04f-a8c7-4f8b-a898-9c6dff9c5aae

import Mathlib
import Definitions.hex_57.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LinearIndependentWave
import Definitions.hex_3a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemSpanTranslatesOfFixedLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FourierSpan
variable {G : Type} [AddCommGroup G]
namespace GlobalTheory.FourierSpan
theorem _root_.solution {χ : G → G → ℂ} (hχ : GlobalTheory.PlaceModel.IsBichar χ) (k : ℕ) (x y : G) :
    χ (k • x) y = χ x y ^ k := by
  induction k with
  | zero => simp [hχ.zero_left]
  | succ k ih => rw [succ_nsmul, hχ.left, ih, pow_succ]
end GlobalTheory.FourierSpan
