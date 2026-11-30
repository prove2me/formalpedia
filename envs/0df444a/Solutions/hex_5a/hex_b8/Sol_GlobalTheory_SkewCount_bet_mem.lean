-- Prove2me | solution 1 for GlobalTheory.SkewCount.bet_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:12:11.353768+00:00
-- url     : https://prove2.me/submissions/18805899-69f7-4583-abac-225f2f0586f5

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraFiniteCard

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SkewCount
variable {R : Type} [CommRing R]
variable (τ : R →+* R) (k : Subring R) (w v : R)
namespace GlobalTheory.SkewCount
theorem _root_.solution (hk : ∀ x ∈ k, τ x = x) (hv : (w - τ w) * v = 1)
    (hdec : ∀ x : R, ∃ a ∈ k, ∃ b ∈ k, x = a + b * w) (x : R) : bet τ v x ∈ k := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hdec x
  rwa [bet_dec τ k w v hk hv ha hb]
end GlobalTheory.SkewCount
