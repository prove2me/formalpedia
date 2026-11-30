-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EulerThree.multipliable_cubicFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:57:03.176241+00:00
-- url     : https://prove2.me/submissions/b55bc995-5ffc-43c6-bcde-a326a69510fa

import Mathlib
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
import Theorems.hex_3b.hex_40.Thm_GlobalTheory_CompanionTheory_EulerThree_norm_cubicFactor_sub_one_le
import Theorems.hex_f5.hex_3d.Thm_GlobalTheory_CompanionTheory_EulerThree_summable_rpow_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree
variable {ι : Type*} {p : ι → ℕ} {a b c : ι → ℂ}
namespace GlobalTheory.CompanionTheory.EulerThree
theorem _root_.solution (hinj : Function.Injective p) (hp : ∀ i, 2 ≤ p i)
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1) (hc : ∀ i, ‖c i‖ = 1) {s : ℂ} (hs : 1 < s.re) :
    Multipliable fun i => cubicFactor (p i) (a i) (b i) (c i) s := by
  have hsum : Summable fun i => cubicFactor (p i) (a i) (b i) (c i) s - 1 :=
    Summable.of_norm_bounded ((summable_rpow_neg hinj hs).mul_left 14)
      fun i => norm_cubicFactor_sub_one_le (hp i) (ha i) (hb i) (hc i) hs.le
  simpa using multipliable_one_add_of_summable hsum.norm
end GlobalTheory.CompanionTheory.EulerThree
