-- Prove2me | solution 1 for GlobalTheory.WeilPhi.weil_mul_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:53:45.753617+00:00
-- url     : https://prove2.me/submissions/c3d46ec4-4d9c-4d71-8cf8-0b0307c58aa6

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_6f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationTorsionTower
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_5d.hex_1e.Thm_GlobalTheory_HTLat_weil_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDivGroup GlobalTheory.WeilIntegral GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel TensorProduct CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ChTor CategoryTheory.MonObj
open GlobalTheory GlobalTheory.WeilPhi
open scoped NNReal
attribute [local instance] Over.cartesianMonoidalCategory
variable {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {A : Out.PolAV (Sp C)} {k : ℕ}
namespace GlobalTheory.WeilPhi
theorem _root_.solution (hk : 1 ≤ k) {x y : Pts A.A} (hx : x ^ k = 1) (hy : y ^ k = 1) :
    weil A k x y * weil A k y x = 1 := by
  have hxy : (x * y) ^ k = 1 := by rw [mul_pow, hx, hy, _root_.mul_one]
  have h := weil_self hk hxy
  rw [weil_mul_left hk hx hy hxy, weil_mul_right hk hx hy hx, weil_mul_right hk hx hy hy,
    weil_self hk hx, weil_self hk hy, _root_.one_mul, _root_.mul_one] at h
  exact h
end GlobalTheory.WeilPhi
