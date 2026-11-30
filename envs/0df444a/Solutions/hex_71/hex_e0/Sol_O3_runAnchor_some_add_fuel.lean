-- Prove2me | solution 1 for O3.runAnchor_some_add_fuel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:40:10.572085+00:00
-- url     : https://prove2.me/submissions/50ee9ba4-a0b1-429c-a0cd-e4724d98bf5a

import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
open Stage3Anchor
namespace O3
theorem _root_.solution {d : ℕ} (oracle : PairOracle d)
    (cfg : AnchorConfig d) {fuel start : ℕ} {history : OracleTrace d}
    {result : AnchorResult d}
    (hrun : runAnchor oracle cfg fuel start history = some result)
    (extra : ℕ) :
    runAnchor oracle cfg (fuel + extra) start history = some result := by
  induction fuel generalizing start history with
  | zero => simp [runAnchor] at hrun
  | succ fuel ih =>
      rw [Nat.succ_add, runAnchor]
      rw [runAnchor] at hrun
      let D := anchorRadius cfg.G cfg.M₀ start
      let y := anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ start
      by_cases hnow : oracle.value y ≤ cfg.f₀ - cfg.G * D / 2
      · dsimp only [D, y] at hnow
        simp [hnow] at hrun ⊢
        exact hrun
      · dsimp only [D, y] at hnow
        simp only [hnow, ↓reduceIte] at hrun ⊢
        exact ih hrun
end O3
