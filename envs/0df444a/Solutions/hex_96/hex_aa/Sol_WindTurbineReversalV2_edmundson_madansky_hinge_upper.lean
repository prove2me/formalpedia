-- Prove2me | solution 1 for WindTurbineReversalV2.edmundson_madansky_hinge_upper
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:09:10.445513+00:00
-- url     : https://prove2.me/submissions/a117c198-125c-4ea7-ae2f-c4494efdee0e

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Theorems.hex_8e.hex_aa.Thm_WindTurbineReversalV2_wSum_const
import Theorems.hex_93.hex_86.Thm_WindTurbineReversalV2_wSum_mono
import Theorems.hex_4b.hex_76.Thm_WindTurbineReversalV2_wSum_scale
import Theorems.hex_3e.hex_3a.Thm_WindTurbineReversalV2_wSum_sub

open WindTurbineReversalV2

theorem solution (w v : Nat → Int) (n : Nat) (l h k : Int)
    (hw : ∀ i, i < n → 0 ≤ w i)
    (hsupp : ∀ i, i < n → l ≤ v i ∧ v i ≤ h)
    (hk : l ≤ k ∧ k ≤ h) :
    (h - l) * wSum w (fun i => ipos (v i - k)) n ≤
    (h - k) * (wSum w v n - totW w n * l) := by
  have hpoint : ∀ i, i < n → (h - l) * ipos (v i - k) ≤ (h - k) * (v i - l) := by
    intro i hi
    have ⟨hlv, hvh⟩ := hsupp i hi
    dsimp only [ipos]
    split
    · have hprod : 0 ≤ (h - v i) * (k - l) := Int.mul_nonneg (by omega) (by omega)
      have hid : (h - k) * (v i - l) - (h - l) * (v i - k) = (h - v i) * (k - l) := by grind
      omega
    · have hprod : 0 ≤ (h - k) * (v i - l) := Int.mul_nonneg (by omega) (by omega)
      grind
  have hlhs : (h - l) * wSum w (fun i => ipos (v i - k)) n =
      wSum w (fun i => (h - l) * ipos (v i - k)) n := by rw [wSum_scale]
  have hrhs : (h - k) * (wSum w v n - totW w n * l) =
      wSum w (fun i => (h - k) * (v i - l)) n := by
    rw [← wSum_const w l n, ← wSum_sub, wSum_scale]
  rw [hlhs, hrhs]
  exact wSum_mono w _ _ n hw hpoint
