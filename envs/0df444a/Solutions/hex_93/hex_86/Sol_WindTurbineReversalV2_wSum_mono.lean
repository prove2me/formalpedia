-- Prove2me | solution 1 for WindTurbineReversalV2.wSum_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:07:13.606307+00:00
-- url     : https://prove2.me/submissions/680a080a-b537-488c-ac9f-7497b5d3af33

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (w f g : Nat → Int) (n : Nat)
    (hw : ∀ i, i < n → 0 ≤ w i) (hfg : ∀ i, i < n → f i ≤ g i) :
    wSum w f n ≤ wSum w g n := by
  induction n with
  | zero => simp [wSum]
  | succ n ih =>
    simp only [wSum]
    have h1 := ih (fun i hi => hw i (by omega)) (fun i hi => hfg i (by omega))
    have h2 : w n * f n ≤ w n * g n :=
      Int.mul_le_mul_of_nonneg_left (hfg n (by omega)) (hw n (by omega))
    omega
