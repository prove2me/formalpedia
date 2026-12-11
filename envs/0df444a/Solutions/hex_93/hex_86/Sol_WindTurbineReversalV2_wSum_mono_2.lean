-- Prove2me | solution 2 for WindTurbineReversalV2.wSum_mono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:07:14.306031+00:00
-- url     : https://prove2.me/submissions/98eaa1ad-8b24-4e66-baff-ae19634b6a3f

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
    have h2 := Int.mul_le_mul_of_nonneg_left (hfg n (by omega)) (hw n (by omega))
    omega
