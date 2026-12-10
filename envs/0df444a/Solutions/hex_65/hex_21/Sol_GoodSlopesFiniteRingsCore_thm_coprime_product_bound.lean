-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.thm_coprime_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:14:29.68746+00:00
-- url     : https://prove2.me/submissions/31c52af2-4fba-4ff6-ab49-8f63464e609b

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S

open GoodSlopesFiniteRingsCore

theorem solution (ss us : List Nat) (h : PairwiseLe ss us) :
    prodList ss ≤ prodList us := by
  induction h with
  | nil => exact Nat.le_refl 1
  | cons hab _ ih =>
    simp only [prodList]
    exact Nat.mul_le_mul hab ih
