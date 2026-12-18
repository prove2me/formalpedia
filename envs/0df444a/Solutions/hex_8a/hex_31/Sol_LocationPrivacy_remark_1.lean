-- Prove2me | solution 1 for LocationPrivacy.remark_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:58:39.592474+00:00
-- url     : https://prove2.me/submissions/fc2c3ce3-5453-489b-b5c6-1c98949d7ae7

import Mathlib
import Definitions.hex_08.hex_79.Def_LocationPrivacy_QuasiProportional

open LocationPrivacy

theorem solution {A : Type*} (E : Finset A) (b qs : A → ℝ) (a : A) (ha : a ∈ E)
    (hnonneg : ∀ j ∈ E, 0 ≤ b j * qs j) (hpos : 0 < b a * qs a) :
    0 < quasiPropensity E b qs a := by
  unfold quasiPropensity
  have hsum : b a * qs a ≤ ∑ j ∈ E, b j * qs j :=
    Finset.single_le_sum (f := fun j => b j * qs j) hnonneg ha
  exact div_pos hpos (lt_of_lt_of_le hpos hsum)
