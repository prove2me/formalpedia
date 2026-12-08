-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.positive_liminf_from_reciprocal_usc
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:40:45.352613+00:00
-- url     : https://prove2.me/submissions/ca54d7c9-b2f0-49ef-b11a-f340cd18864e

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

open Set Filter AvramDividend.Classical
open scoped Topology
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (hp : ∀ x > 0, 0 < deriv W x)
    (hU : UpperSemicontinuousWithinAt (fun x => divE 1 (scaleDeriv W x)) (Ici 0) 0) :
    0 < derivZeroPlus W := by
  let D := derivZeroPlus W
  let F : ℝ → ℝ := fun x => divE 1 (scaleDeriv W x)
  have hpF : ∀ᶠ x in 𝓝[>] (0 : ℝ), (0 : EReal) ≤ ((deriv W x : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
    exact EReal.coe_nonneg.mpr (hp x hx).le
  have hge : 0 ≤ D := le_liminf_of_le (h := hpF)
  by_contra! h
  have hD : D = 0 := le_antisymm h hge
  have hx0 : F 0 = 0 := by
    change divE 1 (scaleDeriv W 0) = 0
    simp [scaleDeriv,show derivZeroPlus W = 0 from hD,divE]
  have hlt : F 0 < 1 := by rw [hx0]; norm_num
  have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), F x < 1 := (hU 1 hlt).filter_mono
    (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hf : ∀ᶠ x in 𝓝[>] (0 : ℝ), (1 : EReal) ≤ ((deriv W x : ℝ) : EReal) := by
    filter_upwards [he,self_mem_nhdsWithin] with x hx hx'
    have hxp : 0 < x := hx'
    have hx'' : 1 / deriv W x < 1 := by simpa [F,scaleDeriv,divE,hxp.ne'] using hx
    exact EReal.coe_le_coe_iff.mpr (by simpa using ((div_lt_iff₀ (hp x hxp)).1 hx'').le)
  have hD1 : (1 : EReal) ≤ D := le_liminf_of_le (h := hf)
  rw [hD] at hD1
  exact (not_le_of_gt (show (0 : EReal) < 1 by exact_mod_cast (zero_lt_one : (0 : ℝ) < 1))) hD1
