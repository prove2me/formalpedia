-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sup_impulse_eligible_grid_bounded
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:41:58.62307+00:00
-- url     : https://prove2.me/submissions/6266fdfb-c627-4bef-8779-e4faf3961170

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω) (x d : ℝ) (t : ℝ≥0)
    (hb : BddAbove {z : ℝ | ∃ u : ℝ≥0, u ≤ t+1 ∧ z = X u w}) :
    BddAbove {v : ℝ | ∃ n : ℕ, v = (n : ℝ)*d ∧
      (n = 0 ∨ tauPlus X (x+v) w ≤ (t : WithTop ℝ≥0))} := by
  obtain ⟨B,hB⟩ := hb
  refine ⟨max 0 (B-x), ?_⟩
  rintro v ⟨n,rfl,h⟩
  rcases h with rfl | h
  · simpa only [Nat.cast_zero,zero_mul] using (le_max_left 0 (B-x))
  · have hcut : tauPlus X (x + (n : ℝ)*d) w < ((t+1 : ℝ≥0) : WithTop ℝ≥0) :=
      h.trans_lt (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right _ zero_lt_one))
    unfold tauPlus at hcut
    obtain ⟨_,⟨u,_,rfl,hu⟩,hut⟩ := sInf_lt_iff.mp hcut
    have hh : X u w ≤ B := hB ⟨u,(WithTop.coe_lt_coe.mp hut).le,rfl⟩
    exact (show (n : ℝ)*d ≤ B-x by linarith).trans (le_max_right _ _)
