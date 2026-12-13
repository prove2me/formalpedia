-- Prove2me | solution 1 for JezernikReineke2026.remark_3_5_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:11:27.420171+00:00
-- url     : https://prove2.me/submissions/b7926495-5dde-41ef-8bdd-6da3cb7fd9bd

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib
open JezernikReineke2026

open Module Filter Topology

theorem solution (k : ℕ) (dseq : ℕ → ℕ) (hd : Filter.Tendsto dseq Filter.atTop Filter.atTop)
    (hA : ∀ i, 1 ≤ dseq i ∧ 1 / Real.sqrt (dseq i) ≤ Int.fract (epsOpt k * dseq i)) :
    Filter.Tendsto (fun i => (dseq i : ℝ) * Int.fract (epsOpt k * dseq i)) Filter.atTop Filter.atTop := by
  have key : ∀ i, Real.sqrt (dseq i) ≤ (dseq i : ℝ) * Int.fract (epsOpt k * dseq i) := by
    intro i
    have hd0 : (0:ℝ) < dseq i := by exact_mod_cast (hA i).1
    have hs : 0 < Real.sqrt (dseq i) := Real.sqrt_pos.mpr hd0
    have hsq : Real.sqrt (dseq i) * Real.sqrt (dseq i) = dseq i := Real.mul_self_sqrt hd0.le
    have h1 : (dseq i : ℝ) * (1 / Real.sqrt (dseq i)) = Real.sqrt (dseq i) := by
      field_simp; linarith
    calc Real.sqrt (dseq i) = (dseq i : ℝ) * (1 / Real.sqrt (dseq i)) := h1.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hA i).2 hd0.le
  refine Filter.tendsto_atTop_mono key ?_
  have h2 : Filter.Tendsto (fun i => (dseq i : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  exact Real.tendsto_sqrt_atTop.comp h2


