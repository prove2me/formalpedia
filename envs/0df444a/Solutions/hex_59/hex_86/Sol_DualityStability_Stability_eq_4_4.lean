-- Prove2me | solution 1 for DualityStability.Stability.eq_4_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:28.72296+00:00
-- url     : https://prove2.me/submissions/337ac64d-56fa-4e9e-ba39-45c2c24406fd

import Mathlib
import Definitions.hex_f7.hex_ac.Def_DualityStability_Stability_ConvexFunction
import Definitions.hex_bc.hex_9e.Def_DualityStability_Stability_perturbInf

open DualityStability.Stability
open scoped Pointwise

theorem solution {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
    (A : E →L[ℝ] F) (f : E → EReal) (g : F → EReal)
    (hf : ProperConvexFn f) (hf_lsc : LowerSemicontinuous f)
    (hg : ProperConcaveFn g) (hg_usc : UpperSemicontinuous g) :
    {z : F | perturbInf f g A z < ⊤} =
        {z : F | ∃ (x : E) (y : F), f x < ⊤ ∧ ⊥ < g y ∧ z = A x - y} ∧
      {z : F | perturbInf f g A z < ⊤} = A '' {x : E | f x < ⊤} - {y : F | ⊥ < g y} := by
  have cost (x : E) (y : F) : f x - g y < ⊤ ↔ f x < ⊤ ∧ ⊥ < g y := by
    constructor
    · intro h
      constructor
      · apply lt_top_iff_ne_top.mpr
        intro hx
        exact h.ne (by rw [hx, EReal.top_sub (hg.2.1 y).ne])
      · apply bot_lt_iff_ne_bot.mpr
        intro hy
        exact h.ne (by rw [hy, EReal.sub_bot (hf.2.1 x).ne'])
    · rintro ⟨hx, hy⟩
      rw [sub_eq_add_neg]
      exact EReal.add_lt_top hx.ne (mt EReal.neg_eq_top_iff.mp hy.ne')
  have dom : {z : F | perturbInf f g A z < ⊤} =
      {z : F | ∃ (x : E) (y : F), f x < ⊤ ∧ ⊥ < g y ∧ z = A x - y} := by
    ext z
    simp only [Set.mem_setOf_eq, perturbInf, iInf_lt_iff, cost]
    constructor
    · rintro ⟨x, hx, hy⟩
      exact ⟨x, A x - z, hx, hy, (sub_sub_cancel (A x) z).symm⟩
    · rintro ⟨x, y, hx, hy, rfl⟩
      exact ⟨x, hx, by rwa [sub_sub_cancel]⟩
  refine ⟨dom, dom.trans ?_⟩
  ext z
  rw [Set.mem_sub]
  constructor
  · rintro ⟨x, y, hx, hy, hz⟩
    exact ⟨A x, ⟨x, hx, rfl⟩, y, hy, hz.symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, y, hy, hz⟩
    exact ⟨x, y, hx, hy, hz.symm⟩
