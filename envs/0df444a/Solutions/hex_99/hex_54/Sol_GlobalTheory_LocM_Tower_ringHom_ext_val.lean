-- Prove2me | solution 1 for GlobalTheory.LocM.Tower.ringHom_ext_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T23:05:30.574+00:00
-- url     : https://prove2.me/submissions/449eb706-9dc7-463c-b08e-1d0e8629a512

import Mathlib

theorem solution {F K : Type} [Field F] [Field K] (V : ValuationSubring F) {f g : F →+* K}
    (h : ∀ x : V, f x = g x) : f = g := by
  ext x
  rcases V.mem_or_inv_mem x with hx | hx
  · exact h ⟨x, hx⟩
  · by_cases x0 : x = 0
    · simp [x0]
    · have := h ⟨x⁻¹, hx⟩
      simp only at this
      rw [map_inv₀, map_inv₀] at this
      exact inv_injective this
