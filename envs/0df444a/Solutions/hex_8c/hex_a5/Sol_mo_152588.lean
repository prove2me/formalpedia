-- Prove2me | solution 1 for mo_152588
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T08:49:48.1256+00:00
-- url     : https://prove2.me/submissions/77ae9674-47a4-4fbb-a1ef-27f8c72a6027

import Definitions.hex_93.hex_2a.Def_mo_152588_X0_11
import Mathlib
set_option autoImplicit false

namespace MO152
theorem main : mo_152588_X0_11.c₄ = 496 ∧ mo_152588_X0_11.Δ = -161051 ∧
    mo_152588_X0_11.c₄ ^ 3 / mo_152588_X0_11.Δ = -122023936 / 161051 ∧
    ¬ ∃ n : ℤ, mo_152588_X0_11.c₄ ^ 3 / mo_152588_X0_11.Δ = (n : ℚ) := by
  have h4 : mo_152588_X0_11.c₄ = 496 := by
    simp only [mo_152588_X0_11, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  have hD : mo_152588_X0_11.Δ = -161051 := by
    simp only [mo_152588_X0_11, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have h3 : mo_152588_X0_11.c₄ ^ 3 / mo_152588_X0_11.Δ = -122023936 / 161051 := by
    rw [h4, hD]; norm_num
  refine ⟨h4, hD, h3, ?_⟩
  rintro ⟨n, hn⟩
  rw [h3] at hn
  have : (-122023936 : ℚ) = (n : ℚ) * 161051 := by
    field_simp at hn; linarith
  have h2 : (-122023936 : ℤ) = n * 161051 := by exact_mod_cast this
  omega
end MO152

theorem solution : mo_152588_X0_11.c₄ = 496 ∧ mo_152588_X0_11.Δ = -161051 ∧
    mo_152588_X0_11.c₄ ^ 3 / mo_152588_X0_11.Δ = -122023936 / 161051 ∧
    ¬ ∃ n : ℤ, mo_152588_X0_11.c₄ ^ 3 / mo_152588_X0_11.Δ = (n : ℚ) := MO152.main
