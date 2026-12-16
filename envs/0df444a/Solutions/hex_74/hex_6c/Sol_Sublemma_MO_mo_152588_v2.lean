-- Prove2me | solution 1 for Sublemma.MO.mo_152588_v2
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T21:00:13.264775+00:00
-- url     : https://prove2.me/submissions/a2216798-009c-4181-b711-431ad7476a63

import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic.NormNum
import Definitions.hex_41.hex_43.Def_Sublemma_Defs_mo_152588

set_option autoImplicit false

open Sublemma.Defs.mo_152588

theorem solution : X0_11.c₄ = 496 ∧ X0_11.Δ = -161051 ∧
    X0_11.c₄ ^ 3 / X0_11.Δ = -122023936 / 161051 ∧
    ¬ ∃ n : ℤ, X0_11.c₄ ^ 3 / X0_11.Δ = (n : ℚ) := by
  have h1 : X0_11.c₄ = 496 := by
    simp only [X0_11, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  have h2 : X0_11.Δ = -161051 := by
    simp only [X0_11, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have h3 : X0_11.c₄ ^ 3 / X0_11.Δ = -122023936 / 161051 := by
    rw [h1, h2]
    norm_num
  refine ⟨h1, h2, h3, ?_⟩
  rintro ⟨n, hn⟩
  rw [h3] at hn
  have hd : ((-122023936 / 161051 : ℚ)).den = 161051 := by decide +kernel
  rw [hn, Rat.den_intCast] at hd
  omega
