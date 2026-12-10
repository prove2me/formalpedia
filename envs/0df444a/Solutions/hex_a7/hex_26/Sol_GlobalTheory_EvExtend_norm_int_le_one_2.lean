-- Prove2me | solution 2 for GlobalTheory.EvExtend.norm_int_le_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T12:05:26.698087+00:00
-- url     : https://prove2.me/submissions/9add303d-e292-4e4b-85aa-a7a0a9a90c6c

import Mathlib
set_option autoImplicit false
open NumberField IsDedekindDomain
variable {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime]
theorem solution (φ : F →+* PadicAlgCl l) (y : 𝓞 F) : ‖φ (y : F)‖ ≤ 1 := by
  have hint : IsIntegral ℤ (φ (y : F)) := by
    have := (y.isIntegral_coe).map (φ.toIntAlgHom)
    simpa using this
  have h2 : IsIntegral (Valued.v (R := PadicAlgCl l)).integer (φ (y : F)) :=
    hint.tower_top
  have h3 := (Valuation.integer.integers (Valued.v (R := PadicAlgCl l))).isIntegral_iff_v_le_one.mp h2
  have h4 : ((Valued.v (φ (y : F)) : NNReal) : ℝ) ≤ 1 := by exact_mod_cast h3
  simpa [PadicAlgCl.valuation_coe] using h4
