-- Prove2me | solution 1 for NielsenSemitaLogic.s3Encode_on_sphere
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:19:31.203454+00:00
-- url     : https://prove2.me/submissions/4b3318e9-b289-4a49-8cb7-d316e7aab1c4

import Mathlib
import Definitions.hex_06.hex_b7.Def_NS_LevinCover
import Definitions.hex_b7.hex_ee.Def_NS_HopfEncoding

open NielsenSemitaLogic
theorem solution {X : Type} (L : LevinCover X) (β ψ : X → ℝ) (φ : X) :
    (s3x0 L β ψ φ) ^ 2 + (s3x1 L β ψ φ) ^ 2 +
    (s3x2 L β ψ φ) ^ 2 + (s3x3 L β ψ φ) ^ 2 = 1 := by
  unfold s3x0 s3x1 s3x2 s3x3
  have h1 := Real.sin_sq_add_cos_sq (β φ)
  have h2 := Real.sin_sq_add_cos_sq (concreteFiberPhase L φ)
  have h3 := Real.sin_sq_add_cos_sq (concreteFiberPhase L φ + ψ φ)
  calc _ = Real.cos (β φ)^2 * (Real.sin (concreteFiberPhase L φ)^2 + Real.cos (concreteFiberPhase L φ)^2)
        + Real.sin (β φ)^2 * (Real.sin (concreteFiberPhase L φ + ψ φ)^2 + Real.cos (concreteFiberPhase L φ + ψ φ)^2) := by ring
    _ = 1 := by rw [h2, h3]; linarith
