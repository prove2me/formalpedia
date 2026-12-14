-- Prove2me | solution 1 for SimpleOmega94.poly_profile_concavity_and_tripling
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:44:51.813203+00:00
-- url     : https://prove2.me/submissions/4fbb5540-3105-4e81-b8d7-8dfd3a8fb663
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

-- Proof sketch (reduction) for Prove2Me target
-- SimpleOmega94.poly_profile_concavity_and_tripling.
-- The target's conclusion is a ten-part conjunction. This sketch groups it into
-- four imported child theorems (algebraic properties of the profile; continuity
-- and slope; intercept bounds and tangent line; tripling inequality) and proves
-- the target by projecting and assembling them. The children are Open
-- obligations: no part of the mathematical content is established here.
import Definitions.hex_33.hex_e0.Def_SimpleOmega94_PolyMul
import Theorems.hex_95.hex_a9.Thm_SimpleOmega94_poly_profile_algebraic
import Theorems.hex_68.hex_b9.Thm_SimpleOmega94_poly_asymptotic_slope
import Theorems.hex_3c.hex_e1.Thm_SimpleOmega94_poly_intercept_bounds
import Theorems.hex_ac.hex_b4.Thm_SimpleOmega94_poly_tripling_inequality

set_option autoImplicit false

universe u

open MME SimpleOmega94

theorem solution {K : Type u} [Field K] [Infinite K]
    (φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K 3) (MME.tensorPreorder K))
    (hθ₃ : 0 < (MME.mmTensorData K).θ₃ φ) :
    (∀ x y : ℝ, 0 < x → 0 < y → 0 < polyProfileVal φ x y) ∧
    (∀ c x y : ℝ, 0 < c → 0 < x → 0 < y →
      polyProfileVal φ (c * x) (c * y) = c * polyProfileVal φ x y) ∧
    (∀ x y : ℝ, 0 < x → 0 < y →
      polyProfileVal (permPoint φ (Equiv.swap 1 0)) x y = polyProfileVal φ y x) ∧
    ContinuousOn (polyF φ) (Set.Ioi 0) ∧
    0 < polySlope φ ∧
    polySlope (permPoint φ (Equiv.swap 1 2)) = polySlope φ ∧
    0 ≤ polyIntercept φ ∧
    polyIntercept φ + polyIntercept (permPoint φ (Equiv.swap 1 2)) ≤ 1 ∧
    (∀ t : ℝ, 0 < t → polyF φ t ≤ polySlope φ * (t + polyIntercept φ)) ∧
    (∀ t h : ℝ, 0 < t → 0 < h →
      h * t * polySlope φ ≤ polyF φ ((1 + h) * t) - polyF φ t) := by
  obtain ⟨h1, h2, h3⟩ := poly_profile_algebraic φ hθ₃
  obtain ⟨h4, h5, h6⟩ := poly_asymptotic_slope φ hθ₃
  obtain ⟨h7, h8, h9⟩ := poly_intercept_bounds φ hθ₃
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
    poly_tripling_inequality φ hθ₃⟩