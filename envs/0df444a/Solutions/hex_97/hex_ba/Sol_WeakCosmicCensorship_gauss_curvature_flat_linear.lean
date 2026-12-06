-- Prove2me | solution 1 for WeakCosmicCensorship.gauss_curvature_flat_linear
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T01:55:44.421912+00:00
-- url     : https://prove2.me/submissions/9beb97a8-8717-45f3-96af-a4db197b1599

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- The Gauss equation along a linear embedding into a flat ambient space, with a constant ambient
metric: both sides vanish, the left because the ambient curvature does and the right because the
induced metric is constant and the second fundamental form vanishes. -/
theorem solution (G : Matrix (Fin 4) (Fin 4) ℝ) (M : Coords3 →L[ℝ] Coords)
    (n : Coords3 → Coords) (x : Coords3) (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower (fun _ => G) A B C D (M x) * jac34 (⇑M) x A a * jac34 (⇑M) x B b
        * jac34 (⇑M) x C c * jac34 (⇑M) x D d)
      = (∑ e : Fin 3, inducedMetric (fun _ => G) (⇑M) x a e
          * riemann3 (inducedMetric (fun _ => G) (⇑M)) e b c d x)
        + secondFundForm (fun _ => G) (⇑M) n x a c
          * secondFundForm (fun _ => G) (⇑M) n x b d
        - secondFundForm (fun _ => G) (⇑M) n x a d
          * secondFundForm (fun _ => G) (⇑M) n x b c := by
  have hjac : ∀ (y : Coords3) (A : Fin 4) (c : Fin 3), jac34 (⇑M) y A c = M (dir3 c) A := by
    intro y A c
    have hM : fderiv ℝ (⇑M) y = M := (ContinuousLinearMap.hasFDerivAt M).fderiv
    simp only [jac34, pd3, Matrix.of_apply]
    rw [fderiv_apply (M.differentiableAt) A, hM]
    rfl
  have hind : inducedMetric (fun _ : Coords => G) (⇑M) =
      fun _ => Matrix.of (fun a b =>
        ∑ A : Fin 4, ∑ B : Fin 4, G A B * M (dir3 a) A * M (dir3 b) B) := by
    funext y
    simp only [inducedMetric, Matrix.of_apply, hjac y]
  -- ambient curvature vanishes
  have hR : ∀ A B C D : Fin 4, riemannLower (fun _ : Coords => G) A B C D = fun _ => 0 := by
    intro A B C D
    funext y
    have hzero : ∀ i j k : Fin 4, christoffel (fun _ : Coords => G) i j k = fun _ => 0 := by
      intro i j k
      funext z
      simp [christoffel, pd]
    have hriem : ∀ e b c d : Fin 4, riemann (fun _ : Coords => G) e b c d = fun _ => 0 := by
      intro e b c d
      funext z
      simp [riemann, hzero, pd]
    simp [riemannLower, hriem]
  -- the induced metric is constant, so its curvature vanishes
  have hR3 : ∀ e b c d : Fin 3,
      riemann3 (inducedMetric (fun _ : Coords => G) (⇑M)) e b c d = fun _ => 0 := by
    intro e b c d
    funext z
    have hzero : ∀ i j k : Fin 3,
        christoffel3 (fun _ : Coords3 => Matrix.of (fun a b =>
          ∑ A : Fin 4, ∑ B : Fin 4, G A B * M (dir3 a) A * M (dir3 b) B)) i j k = fun _ => 0 := by
      intro i j k
      funext w
      simp [christoffel3, pd3]
    simp [hind, riemann3, hzero, pd3]
  -- the second fundamental form vanishes
  have hchr : ∀ A C D : Fin 4, christoffel (fun _ : Coords => G) A C D = fun _ => 0 := by
    intro A C D
    funext z
    simp [christoffel, pd]
  have hsff : ∀ a b : Fin 3, secondFundForm (fun _ : Coords => G) (⇑M) n x a b = 0 := by
    intro a b
    have hjc : ∀ (A : Fin 4) (c : Fin 3),
        (fun y : Coords3 => jac34 (⇑M) y A c) = fun _ => M (dir3 c) A := by
      intro A c
      funext y
      exact hjac y A c
    simp [secondFundForm, Matrix.of_apply, hjc, pd3, hchr]
  simp only [hR, hR3, hsff, Pi.zero_apply, Finset.sum_const_zero, zero_mul, mul_zero,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring
