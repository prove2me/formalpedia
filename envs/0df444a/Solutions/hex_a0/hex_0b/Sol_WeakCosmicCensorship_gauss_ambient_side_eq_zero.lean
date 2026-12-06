-- Prove2me | solution 1 for WeakCosmicCensorship.gauss_ambient_side_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T01:55:13.84546+00:00
-- url     : https://prove2.me/submissions/4cf4778d-fd0a-412c-91b6-af03509ee5ff

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship
open WeakCosmicCensorship

/-- The ambient Riemann tensor of a constant metric vanishes, so the ambient side of the Gauss
equation vanishes. -/
theorem solution (G : Matrix (Fin 4) (Fin 4) ℝ) (ι : Coords3 → Coords)
    (x : Coords3) (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower (fun _ => G) A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d) = 0 := by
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
  simp [hR]
