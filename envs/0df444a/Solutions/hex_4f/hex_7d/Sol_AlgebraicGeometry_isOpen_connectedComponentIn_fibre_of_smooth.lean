-- Prove2me | solution 1 for AlgebraicGeometry.isOpen_connectedComponentIn_fibre_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T23:08:39.559842+00:00
-- url     : https://prove2.me/submissions/e9e7c3c1-cfc7-4300-bdc9-8cf2180452a5

import Mathlib
import Theorems.hex_b8.hex_3e.Thm_AlgebraicGeometry_connectedComponentIn_fibre_mem_nhds_of_smooth

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.isOpen_connectedComponentIn_fibre_of_smooth`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- $X^0$ is open for a smooth morphism with a section -/
theorem _root_.solution
    {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] [QuasiCompact f] [IsNoetherian Y] [IsNoetherian X]
    (σ : Y ⟶ X) (hσ : σ ≫ f = 𝟙 Y) :
    IsOpen {x : X | x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x))} := by
  exact isOpen_iff_mem_nhds.mpr fun x hx =>
    AlgebraicGeometry.connectedComponentIn_fibre_mem_nhds_of_smooth f σ hσ x hx

end
