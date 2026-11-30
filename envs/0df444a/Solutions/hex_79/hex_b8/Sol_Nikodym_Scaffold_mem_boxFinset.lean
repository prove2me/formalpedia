-- Prove2me | solution 1 for Nikodym.Scaffold.mem_boxFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:46:10.34892+00:00
-- url     : https://prove2.me/submissions/45f5869c-b228-4ea2-88c4-6a38e7dbd236

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (h : Scaffold b σ φ K₀ K₁) {T : ℝ} {x : R} :
    x ∈ h.boxFinset T ↔ ∀ i, |σ i x| ≤ T :=
  Set.Finite.mem_toFinset _
end Nikodym.Scaffold
