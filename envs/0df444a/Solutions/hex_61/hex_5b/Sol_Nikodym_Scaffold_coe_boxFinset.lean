-- Prove2me | solution 1 for Nikodym.Scaffold.coe_boxFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:48:14.226054+00:00
-- url     : https://prove2.me/submissions/31805d0f-0038-4e89-8dfa-010bcdd8577c

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (h : Scaffold b σ φ K₀ K₁) (T : ℝ) :
    (h.boxFinset T : Set R) = box σ T :=
  Set.Finite.coe_toFinset _
end Nikodym.Scaffold
