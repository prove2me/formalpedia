-- Prove2me | solution 1 for Nikodym.Scaffold.emb_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:46:14.767202+00:00
-- url     : https://prove2.me/submissions/1ddb6f55-b0ad-4bd4-94f3-211b8126ff2c

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Theorems.hex_2b.hex_fc.Thm_Nikodym_Scaffold_emb_injective

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (h : Scaffold b σ φ K₀ K₁) {x : R} (hx : x ≠ 0) : emb σ x ≠ 0 :=
  fun h0 ↦ hx (h.emb_injective (h0.trans (map_zero _).symm))
end Nikodym.Scaffold
