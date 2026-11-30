-- Prove2me | solution 1 for Nikodym.Scaffold.norm_emb_intCast_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:42:24.445863+00:00
-- url     : https://prove2.me/submissions/b307539d-03df-4aab-b942-f1c0cd1b263a

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Theorems.hex_0e.hex_fc.Thm_Nikodym_Scaffold_norm_emb_zsmul

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)
variable {σ}
namespace Nikodym.Scaffold
theorem _root_.solution (z : ℤ) (x : R) : ‖emb σ ((z : R) * x)‖ = |z| * ‖emb σ x‖ := by
  rw [← zsmul_eq_mul, norm_emb_zsmul]
end Nikodym.Scaffold
