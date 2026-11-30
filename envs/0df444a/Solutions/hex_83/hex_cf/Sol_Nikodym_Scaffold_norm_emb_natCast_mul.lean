-- Prove2me | solution 1 for Nikodym.Scaffold.norm_emb_natCast_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:35:50.269137+00:00
-- url     : https://prove2.me/submissions/0c8a56cf-5a83-4944-957b-7e288882e24a

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Theorems.hex_6c.hex_b1.Thm_Nikodym_Scaffold_norm_emb_nsmul

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)
variable {σ}
namespace Nikodym.Scaffold
theorem _root_.solution (n : ℕ) (x : R) : ‖emb σ ((n : R) * x)‖ = n * ‖emb σ x‖ := by
  rw [← nsmul_eq_mul, norm_emb_nsmul]
end Nikodym.Scaffold
