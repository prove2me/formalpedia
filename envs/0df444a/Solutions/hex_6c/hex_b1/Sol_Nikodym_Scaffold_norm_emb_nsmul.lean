-- Prove2me | solution 1 for Nikodym.Scaffold.norm_emb_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:58:15.980835+00:00
-- url     : https://prove2.me/submissions/6f70925a-ee2e-4b4d-8e8e-21ef89401c82

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)
variable {σ}
namespace Nikodym.Scaffold
theorem _root_.solution (n : ℕ) (x : R) : ‖emb σ (n • x)‖ = n * ‖emb σ x‖ := by
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
end Nikodym.Scaffold
