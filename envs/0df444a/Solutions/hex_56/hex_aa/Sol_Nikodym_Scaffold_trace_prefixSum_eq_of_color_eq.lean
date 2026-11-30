-- Prove2me | solution 1 for Nikodym.Scaffold.trace_prefixSum_eq_of_color_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:25:56.07695+00:00
-- url     : https://prove2.me/submissions/5cb8a3c7-daf8-4e90-a888-2fd89f7e1ee6

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Theorems.hex_60.hex_e8.Thm_Nikodym_Scaffold_color_eq

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
variable (n q k)
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) {w w' : Fin k → R}
    (h : color σ n q k w = color σ n q k w') (i : Fin k) :
    trace σ (prefixSum n q k w i ^ 2) = trace σ (prefixSum n q k w' i ^ 2) := by
  rw [← color_eq n q k S w i, ← color_eq n q k S w' i, h]
end Nikodym.Scaffold
