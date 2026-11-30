-- Prove2me | solution 1 for Nikodym.Scaffold.abs_base_le_M
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:28:31.200909+00:00
-- url     : https://prove2.me/submissions/dec1e37a-11b0-4dd2-9d85-bb0c0c6d862f

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Theorems.hex_ab.hex_98.Thm_Nikodym_Scaffold_abs_base_le
import Theorems.hex_c7.hex_11.Thm_Nikodym_Params_D_le_M


set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hn : 1 ≤ n) (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    {w : Fin k → R} (hw : w ∈ digitSpace S n q k ρ) (ε : ι) :
    |σ ε (base n q k w)| ≤ ρ * k * Params.M n q := by
  refine (abs_base_le S hq hρ hw ε).trans ?_
  have hM : (Params.D n q (k + 1) : ℝ) ≤ Params.M n q := by
    exact_mod_cast Params.D_le_M hn hq (i := k + 1) (by omega)
  exact mul_le_mul_of_nonneg_left hM (mul_nonneg hρ (Nat.cast_nonneg _))
end Nikodym.Scaffold
