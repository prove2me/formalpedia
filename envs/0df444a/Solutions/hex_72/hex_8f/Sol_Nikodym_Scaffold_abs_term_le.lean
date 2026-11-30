-- Prove2me | solution 1 for Nikodym.Scaffold.abs_term_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:11:10.022775+00:00
-- url     : https://prove2.me/submissions/aedb4a49-d9fc-4ba1-a3d1-5c45e1076946

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Theorems.hex_0b.hex_de.Thm_Nikodym_Scaffold_D_radix_mul_radix
import Theorems.hex_54.hex_1a.Thm_Nikodym_Scaffold_mem_digitSpace

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) {w : Fin k → R}
    (hw : w ∈ digitSpace S n q k ρ) (j : Fin k) (ε : ι) :
    |σ ε ((D (radix n q k) j : R) * w j)| ≤ ρ * Params.D n q (j.val + 2) := by
  rw [mem_digitSpace] at hw
  rw [map_mul, map_natCast, abs_mul, Nat.abs_cast, ← D_radix_mul_radix, Nat.cast_mul]
  calc (D (radix n q k) j : ℝ) * |σ ε (w j)|
      ≤ D (radix n q k) j * (ρ * radix n q k j) :=
        mul_le_mul_of_nonneg_left (hw j ε) (Nat.cast_nonneg _)
    _ = ρ * (D (radix n q k) j * radix n q k j) := by ring
end Nikodym.Scaffold
