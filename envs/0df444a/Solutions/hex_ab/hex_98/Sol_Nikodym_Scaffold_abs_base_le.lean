-- Prove2me | solution 1 for Nikodym.Scaffold.abs_base_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:19:54.829133+00:00
-- url     : https://prove2.me/submissions/c7ad4622-7256-49df-a860-be2860a82bd8

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Theorems.hex_72.hex_8f.Thm_Nikodym_Scaffold_abs_term_le
import Theorems.hex_56.hex_ac.Thm_Nikodym_Params_D_mono


set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hq : 1 ≤ q) (hρ : 0 ≤ ρ) {w : Fin k → R}
    (hw : w ∈ digitSpace S n q k ρ) (ε : ι) :
    |σ ε (base n q k w)| ≤ ρ * k * Params.D n q (k + 1) := by
  unfold base
  rw [map_sum]
  calc |∑ j, σ ε ((D (radix n q k) j : R) * w j)|
      ≤ ∑ j, |σ ε ((D (radix n q k) j : R) * w j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (Finset.univ : Finset (Fin k)).card • (ρ * Params.D n q (k + 1)) := by
        refine Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ ?_
        refine (abs_term_le S hw j ε).trans ?_
        have hjk := j.isLt
        have hD := Params.D_mono (n := n) (q := q) hq (j := j.val + 2) (i := k + 1)
          (by omega) (by omega)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hD) hρ
    _ = ρ * k * Params.D n q (k + 1) := by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
end Nikodym.Scaffold
