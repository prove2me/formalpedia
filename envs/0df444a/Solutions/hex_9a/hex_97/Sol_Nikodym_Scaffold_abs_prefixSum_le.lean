-- Prove2me | solution 1 for Nikodym.Scaffold.abs_prefixSum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:19:26.129135+00:00
-- url     : https://prove2.me/submissions/3f70c022-78e9-42cc-bf0e-0294cc579b1e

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
    (hw : w ∈ digitSpace S n q k ρ) (i : Fin k) (ε : ι) :
    |σ ε (prefixSum n q k w i)| ≤ ρ * (i.val + 1) * Params.D n q (i.val + 2) := by
  unfold prefixSum
  rw [map_sum]
  calc |∑ j ∈ Finset.Iic i, σ ε ((D (radix n q k) j : R) * w j)|
      ≤ ∑ j ∈ Finset.Iic i, |σ ε ((D (radix n q k) j : R) * w j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ (Finset.Iic i).card • (ρ * Params.D n q (i.val + 2)) := by
        refine Finset.sum_le_card_nsmul _ _ _ fun j hj ↦ ?_
        refine (abs_term_le S hw j ε).trans ?_
        have hji : j ≤ i := Finset.mem_Iic.mp hj
        have hji' : j.val ≤ i.val := hji
        have hD := Params.D_mono (n := n) (q := q) hq (j := j.val + 2) (i := i.val + 2)
          (by omega) (by omega)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hD) hρ
    _ = ρ * (i.val + 1) * Params.D n q (i.val + 2) := by
        rw [Fin.card_Iic, nsmul_eq_mul]
        push_cast
        ring
end Nikodym.Scaffold
