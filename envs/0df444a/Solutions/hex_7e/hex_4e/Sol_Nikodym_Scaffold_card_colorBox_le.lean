-- Prove2me | solution 1 for Nikodym.Scaffold.card_colorBox_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:36:19.9324+00:00
-- url     : https://prove2.me/submissions/9e484bc0-46e4-4b07-aa52-445720749f9e

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Theorems.hex_e9.hex_3b.Thm_Nikodym_Scaffold_card_colorBox
import Theorems.hex_76.hex_15.Thm_Nikodym_Params_D_pos
import Theorems.hex_00.hex_7a.Thm_Nikodym_Scaffold_D_pos


set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
variable (n q k)
variable {n q k}
namespace Nikodym.Scaffold
theorem _root_.solution (hq : 1 ≤ q) :
    (colorBox n q k).card ≤ 2 ^ k * ∏ i : Fin k, Params.D n q (i.val + 2) ^ 2 := by
  rw [card_colorBox]
  calc ∏ i : Fin k, (Params.D n q (i.val + 2) ^ 2 + 1)
      ≤ ∏ i : Fin k, 2 * Params.D n q (i.val + 2) ^ 2 := by
        refine Finset.prod_le_prod' fun i _ ↦ ?_
        have h1 : 1 ≤ Params.D n q (i.val + 2) ^ 2 := Nat.one_le_pow _ _ (Params.D_pos hq _)
        omega
    _ = 2 ^ k * ∏ i : Fin k, Params.D n q (i.val + 2) ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
end Nikodym.Scaffold
