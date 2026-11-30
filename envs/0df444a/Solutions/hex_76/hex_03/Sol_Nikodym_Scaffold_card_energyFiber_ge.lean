-- Prove2me | solution 1 for Nikodym.Scaffold.card_energyFiber_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:54:33.723456+00:00
-- url     : https://prove2.me/submissions/65ac293e-b507-40fa-ba84-949fa856c017

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
import Theorems.hex_45.hex_62.Thm_Nikodym_Scaffold_prod_Ico_one_eq_prod_fin
import Theorems.hex_ed.hex_9e.Thm_Nikodym_Scaffold_two_mul_sub_one_div
import Theorems.hex_44.hex_0f.Thm_Nikodym_Scaffold_card_digitSpace_ge
import Theorems.hex_76.hex_15.Thm_Nikodym_Params_D_pos
import Theorems.hex_b1.hex_d7.Thm_Nikodym_Params_one_le_q_of_threshold
import Theorems.hex_71.hex_49.Thm_Nikodym_Params_prod_D_sq_le
import Theorems.hex_00.hex_7a.Thm_Nikodym_Scaffold_D_pos


set_option autoImplicit true
open Finset Real
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hK₀ : 0 < K₀)
    (hcard : Fintype.card ι = n) (hn : 1 ≤ n) (hk : 1 ≤ k) (hq : 2 ^ (n * 2 ^ k) ≤ q) (hρ : 0 ≤ ρ)
    {B : Finset (Fin k → R)}
    (hB : ((digitSpace S n q k ρ).card : ℝ) /
      (2 ^ k * ∏ i : Fin k, (Params.D n q (i.val + 2) : ℝ) ^ 2) ≤ B.card) :
    (ρ / (2 * n * K₀)) ^ (n * k) * (2 : ℝ)⁻¹ ^ k *
      (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k - 2 * k / n) ≤ (B.card : ℝ) := by
  have hq1 : 1 ≤ q := Params.one_le_q_of_threshold (h := k + 1) hq
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.succ_le_iff.mp hq1)
  have hW := card_digitSpace_ge S hK₀ hcard hn hk hq hρ
  -- Q02 for the product of the `D`s
  have hD : ∏ i : Fin k, (Params.D n q (i.val + 2) : ℝ) ^ 2 ≤ (q : ℝ) ^ (2 * k / (n : ℝ)) := by
    have h := Params.prod_D_sq_le (n := n) (q := q) (h := k + 1) hn (by omega) hq
    rw [prod_Ico_one_eq_prod_fin (fun i ↦ (Params.D n q (i + 1) : ℝ) ^ 2), two_mul_sub_one_div] at h
    exact h
  have hDpos : (0 : ℝ) < 2 ^ k * ∏ i : Fin k, (Params.D n q (i.val + 2) : ℝ) ^ 2 := by
    refine mul_pos (by positivity) (prod_pos fun i _ ↦ ?_)
    have : (1 : ℝ) ≤ Params.D n q (i.val + 2) := by exact_mod_cast Params.D_pos hq1 _
    positivity
  calc (ρ / (2 * n * K₀)) ^ (n * k) * (2 : ℝ)⁻¹ ^ k * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k - 2 * k / n)
      = ((ρ / (2 * n * K₀)) ^ (n * k) * (q : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ k)) /
          (2 ^ k * (q : ℝ) ^ (2 * k / (n : ℝ))) := by
        rw [rpow_sub hq0, inv_pow]
        field_simp
    _ ≤ ((digitSpace S n q k ρ).card : ℝ) /
          (2 ^ k * ∏ i : Fin k, (Params.D n q (i.val + 2) : ℝ) ^ 2) :=
        div_le_div₀ (Nat.cast_nonneg _) hW hDpos
          (mul_le_mul_of_nonneg_left hD (by positivity))
    _ ≤ (B.card : ℝ) := hB
end Nikodym.Scaffold
