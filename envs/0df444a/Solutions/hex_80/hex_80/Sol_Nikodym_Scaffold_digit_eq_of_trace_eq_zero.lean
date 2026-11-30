-- Prove2me | solution 1 for Nikodym.Scaffold.digit_eq_of_trace_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:50:51.85034+00:00
-- url     : https://prove2.me/submissions/32addc0e-b269-47c1-befd-85fde085e845

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Theorems.hex_87.hex_d8.Thm_Nikodym_Scaffold_rho_pos
import Theorems.hex_f6.hex_9c.Thm_Nikodym_Scaffold_rho_mul_eq
import Theorems.hex_66.hex_5a.Thm_Nikodym_Scaffold_prefixSum_eq_prefixSumBelow_add
import Theorems.hex_ce.hex_3e.Thm_Nikodym_Scaffold_abs_prefixSumBelow_le
import Theorems.hex_76.hex_15.Thm_Nikodym_Params_D_pos
import Theorems.hex_00.hex_7a.Thm_Nikodym_Scaffold_D_pos
import Theorems.hex_45.hex_71.Thm_Nikodym_Scaffold_D_radix
import Theorems.hex_bd.hex_5c.Thm_Nikodym_Scaffold_decoding_eq
import Theorems.hex_22.hex_51.Thm_Nikodym_Scaffold_norm_emb_le
import Theorems.hex_3f.hex_5b.Thm_Nikodym_Scaffold_radix_pos
import Theorems.hex_56.hex_aa.Thm_Nikodym_Scaffold_trace_prefixSum_eq_of_color_eq


set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n)
    (hn1 : 1 ≤ n) (hq1 : 1 ≤ q) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n))
    {w w' : Fin k → R} (hw : w ∈ digitSpace S n q k ρ) (hw' : w' ∈ digitSpace S n q k ρ)
    (hc : color σ n q k w = color σ n q k w') (i : Fin k)
    (ht : trace σ (w i * (prefixSum n q k w' i - prefixSum n q k w i)) = 0) : w i = w' i := by
  have hρ0 : 0 ≤ ρ := (rho_pos hn1 hρ).le
  set Di : ℕ := D (radix n q k) i with hDi
  have hDpos : 0 < Di := D_pos _ (radix_pos hq1) i
  have hDi' : (Di : ℝ) = Params.D n q (i.val + 1) := by rw [hDi, D_radix]
  have hx := trace_prefixSum_eq_of_color_eq n q k S hc i
  rw [prefixSum_eq_prefixSumBelow_add w, prefixSum_eq_prefixSumBelow_add w'] at hx ht
  refine S.decoding_eq (Q := (Di : ℤ)) (by exact_mod_cast hDpos) (u := prefixSumBelow n q k w i)
    (u' := prefixSumBelow n q k w' i) ?_ ?_ ?_
  · push_cast
    exact hx
  · push_cast
    exact ht
  · push_cast
    have hu := norm_emb_le fun ε ↦ abs_prefixSumBelow_le S hq1 hρ0 hw i ε
    have hu' := norm_emb_le fun ε ↦ abs_prefixSumBelow_le S hq1 hρ0 hw' i ε
    rw [hn] at hu hu'
    rw [hDi']
    have hD1 : (1 : ℝ) ≤ Params.D n q (i.val + 1) := by exact_mod_cast Params.D_pos hq1 _
    have hi : (i.val : ℝ) ≤ k + 1 := by
      have := i.isLt
      exact_mod_cast (by omega : i.val ≤ k + 1)
    have hrs := rho_mul_eq hn1 hρ
    have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hb : Real.sqrt n * (ρ * i.val * Params.D n q (i.val + 1)) ≤
        (Params.D n q (i.val + 1) : ℝ) / 100 := by
      calc Real.sqrt n * (ρ * i.val * Params.D n q (i.val + 1))
          = ρ * i.val * Real.sqrt n * Params.D n q (i.val + 1) := by ring
        _ ≤ ρ * (k + 1) * Real.sqrt n * Params.D n q (i.val + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hρ0) hs)
              (Nat.cast_nonneg _)
        _ = (Params.D n q (i.val + 1) : ℝ) / 100 := by rw [hrs]; ring
    linarith
end Nikodym.Scaffold
