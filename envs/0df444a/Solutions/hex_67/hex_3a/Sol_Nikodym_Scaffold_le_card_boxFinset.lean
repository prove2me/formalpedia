-- Prove2me | solution 1 for Nikodym.Scaffold.le_card_boxFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:18:13.71012+00:00
-- url     : https://prove2.me/submissions/70060f9b-e324-4e23-b614-dfe5205f82d8

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Theorems.hex_71.hex_f6.Thm_Nikodym_Scaffold_mem_box
import Theorems.hex_18.hex_10.Thm_Nikodym_Scaffold_emb_apply
import Theorems.hex_6f.hex_1b.Thm_Nikodym_Scaffold_neg_mem_box_iff
import Theorems.hex_79.hex_b8.Thm_Nikodym_Scaffold_mem_boxFinset
import Theorems.hex_61.hex_5b.Thm_Nikodym_Scaffold_coe_boxFinset
attribute [local simp] Nikodym.Scaffold.mem_box
attribute [local simp] Nikodym.Scaffold.emb_apply
attribute [local simp] Nikodym.Scaffold.neg_mem_box_iff
attribute [local simp] Nikodym.Scaffold.mem_boxFinset
attribute [local simp] Nikodym.Scaffold.coe_boxFinset

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (h : Scaffold b σ φ K₀ K₁) (hK₀ : 0 < K₀) {T : ℝ} (hT : 0 ≤ T) :
    (T / (Fintype.card ι * K₀)) ^ Fintype.card ι ≤ ((h.boxFinset T).card : ℝ) := by
  classical
  set n := Fintype.card ι with hn
  set m : ℕ := ⌊T / (n * K₀)⌋₊ with hm
  set C : Finset (κ → ℤ) := Fintype.piFinset fun _ : κ ↦ Finset.Icc (-(m : ℤ)) m with hC
  -- the coefficient vectors map into the box
  have hmaps : Set.MapsTo (fun c : κ → ℤ ↦ ∑ k, c k • b k) C (h.boxFinset T) := by
    intro c hc
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hc
    rw [Finset.mem_coe, h.mem_boxFinset]
    intro i
    have hc' : ∀ k, |(c k : ℝ)| ≤ m := fun k ↦ by
      have := hc k
      rw [Finset.mem_Icc] at this
      rw [abs_le]
      constructor
      · exact_mod_cast this.1
      · exact_mod_cast this.2
    calc |σ i (∑ k, c k • b k)| = |∑ k, (c k : ℝ) * σ i (b k)| := by
          simp [map_sum, zsmul_eq_mul]
      _ ≤ ∑ k, |(c k : ℝ)| * |σ i (b k)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          simp [abs_mul]
      _ ≤ ∑ _k : κ, (m : ℝ) * K₀ :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul (hc' k) (h.basis_bound i k) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = n * K₀ * m := by simp [h.card_eq, hn]; ring
      _ ≤ T := by
          rcases Nat.eq_zero_or_pos n with h0 | hpos
          · simp [h0, hT]
          · have hnK : 0 < (n : ℝ) * K₀ := by positivity
            have := Nat.floor_le (div_nonneg hT hnK.le)
            rw [← hm, le_div_iff₀ hnK] at this
            linarith
  -- the coefficient map is injective
  have hinj : Set.InjOn (fun c : κ → ℤ ↦ ∑ k, c k • b k) C := by
    intro c _ c' _ hcc
    have := congrArg (fun y ↦ (b.repr y : κ → ℤ)) hcc
    simpa only [Module.Basis.repr_sum_self] using this
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  -- count the coefficient vectors
  have hC_card : C.card = (2 * m + 1) ^ n := by
    rw [hC, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, ← h.card_eq, Int.card_Icc]
    congr 1
    omega
  -- compare with the real bound
  have hle : T / (n * K₀) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (T / (n * K₀))
    rw [← hm] at this
    push_cast
    linarith
  calc (T / (n * K₀)) ^ n ≤ ((2 * m + 1 : ℕ) : ℝ) ^ n :=
        pow_le_pow_left₀ (div_nonneg hT (by positivity)) hle n
    _ = (C.card : ℝ) := by rw [hC_card]; push_cast; ring
    _ ≤ ((h.boxFinset T).card : ℝ) := by exact_mod_cast hcard
end Nikodym.Scaffold
