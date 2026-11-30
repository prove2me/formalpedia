-- Prove2me | solution 1 for DensityHalesJewett.exists_density_increment_steps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:31.222638+00:00
-- url     : https://prove2.me/submissions/acac80a1-80e2-470d-9c7e-321cef17eb5b

module
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.LinearCombination
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
public import Theorems.hex_eb.hex_9f.Thm_P2M_DensityHalesJewett_Parameters___pos_ff8ab80ea9d3
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, 1 < δ + (R : ℝ) * (Parameters.γ k δ / 2) := by
  refine ⟨⌈2 / (Parameters.γ k δ)⌉₊ + 1, ?_⟩
  refine lt_trans (?_) (lt_add_of_pos_left _ hδ)
  simp only [Nat.cast_add, Nat.cast_one]
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ zero_lt_two).2
  simp only [one_mul]
  apply (div_lt_iff₀ (Parameters.γ_pos hk hδ)).1
  apply lt_of_le_of_lt (Nat.ceil_le.mp le_rfl) (by grind)
end DensityHalesJewett
