-- Prove2me | solution 1 for P2M_DensityHalesJewett_Parameters___le_one_102c1e3893ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:31.971392+00:00
-- url     : https://prove2.me/submissions/726f07a0-5a44-4d54-b525-1b86127244dd

module
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Mathlib.Tactic.Linarith
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
public import Theorems.hex_a7.hex_71.Thm_P2M_DensityHalesJewett_Parameters_m__pos_fc076a8eda38
public import Theorems.hex_0e.hex_f7.Thm_DensityHalesJewett_Parameters_power_difference_mono
public import Theorems.hex_0c.hex_4b.Thm_P2M_DensityHalesJewett_Parameters___denominator_pos_a476184adaa5
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.Parameters
namespace DensityHalesJewett.Parameters
theorem _root_.solution {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ₁ : δ ≤ 1) :
    θ k δ ≤ 1 := by
  unfold θ
  have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) ^ m₀ k δ - (k : ℝ) ^ m₀ k δ :=
    θ_denominator_pos hk δ
  have h_one_le_diff : 1 ≤ ((k + 1 : ℕ) : ℝ) ^ m₀ k δ - (k : ℝ) ^ m₀ k δ := by
    have h1 : ((k + 1 : ℕ) : ℝ) ^ 1 - (k : ℝ) ^ 1 = (1 : ℝ) := by norm_num
    simpa [h1] using power_difference_mono k (Nat.succ_le_of_lt (m₀_pos k δ))
  apply (div_le_one hden_pos).mpr
  linarith [hδ₁, h_one_le_diff]
end DensityHalesJewett.Parameters
