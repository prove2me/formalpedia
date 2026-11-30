-- Prove2me | solution 1 for P2M_DensityHalesJewett_Parameters___mono_8d3684f81348
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:02:00.290141+00:00
-- url     : https://prove2.me/submissions/79732b36-8954-49cf-9c03-b3f7bf804e59

module
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Mathlib.Tactic.Linarith
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
public import Theorems.hex_dc.hex_f5.Thm_P2M_DensityHalesJewett_Parameters___mono_61142a2efb80
public import Theorems.hex_5a.hex_5d.Thm_P2M_DensityHalesJewett_Parameters___pos_23b606dc2fe4

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.Parameters
namespace DensityHalesJewett.Parameters
theorem _root_.solution {k : ℕ} (hk : 2 ≤ k) {δ ρ : ℝ}
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) : η k δ ≤ η k ρ := by
  unfold η
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · apply div_le_div_of_nonneg_right
    · exact mul_le_mul hδρ (θ_mono hk hδ hδρ) (θ_pos hk hδ).le
        (hδ.trans_le hδρ).le
    · norm_num
  · exact div_le_div_of_nonneg_right (θ_mono hk hδ hδρ) (by norm_num)
  · exact div_le_div_of_nonneg_right hδρ (by norm_num)
end DensityHalesJewett.Parameters
