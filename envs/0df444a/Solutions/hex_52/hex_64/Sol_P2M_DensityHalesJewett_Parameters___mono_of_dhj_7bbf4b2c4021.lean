-- Prove2me | solution 1 for P2M_DensityHalesJewett_Parameters___mono_of_dhj_7bbf4b2c4021
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:31.516891+00:00
-- url     : https://prove2.me/submissions/a7f19d98-a60b-4ec3-85e6-e96749be15b0

module
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Mathlib.Tactic.Linarith
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
public import Theorems.hex_d8.hex_81.Thm_P2M_DensityHalesJewett_Parameters_m__antitone_4403cbb4a0d7
public import Theorems.hex_0e.hex_f7.Thm_DensityHalesJewett_Parameters_power_difference_mono
public import Theorems.hex_0c.hex_4b.Thm_P2M_DensityHalesJewett_Parameters___denominator_pos_a476184adaa5

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.Parameters
namespace DensityHalesJewett.Parameters
theorem _root_.solution {k : ℕ} (hk : 2 ≤ k) (hDHJ : HasDensityHJ k) {δ ρ : ℝ}
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) : θ k δ ≤ θ k ρ := by
  unfold θ
  refine div_le_div₀ ?_ (by linarith) (θ_denominator_pos hk ρ) ?_
  · exact div_nonneg (hδ.trans_le hδρ).le (by norm_num)
  · exact power_difference_mono k <| m₀_antitone hDHJ hδ hδρ
end DensityHalesJewett.Parameters
