-- Prove2me | solution 1 for P2M_DensityHalesJewett_Parameters___pos_23b606dc2fe4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:31.072932+00:00
-- url     : https://prove2.me/submissions/245e15b4-620f-4ee6-89a0-c0402ba301d2

module
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Mathlib.Tactic.Linarith
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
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
theorem _root_.solution {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) : 0 < θ k δ := by
  unfold θ
  exact div_pos (by positivity) (θ_denominator_pos hk δ)
end DensityHalesJewett.Parameters
