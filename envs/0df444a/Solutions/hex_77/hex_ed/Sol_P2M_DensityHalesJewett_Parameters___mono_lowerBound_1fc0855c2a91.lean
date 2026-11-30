-- Prove2me | solution 1 for P2M_DensityHalesJewett_Parameters___mono_lowerBound_1fc0855c2a91
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:05:16.024962+00:00
-- url     : https://prove2.me/submissions/485b0c59-8b1c-4663-9b21-8a10382159e4

module
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Mathlib.Tactic.Linarith
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
public import Theorems.hex_07.hex_37.Thm_P2M_DensityHalesJewett_Parameters___mono_b48c432ef482
public import Theorems.hex_eb.hex_9f.Thm_P2M_DensityHalesJewett_Parameters___pos_ff8ab80ea9d3

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.Parameters
namespace DensityHalesJewett.Parameters
theorem _root_.solution {k : ℕ} (hk : 2 ≤ k) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    0 < γ k δ₀ ∧ ∀ ρ, δ₀ ≤ ρ → γ k δ₀ ≤ γ k ρ := by
  constructor
  · exact γ_pos hk hδ₀
  · intro ρ hδρ
    exact γ_mono hk hδ₀ hδρ
end DensityHalesJewett.Parameters
