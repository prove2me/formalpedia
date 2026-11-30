-- Prove2me | solution 1 for DensityHalesJewett.restrictedParameterWords_density_le_eta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:05:11.170894+00:00
-- url     : https://prove2.me/submissions/42c31366-f6e5-494f-bd9b-c1e946d83d65

module
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Theorems.hex_48.hex_ef.Thm_DensityHalesJewett_insensitiveIntersectionDimension_spec
public import Theorems.hex_b9.hex_b7.Thm_DensityHalesJewett_restrictedParameterWords_density

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k m : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ)
    (hm_large : insensitiveIntersectionDimension k δ ≤ m) :
    ((restrictedParameterWords k m).dens : ℝ) ≤ Parameters.η k δ := by
  rw [restrictedParameterWords_density]
  exact insensitiveIntersectionDimension_spec hk hδ₀ hm_large
end DensityHalesJewett
