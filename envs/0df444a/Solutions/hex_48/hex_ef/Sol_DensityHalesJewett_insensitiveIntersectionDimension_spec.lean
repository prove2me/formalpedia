-- Prove2me | solution 1 for DensityHalesJewett.insensitiveIntersectionDimension_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:04:08.630295+00:00
-- url     : https://prove2.me/submissions/9a01883a-a682-49c0-90d9-fd3dc40416b9

module
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k m : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ) (hm : insensitiveIntersectionDimension k δ ≤ m) :
    ((k : ℝ) / (k + 1)) ^ m ≤ Parameters.η k δ := by
  classical
  rw [insensitiveIntersectionDimension, dif_pos ⟨hk, hδ₀⟩] at hm
  refine (pow_le_pow_of_le_one (by positivity) ?_ hm).trans ?_
  · exact (div_le_one (by positivity : 0 < (k + 1 : ℝ))).mpr (by norm_num)
  · exact (Nat.find_spec (exists_restrictedParameterWords_decay hk hδ₀)).le
end DensityHalesJewett
