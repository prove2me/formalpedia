-- Prove2me | solution 1 for DensityHalesJewett.firstFailureFamily_facts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:23.155636+00:00
-- url     : https://prove2.me/submissions/ed7f3d9c-3136-42fe-8f41-03039e099ec3

module
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Theorems.hex_f2.hex_f3.Thm_DensityHalesJewett_firstFailureFamily_isInsensitive
public import Theorems.hex_6c.hex_31.Thm_DensityHalesJewett_firstFailureFamily_intersection
public import Theorems.hex_4b.hex_e0.Thm_DensityHalesJewett_firstFailurePiece_biUnion
public import Theorems.hex_0c.hex_55.Thm_DensityHalesJewett_firstFailurePiece_pairwiseDisjoint

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k : ℕ} {ι : Type*}
    [Fintype (ι → Fin (k + 1))] [DecidableEq (ι → Fin (k + 1))]
    (C : Fin k → Finset (ι → Fin (k + 1)))
    (hC : ∀ i, IsInsensitive i.castSucc (Fin.last k) (C i)) (i : Fin k) :
    (∀ j, IsInsensitive j.castSucc (Fin.last k) (firstFailureFamily C i j)) ∧
      IsInsensitive.intersection (firstFailureFamily C i) = firstFailurePiece C i ∧
      Finset.univ.biUnion (firstFailurePiece C) = (IsInsensitive.intersection C)ᶜ ∧
      (Set.univ : Set (Fin k)).PairwiseDisjoint fun j ↦
        (firstFailurePiece C j : Set (ι → Fin (k + 1))) :=
  ⟨firstFailureFamily_isInsensitive C hC i,
    firstFailureFamily_intersection C i, firstFailurePiece_biUnion C,
    firstFailurePiece_pairwiseDisjoint C⟩
end DensityHalesJewett
