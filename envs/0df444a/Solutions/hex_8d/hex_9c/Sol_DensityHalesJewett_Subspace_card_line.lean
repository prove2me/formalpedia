-- Prove2me | solution 1 for DensityHalesJewett.Subspace.card_line
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:21.128352+00:00
-- url     : https://prove2.me/submissions/4e6bcd0c-8f1a-4e7f-80ae-51154766adeb

module
public import Definitions.hex_3f.hex_1a.Def_DensityHalesJewett_GrahamRothschild
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.Linarith
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.Subspace
namespace DensityHalesJewett.Subspace
theorem _root_.solution (k m : ℕ) (hk : 0 < k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))] :
    Fintype.card (Combinatorics.Line (Fin k) (Fin m)) = (k + 1) ^ m - k ^ m := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [Fintype.card_congr (lineIndexEquiv (Fin k) (Fin m)),
    Fintype.card_subtype_compl (fun f : Fin m → Option (Fin k) ↦ ∀ i, f i ≠ none),
    Fintype.card_pi_const, Fintype.card_option, Fintype.card_fin,
    Fintype.card_congr (fixedIndexWordEquiv (Fin k) (Fin m)),
    Fintype.card_pi_const, Fintype.card_fin]
end DensityHalesJewett.Subspace
