-- Prove2me | solution 1 for DensityHalesJewett.prefixCoordinateSubspace_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:53:40.734238+00:00
-- url     : https://prove2.me/submissions/8e4770de-293e-404a-adcd-e526bda27ee3

module
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.LinearCombination
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {α : Type*} {m n : ℕ} (hmn : m ≤ n)
    (y : Fin (n - m) → α) (x : Fin m → α) :
    prefixCoordinateSubspace hmn y x = prefixCoordinateWord hmn x y := by
  funext i
  change (((prefixCoordinateEquiv hmn).symm i).elim Sum.inr (Sum.inl ∘ y)).elim id x =
    Sum.elim x y ((prefixCoordinateEquiv hmn).symm i)
  cases (prefixCoordinateEquiv hmn).symm i <;> rfl
end DensityHalesJewett
