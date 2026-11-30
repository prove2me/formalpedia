-- Prove2me | solution 1 for DensityHalesJewett.IsInsensitive.exists_disjoint_subspaces_iInter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:03:45.859267+00:00
-- url     : https://prove2.me/submissions/fe6d323c-020b-4b57-a08a-b309d616648c

module
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Preorder.Finite
public import Definitions.hex_6b.hex_1d.Def_DensityHalesJewett_Insensitive
public import Theorems.hex_08.hex_1b.Thm_DensityHalesJewett_IsInsensitive_intersectionTilingBound_spec

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.IsInsensitive
namespace DensityHalesJewett.IsInsensitive
theorem _root_.solution {k : ℕ} (r m n : ℕ) (hDHJ : HasDensityHJ k)
    (hr₀ : 1 ≤ r) (hrk : r ≤ k) (hm : 1 ≤ m)
    (β : ℝ) (hβ₀ : 0 < β)
    (hn : intersectionTilingBound k r m β ≤ n)
    (D : Fin r → Finset (Fin n → Fin (k + 1)))
    (hD : ∀ i, IsInsensitive (Fin.castLE hrk i).castSucc (Fin.last k) (D i))
    (hDβ : 2 * r * β ≤ ((intersection D).dens : ℝ)) :
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)),
      𝒱.Finite ∧
      (∀ V ∈ 𝒱, Subspace.IsContained V (intersection D)) ∧
      (𝒱.PairwiseDisjoint fun V ↦ (Subspace.range V : Set (Fin n → Fin (k + 1)))) ∧
      ((uncovered (intersection D) 𝒱).dens : ℝ) < 2 * r * β :=
  intersectionTilingBound_spec k r m n hDHJ hr₀ hrk hm hβ₀ hn hr₀ hrk D hD hDβ
end DensityHalesJewett.IsInsensitive
