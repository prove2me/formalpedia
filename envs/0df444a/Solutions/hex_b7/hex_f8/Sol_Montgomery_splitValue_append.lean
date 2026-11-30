-- Prove2me | solution 1 for Montgomery.splitValue_append
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:17:56.841937+00:00
-- url     : https://prove2.me/submissions/283cf5c9-bc93-4edc-bad9-ba093fcc9f9d

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_06.hex_55.Def_Montgomery_Split

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (j : Fin r) (𝒜₁ 𝒜₂ : List ((Fin r → V) × ℝ))
    (ℬ₁ ℬ₂ : List (V × V × ℝ)) (u : V) :
    splitValue j (𝒜₁ ++ 𝒜₂) (ℬ₁ ++ ℬ₂) u = splitValue j 𝒜₁ ℬ₁ u + splitValue j 𝒜₂ ℬ₂ u := by
  simp only [splitValue, List.map_append, List.sum_append]
  ring
end Montgomery
