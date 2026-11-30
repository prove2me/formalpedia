-- Prove2me | solution 1 for Montgomery.exists_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:38:12.249795+00:00
-- url     : https://prove2.me/submissions/6b29ebf2-abee-4a62-8dc9-56ef17f41d22

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Theorems.hex_84.hex_5d.Thm_Montgomery_abs_eq_splitAbs
public import Theorems.hex_ba.hex_37.Thm_Montgomery_exists_split_aux

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) {v : V} {j : Fin r} (hv : part v = j) (s : ℝ)
    (z : V → ℝ) (hz : ∀ i, i ≠ j → ∑ u ∈ nbrIn G part v i, z u = s) :
    ∃ (𝒜 : List ((Fin r → V) × ℝ)) (ℬ : List (V × V × ℝ)),
      SplitOK G part v j 𝒜 ℬ ∧ SignOK j z 𝒜 ℬ ∧
      ∀ u, G.Adj v u → z u = splitValue j 𝒜 ℬ u ∧ |z u| = splitAbs j 𝒜 ℬ u := by
  obtain ⟨𝒜, ℬ, hOK, hS, hval⟩ := exists_split_aux hG hv _ z s le_rfl hz
  exact ⟨𝒜, ℬ, hOK, hS, fun u hu => ⟨hval u hu, abs_eq_splitAbs hS (hval u hu)⟩⟩
end Montgomery
