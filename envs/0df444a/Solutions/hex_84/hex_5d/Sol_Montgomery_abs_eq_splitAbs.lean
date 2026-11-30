-- Prove2me | solution 1 for Montgomery.abs_eq_splitAbs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:21:09.921433+00:00
-- url     : https://prove2.me/submissions/a318d063-b731-417b-9588-7274566ee723

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Theorems.hex_4b.hex_f5.Thm_Montgomery_list_sum_map_neg

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {j : Fin r} {z : V → ℝ} {𝒜 : List ((Fin r → V) × ℝ)}
    {ℬ : List (V × V × ℝ)} (hS : SignOK j z 𝒜 ℬ) {u : V} (hu : z u = splitValue j 𝒜 ℬ u) :
    |z u| = splitAbs j 𝒜 ℬ u := by
  rcases le_total 0 (z u) with hz | hz
  · have hA : ∀ p ∈ 𝒜, 0 ≤ termA j u p := by
      intro p hp
      unfold termA
      split_ifs with hT
      · obtain ⟨i, hi, rfl⟩ := hT
        have := hS.1 p hp i hi
        rcases hz.lt_or_eq with hz' | hz'
        · exact (pos_of_mul_pos_left this hz'.le).le
        · rw [← hz', mul_zero] at this
          exact absurd this (lt_irrefl 0)
      · exact le_rfl
    have hB : ∀ p ∈ ℬ, 0 ≤ termB u p := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := hS.2 p hp
      unfold termB
      have hu2 : u ≠ p.2.1 := fun h => by rw [h] at hz; linarith
      rw [if_neg hu2]
      split_ifs <;> linarith
    rw [abs_of_nonneg hz, hu, splitValue, splitAbs,
      List.map_congr_left fun p hp => abs_of_nonneg (hA p hp),
      List.map_congr_left fun p hp => abs_of_nonneg (hB p hp)]
  · have hA : ∀ p ∈ 𝒜, termA j u p ≤ 0 := by
      intro p hp
      unfold termA
      split_ifs with hT
      · obtain ⟨i, hi, rfl⟩ := hT
        have := hS.1 p hp i hi
        rcases hz.lt_or_eq with hz' | hz'
        · nlinarith
        · rw [hz', mul_zero] at this
          exact absurd this (lt_irrefl 0)
      · exact le_rfl
    have hB : ∀ p ∈ ℬ, termB u p ≤ 0 := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := hS.2 p hp
      unfold termB
      have hu1 : u ≠ p.1 := fun h => by rw [h] at hz; linarith
      rw [if_neg hu1]
      split_ifs <;> linarith
    rw [abs_of_nonpos hz, hu, splitValue, splitAbs,
      List.map_congr_left fun p hp => abs_of_nonpos (hA p hp),
      List.map_congr_left fun p hp => abs_of_nonpos (hB p hp), list_sum_map_neg,
      list_sum_map_neg]
    ring
end Montgomery
