-- Prove2me | solution 1 for Cycbp.extract
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:56:18.475575+00:00
-- url     : https://prove2.me/submissions/7f4123e0-23a1-4a25-a345-ba0a702f5de9

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Theorems.hex_fa.hex_ba.Thm_Cycbp_extract_case1
import Theorems.hex_83.hex_30.Thm_Cycbp_extract_case2

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- A walk from inside `M` to outside `M` crosses an edge leaving `M`. -/
theorem exit_edge (M : Set V) {a b : V} (w : G.Walk a b) : a ∈ M → b ∉ M →
    ∃ c z, c ∈ M ∧ z ∉ M ∧ G.Adj c z := by
  induction w with
  | nil => intro ha hb; exact absurd ha hb
  | @cons a' v b' h w ih =>
    intro ha hb
    by_cases hm : v ∈ M
    · exact ih hm hb
    · exact ⟨a', v, ha, hm, h⟩

variable [DecidableEq V]

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

theorem mem_pset {n : ℕ} {f : ℕ → V} {z : V} : z ∈ pset n f ↔ ∃ i, i < n ∧ f i = z := by
  simp [pset]

theorem pset_card {n : ℕ} {f : ℕ → V} {a b : V} (hf : IsPathFn G n f a b) : (pset n f).card = n := by
  unfold pset
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj e
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  exact hf.inj i j hi hj e

end Cycbp

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
variable (hk5 : 5 ≤ k) {x y : V} {d : ℕ} {p : ℕ → V} (hP : IsPathFn G (d + 1) p x y)
  (hd : d + 2 ≤ k) {q : ℕ → V} {a b : V} (hQ : IsPathFn G k q a b)
include hk5 hP hd hQ

open Classical in
/-- **The extraction lemma** (with the padding to `k + 1` vertices). -/
theorem solution [Fintype V] (hko : k % 2 = 1) (hreach : G.Reachable x a)
    (hbig : k + 1 ≤ (Finset.univ.filter (G.Reachable x)).card) :
    ∃ M W, Extracted G k x y M W ∧ k + 1 ≤ M.card := by
  obtain ⟨M0, W, hE⟩ : ∃ M W, Extracted G k x y M W := by
    by_cases h1 : (pset (d + 1) p ∩ pset k q).card ≤ 1
    · exact extract_case2 hk5 hP hd hQ hko h1 hreach
    · exact extract_case1 hk5 hP hd hQ (by omega)
  obtain ⟨⟨w0, w1, hW⟩, hWM, hxM, hyM, hcard, hlink⟩ := hE
  have hk : k ≤ M0.card := by
    rw [← pset_card hW]
    exact Finset.card_le_card (fun z hz => by obtain ⟨s, hs, rfl⟩ := mem_pset.mp hz; exact hWM s hs)
  by_cases hbig0 : k + 1 ≤ M0.card
  · exact ⟨M0, W, ⟨⟨w0, w1, hW⟩, hWM, hxM, hyM, hcard, hlink⟩, hbig0⟩
  obtain ⟨z0, hz0, hz0M⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := M0)
    (t := Finset.univ.filter (G.Reachable x)) (by omega)
  obtain ⟨wz⟩ := (Finset.mem_filter.mp hz0).2
  obtain ⟨c, z, hc, hz, hcz⟩ := exit_edge (↑M0 : Set V) wz hxM hz0M
  refine ⟨insert z M0, W, ⟨⟨w0, w1, hW⟩, fun s hs => Finset.mem_insert_of_mem (hWM s hs),
    Finset.mem_insert_of_mem hxM, Finset.mem_insert_of_mem hyM, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem hz]; omega
  · intro z' hz'
    rcases Finset.mem_insert.mp hz' with rfl | hz'
    · obtain ⟨s, hs, w', hw'⟩ := hlink c hc
      refine ⟨s, hs, Walk.cons hcz.symm w', fun v' hv' => ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hv'
      rcases hv' with rfl | hv'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hw' v' hv')
    · obtain ⟨s, hs, w', hw'⟩ := hlink z' hz'
      exact ⟨s, hs, w', fun v' hv' => Finset.mem_insert_of_mem (hw' v' hv')⟩
  · rw [Finset.card_insert_of_notMem hz]; omega
