-- Prove2me | solution 1 for GMRDiversity.lemma_1_span
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:07:04.090133+00:00
-- url     : https://prove2.me/submissions/ad140b9a-8379-404b-bbef-0f3ba9f23ccd

import Mathlib
import Definitions.hex_bd.hex_63.Def_GMRDiversity_LivePoolPolicy
import Definitions.hex_03.hex_72.Def_GMRDiversity_poolSpan

section
namespace GMRDiversity
open ExtremalForrelation.Nonadaptive

namespace Dev.Sp

theorem fst_mem_of_keep {n w : ℕ} (π : LivePoolPolicy n w) (t : ℕ) (P : List (Cand n))
    (a : Option (Fin P.length × Fin P.length)) (z : Cand n) (r : Bool) (P' : List (Cand n))
    (hP' : P' ∈ (π.keep t P a z r).support) :
    poolSpan P' ≤ poolSpan P ⊔ Submodule.span (ZMod 2) {z.1} := by
  unfold poolSpan
  rw [Submodule.span_le]
  rintro _ ⟨y, hy, rfl⟩
  have hv := (π.keep_valid t P a z r P' hP').2 y hy
  have hmap : y.1 ∈ Submodule.map (LinearMap.fst (ZMod 2) (V n) (ZMod 2))
      (Submodule.span (ZMod 2) {u | u ∈ P ∨ u = z}) := ⟨y, hv, rfl⟩
  rw [Submodule.map_span] at hmap
  have hle : Submodule.span (ZMod 2) (LinearMap.fst (ZMod 2) (V n) (ZMod 2) '' {u | u ∈ P ∨ u = z})
      ≤ Submodule.span (ZMod 2) {a | ∃ y ∈ P, y.1 = a} ⊔ Submodule.span (ZMod 2) {z.1} := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu | hu, rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨u, hu, rfl⟩)
    · subst hu
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  exact hle hmap

end Dev.Sp

open Dev.Sp in
theorem chk_lemma_1_span {n w : ℕ} (π : LivePoolPolicy n w) (t : ℕ) (P : List (Cand n))
    (a : Option (Fin P.length × Fin P.length)) (z : Cand n) (r : Bool) (P' : List (Cand n))
    (hP' : P' ∈ (π.keep t P a z r).support) :
    (∀ i j : Fin P.length, z = P.get i + P.get j →
      z.1 ∈ Submodule.span (ZMod 2) {(P.get i).1, (P.get j).1} ∧ poolSpan P' ≤ poolSpan P) ∧
    poolSpan P' ≤ poolSpan P ⊔ Submodule.span (ZMod 2) {z.1} ∧
    (∀ (j : ℕ) (A : Fin (j - 1) → V n), poolSpan P' ≤ Submodule.span (ZMod 2) (Set.range A) →
      Module.finrank (ZMod 2) (poolSpan P') ≤ min w (j - 1)) := by
  have hA := fst_mem_of_keep π t P a z r P' hP'
  refine ⟨?_, hA, ?_⟩
  · intro i j hz
    have hzf : z.1 = (P.get i).1 + (P.get j).1 := by rw [hz]; rfl
    have hz1 : z.1 ∈ Submodule.span (ZMod 2) {(P.get i).1, (P.get j).1} := by
      rw [hzf]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    refine ⟨hz1, ?_⟩
    refine hA.trans (sup_le le_rfl ?_)
    rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [hzf]
    exact Submodule.add_mem _
      (Submodule.subset_span ⟨P.get i, List.get_mem _ _, rfl⟩)
      (Submodule.subset_span ⟨P.get j, List.get_mem _ _, rfl⟩)
  · intro j A hle
    refine le_min ?_ ?_
    · classical
      have hlen := (π.keep_valid t P a z r P' hP').1
      have hset : {a | ∃ y ∈ P', y.1 = a} = ↑((P'.map Prod.fst).toFinset) := by
        ext x; simp
      unfold poolSpan
      rw [hset]
      refine (finrank_span_finset_le_card _).trans ?_
      refine (List.toFinset_card_le _).trans ?_
      simpa using hlen
    · calc Module.finrank (ZMod 2) (poolSpan P')
          ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range A)) :=
            Submodule.finrank_mono hle
        _ ≤ Fintype.card (Fin (j - 1)) := finrank_range_le_card A
        _ = j - 1 := Fintype.card_fin _

end GMRDiversity
end

theorem solution : type_of% @GMRDiversity.chk_lemma_1_span := @GMRDiversity.chk_lemma_1_span
