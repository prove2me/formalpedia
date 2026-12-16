-- Prove2me | solution 1 for Gabric2026.djp_bound
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:06:45.752653+00:00
-- url     : https://prove2.me/submissions/ad8546bc-5f69-4147-aa0d-9f085127a72b

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Gabric2026

theorem mem_factors {α : Type*} [DecidableEq α] (u w : List α) : u ∈ factors w ↔ u <:+: w := by
  simp only [factors, List.mem_toFinset, List.mem_flatMap, List.mem_tails, List.mem_inits]
  rw [List.infix_iff_prefix_suffix]
  constructor
  · rintro ⟨t, ht, hu⟩
    exact ⟨t, hu, ht⟩
  · rintro ⟨t, hu, ht⟩
    exact ⟨t, ht, hu⟩

theorem pal_suffix_infix {α : Type*} (w : List α) (a : α) (u v : List α) (hu : u.reverse = u)
    (hv : v.reverse = v) (huv : u <:+ v) (hlt : u.length < v.length) (hvw : v <:+ w ++ [a]) :
    u <:+: w := by
  have hpre : u <+: v := by
    have h := List.reverse_prefix.2 huv
    rwa [hu, hv] at h
  rcases List.eq_nil_or_concat v with rfl | ⟨v', b, rfl⟩
  · simp at hlt
  rw [List.concat_eq_append] at hpre hvw hlt
  have hv'w : v' <:+ w := by
    have h := List.reverse_prefix.2 hvw
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append] at h
    exact List.reverse_prefix.1 (List.cons_prefix_cons.1 h).2
  have hu' : u <+: v' := by
    rcases List.prefix_concat_iff.1 hpre with h | h
    · subst h
      simp at hlt
    · exact h
  exact hu'.isInfix.trans hv'w.isInfix

theorem djp_bound_arch {α : Type*} [DecidableEq α] (w : List α) : (palFactors w).card ≤ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [palFactors, factors]
  | append_singleton w a ih =>
    have hsd : (palFactors (w ++ [a]) \ palFactors w).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [Finset.mem_sdiff, palFactors, Finset.mem_filter, mem_factors] at hx hy
      obtain ⟨⟨hxi, hxne, hxp⟩, hxn⟩ := hx
      obtain ⟨⟨hyi, hyne, hyp⟩, hyn⟩ := hy
      have hxs : x <:+ w ++ [a] :=
        (List.infix_concat_iff.1 hxi).resolve_right (fun h => hxn ⟨h, hxne, hxp⟩)
      have hys : y <:+ w ++ [a] :=
        (List.infix_concat_iff.1 hyi).resolve_right (fun h => hyn ⟨h, hyne, hyp⟩)
      rcases List.suffix_or_suffix_of_suffix hxs hys with h | h
      · rcases Nat.lt_or_ge x.length y.length with hl | hl
        · exact (hxn ⟨pal_suffix_infix w a x y hxp hyp h hl hys, hxne, hxp⟩).elim
        · exact h.eq_of_length (le_antisymm h.length_le hl)
      · rcases Nat.lt_or_ge y.length x.length with hl | hl
        · exact (hyn ⟨pal_suffix_infix w a y x hyp hxp h hl hxs, hyne, hyp⟩).elim
        · exact (h.eq_of_length (le_antisymm h.length_le hl)).symm
    calc (palFactors (w ++ [a])).card
        ≤ (palFactors (w ++ [a]) \ palFactors w).card + (palFactors w).card :=
          Finset.card_le_card_sdiff_add_card
      _ ≤ 1 + w.length := by omega
      _ = (w ++ [a]).length := by simp only [List.length_append, List.length_singleton]; omega


end Gabric2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Gabric2026 in
theorem solution {α : Type*} [DecidableEq α] (w : List α) : (palFactors w).card ≤ w.length := by
  apply Gabric2026.djp_bound_arch <;> assumption
