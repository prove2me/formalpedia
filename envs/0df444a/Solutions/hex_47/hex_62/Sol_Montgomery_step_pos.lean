-- Prove2me | solution 1 for Montgomery.step_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:23:18.666773+00:00
-- url     : https://prove2.me/submissions/0541d5d7-da52-4f59-8ff6-56daebcadc2b

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Theorems.hex_be.hex_fe.Thm_Montgomery_mem_nbrIn_iff


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) {v : V} {j : Fin r} (hv : part v = j) (z : V → ℝ)
    (s : ℝ) (hs : ∀ i, i ≠ j → ∑ u ∈ nbrIn G part v i, z u = s) {us : V} (husN : G.Adj v us)
    (hpos : 0 < z us) (hmin : ∀ u, G.Adj v u → z u ≠ 0 → |z us| ≤ |z u|) :
    ∃ (z' : V → ℝ) (s' : ℝ) (𝒜₀ : List ((Fin r → V) × ℝ)) (ℬ₀ : List (V × V × ℝ)),
      SplitOK G part v j 𝒜₀ ℬ₀ ∧ SignOK j z 𝒜₀ ℬ₀ ∧ (∀ u, z' u = 0 ∨ 0 < z' u * z u) ∧
      z' us = 0 ∧ (∀ i, i ≠ j → ∑ u ∈ nbrIn G part v i, z' u = s') ∧
      ∀ u, z u = splitValue j 𝒜₀ ℬ₀ u + z' u := by
  classical
  set istar := part us with histar
  have histar_ne : istar ≠ j := by
    rw [← hv]
    exact (hG v us husN).symm
  have hus_mem : us ∈ nbrIn G part v istar := mem_nbrIn_iff.2 ⟨husN, rfl⟩
  have habs : ∀ u, G.Adj v u → 0 < z u → z us ≤ z u := by
    intro u hu hzu
    have := hmin u hu hzu.ne'
    rwa [abs_of_pos hpos, abs_of_pos hzu] at this
  have habs' : ∀ u, G.Adj v u → z u < 0 → z u ≤ -z us := by
    intro u hu hzu
    have := hmin u hu hzu.ne
    rw [abs_of_pos hpos, abs_of_neg hzu] at this
    linarith
  by_cases hopp : ∃ u', u' ∈ nbrIn G part v istar ∧ z u' < 0
  · -- a transfer `us → u'`
    obtain ⟨u', hu'mem, hu'neg⟩ := hopp
    have hu'adj := (mem_nbrIn_iff.1 hu'mem).1
    have hne : us ≠ u' := fun h => by rw [h] at hpos; linarith
    set b := z us with hb
    refine ⟨fun u => z u - b * ((if u = us then 1 else 0) - (if u = u' then 1 else 0)), s, [],
      [(us, u', b)], ⟨by simp, ?_⟩, ⟨by simp, ?_⟩, fun u => ?_, ?_, fun i hi => ?_,
      fun u => ?_⟩
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨istar, histar_ne, hus_mem, hu'mem⟩
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨hpos, hpos, hu'neg⟩
    · by_cases h1 : u = us
      · left
        subst h1
        simp [hne, hb]
      · by_cases h2 : u = u'
        · subst h2
          simp only [h1, ite_false, ite_true]
          have := habs' u hu'adj hu'neg
          rcases (show z u + b ≤ 0 by linarith).lt_or_eq with h3 | h3
          · right
            nlinarith
          · left
            linarith
        · simp only [h1, h2, ite_false, sub_zero, mul_zero, sub_zero]
          rcases eq_or_ne (z u) 0 with h0 | h0
          · exact Or.inl h0
          · exact Or.inr (mul_self_pos.2 h0)
    · simp [hne, hb]
    · have hsum := hs i hi
      simp only [sum_sub_distrib, ← mul_sum, sum_ite_eq', hsum]
      have e : (us ∈ nbrIn G part v i) ↔ (u' ∈ nbrIn G part v i) := by
        rw [mem_nbrIn_iff, mem_nbrIn_iff]
        have := (mem_nbrIn_iff.1 hu'mem).2
        constructor
        · rintro ⟨_, h⟩
          exact ⟨hu'adj, by rw [this, ← h]⟩
        · rintro ⟨_, h⟩
          exact ⟨husN, by rw [← h, this]⟩
      by_cases h : us ∈ nbrIn G part v i
      · simp [h, e.1 h]
      · simp [h, mt e.2 h]
    · simp only [splitValue, termA, termB, List.map_nil, List.sum_nil, List.map_cons,
        List.sum_cons, add_zero, zero_add]
      ring
  · -- a transversal through vertices with positive corrections
    push Not at hopp
    have hs_pos : 0 < s := by
      rw [← hs istar histar_ne]
      exact lt_of_lt_of_le hpos (single_le_sum (fun u hu => hopp u hu) hus_mem)
    have hex : ∀ l : Fin r, ∃ u : V, l ≠ j → u ∈ nbrIn G part v l ∧ 0 < z u := by
      intro l
      by_cases hl : l = j
      · exact ⟨v, fun h => absurd hl h⟩
      · by_contra hc
        push Not at hc
        have : ∑ u ∈ nbrIn G part v l, z u ≤ 0 :=
          sum_nonpos fun u hu => (hc u).2 hu
        rw [hs l hl] at this
        linarith
    choose w₀ hw₀ using hex
    let w : Fin r → V := fun l => if l = istar then us else w₀ l
    have hw : ∀ l, l ≠ j → w l ∈ nbrIn G part v l ∧ 0 < z (w l) := by
      intro l hl
      by_cases h : l = istar
      · simp only [w, h, ite_true]
        exact ⟨hus_mem, hpos⟩
      · simp only [w, h, ite_false]
        exact hw₀ l hl
    have hwus : InTransversal j w us := ⟨istar, histar_ne, by simp [w]⟩
    set a := z us with ha
    refine ⟨fun u => z u - a * (if InTransversal j w u then 1 else 0), s - a, [(w, a)], [],
      ⟨?_, by simp⟩, ⟨?_, by simp⟩, fun u => ?_, ?_, fun i hi => ?_, fun u => ?_⟩
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact fun i hi => (hw i hi).1
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact fun i hi => mul_pos hpos (hw i hi).2
    · by_cases hT : InTransversal j w u
      · obtain ⟨l, hl, rfl⟩ := hT
        have h1 := hw l hl
        have h2 := habs (w l) (mem_nbrIn_iff.1 h1.1).1 h1.2
        simp only [show InTransversal j w (w l) from ⟨l, hl, rfl⟩, ite_true, mul_one]
        rcases (show 0 ≤ z (w l) - a by linarith).lt_or_eq with h3 | h3
        · right
          exact mul_pos h3 h1.2
        · left
          linarith
      · simp only [hT, ite_false, mul_zero, sub_zero]
        rcases eq_or_ne (z u) 0 with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (mul_self_pos.2 h0)
    · simp [hwus, ha]
    · have hsum := hs i hi
      have hone : ({u ∈ nbrIn G part v i | InTransversal j w u} : Finset V) = {w i} := by
        ext u
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hu, l, hl, rfl⟩
          have h1 := (mem_nbrIn_iff.1 (hw l hl).1).2
          have h2 := (mem_nbrIn_iff.1 hu).2
          rw [show l = i from h1.symm.trans h2]
        · rintro rfl
          exact ⟨(hw i hi).1, i, hi, rfl⟩
      rw [sum_sub_distrib, hsum, ← mul_sum, sum_boole, hone, card_singleton]
      push_cast
      ring
    · simp only [splitValue, termA, termB, List.map_nil, List.sum_nil, List.map_cons,
        List.sum_cons, add_zero]
      split_ifs <;> ring
end Montgomery
