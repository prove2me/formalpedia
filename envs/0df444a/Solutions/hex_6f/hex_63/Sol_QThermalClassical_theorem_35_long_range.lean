-- Prove2me | solution 1 for QThermalClassical.theorem_35_long_range
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:51:13.91333+00:00
-- url     : https://prove2.me/submissions/f79daec5-4613-4eb2-ab93-ffa57a286691

import Mathlib
import Definitions.hex_bd.hex_a6.Def_QThermalClassical_IsLongRangePauli
import Definitions.hex_2d.hex_18.Def_QThermalClassical_ent35Coeff

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open QThermalClassical

namespace QTC35LR

variable {D L m : ℕ}

/-- Membership in the support of `Q_{x,i}`. -/
lemma mem_supp_Q (x : Fin D → Fin L) (i : Fin m) (q : Ent35Qubit D L m) :
    q ∈ pauliSupport (ent35WordQ x i) ↔
      ∃ x' p l, q = Sum.inl (x', p, l) ∧ x' = x ∧ (p.1.2 = i ∨ p.1.1 = i) := by
  simp only [pauliSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases q with ⟨x', p, l⟩ | ⟨y, j⟩
  · simp only [ent35WordQ]
    constructor
    · intro h
      refine ⟨x', p, l, rfl, ?_⟩
      by_cases h1 : x' = x ∧ p.1.2 = i
      · exact ⟨h1.1, Or.inl h1.2⟩
      · by_cases h2 : x' = x ∧ p.1.1 = i
        · exact ⟨h2.1, Or.inr h2.2⟩
        · simp [h1, h2] at h
    · rintro ⟨x'', p', l', heq, hx, hp⟩
      simp only [Sum.inl.injEq, Prod.mk.injEq] at heq
      obtain ⟨h1, h2, h3⟩ := heq
      subst h1 h2 h3
      rcases hp with hp | hp
      · rw [if_pos ⟨hx, hp⟩]; decide
      · by_cases h1 : x' = x ∧ p.1.2 = i
        · rw [if_pos h1]; decide
        · rw [if_neg h1, if_pos ⟨hx, hp⟩]; decide
  · simp only [ent35WordQ]
    constructor
    · intro h; exact absurd rfl h
    · rintro ⟨x'', p', l', heq, _⟩
      exact absurd heq (by simp)

lemma card_supp_Q (x : Fin D → Fin L) (i : Fin m) :
    (pauliSupport (ent35WordQ x i)).card ≤ (m - 1) * 2 := by
  let f : Ent35Qubit D L m → Fin m × Fin 2 := fun q => match q with
    | Sum.inl (_, p, l) => (if p.1.2 = i then p.1.1 else p.1.2, l)
    | Sum.inr _ => (i, 0)
  have hmaps : ∀ q ∈ pauliSupport (ent35WordQ x i), f q ∈ (Finset.univ.erase i) ×ˢ Finset.univ := by
    intro q hq
    rw [mem_supp_Q] at hq
    obtain ⟨x', p, l, rfl, _, hp⟩ := hq
    simp only [f, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hb : p.1.2 = i
    · rw [if_pos hb]
      intro h; have := p.2; rw [h, hb] at this; exact lt_irrefl _ this
    · rw [if_neg hb]
      intro h
      rcases hp with hp | hp
      · exact hb hp
      · have := p.2; rw [hp, h] at this; exact lt_irrefl _ this
  have hinj : Set.InjOn f (pauliSupport (ent35WordQ x i) : Set (Ent35Qubit D L m)) := by
    intro q hq q' hq' hff
    rw [Finset.mem_coe, mem_supp_Q] at hq hq'
    obtain ⟨x1, p1, l1, rfl, hx1, hp1⟩ := hq
    obtain ⟨x2, p2, l2, rfl, hx2, hp2⟩ := hq'
    simp only [f, Prod.mk.injEq] at hff
    obtain ⟨hother, hl⟩ := hff
    have hpp : p1 = p2 := by
      have h1 := p1.2
      have h2 := p2.2
      apply Subtype.ext
      by_cases hb1 : p1.1.2 = i <;> by_cases hb2 : p2.1.2 = i
      · rw [if_pos hb1, if_pos hb2] at hother
        exact Prod.ext hother (hb1.trans hb2.symm)
      · rw [if_pos hb1, if_neg hb2] at hother
        have ha2 : p2.1.1 = i := hp2.resolve_left hb2
        exfalso
        -- p1 = (p2.2, i) and p2 = (i, p2.2): contradiction with orders
        rw [hother, hb1] at h1
        rw [ha2] at h2
        exact lt_asymm h1 h2
      · rw [if_neg hb1, if_pos hb2] at hother
        have ha1 : p1.1.1 = i := hp1.resolve_left hb1
        exfalso
        rw [← hother, hb2] at h2
        rw [ha1] at h1
        exact lt_asymm h1 h2
      · rw [if_neg hb1, if_neg hb2] at hother
        have ha1 : p1.1.1 = i := hp1.resolve_left hb1
        have ha2 : p2.1.1 = i := hp2.resolve_left hb2
        exact Prod.ext (ha1.trans ha2.symm) hother
    rw [hx1, hx2, hpp, hl]
  calc (pauliSupport (ent35WordQ x i)).card
      ≤ ((Finset.univ.erase i) ×ˢ (Finset.univ : Finset (Fin 2))).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = (m - 1) * 2 := by
        rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

end QTC35LR

open QTC35LR in
/-- **Theorem 35, long-range bullet, first sentence.** -/
theorem solution (D L : ℕ) (k : ℕ) (hk : 2 ≤ k) (s : ℝ) (hs : 0 < s) :
    IsLongRangePauli s (k : ℝ) (ent35Coeff D L (k / 2 + 1) (s / 2) (fun _ _ => 0)) := by
  set m := k / 2 + 1 with hm
  have hm2 : 2 ≤ m := by omega
  have hc : ∀ P, ent35Coeff D L m (s / 2) (fun _ _ => 0) P =
      ∑ x, ∑ i : Fin m, if P = ent35WordQ x i then -(s / 2) else 0 := by
    intro P; unfold ent35Coeff; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]
    apply Finset.sum_eq_zero; intro x _
    apply Finset.sum_eq_zero; intro i _
    rw [if_neg]
    intro h
    obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ i := by
      by_cases hi : i.val = 0
      · refine ⟨⟨1, by omega⟩, ?_⟩
        intro h'; rw [← h'] at hi; simp at hi
      · refine ⟨⟨0, by omega⟩, ?_⟩
        intro h'; rw [← h'] at hi; simp at hi
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have h2 := congrFun h (Sum.inl (x, ⟨(j, i), hlt⟩, 0))
      simp [ent35WordQ] at h2
    · have h2 := congrFun h (Sum.inl (x, ⟨(i, j), hgt⟩, 0))
      simp [ent35WordQ, hj] at h2
  · intro P hP
    rw [hc] at hP
    obtain ⟨x, i, rfl⟩ : ∃ x i, P = ent35WordQ x i := by
      by_contra hne
      push_neg at hne
      apply hP
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro i _
      rw [if_neg (hne x i)]
    have h1 := card_supp_Q (D := D) (L := L) x i
    have h2 : (m - 1) * 2 ≤ k := by omega
    exact_mod_cast h1.trans h2
  · intro q
    letI instQ : DecidableEq (Ent35Qubit D L m) := inferInstance
    have hs2 : 0 ≤ s / 2 := by linarith
    -- triangle inequality
    have habs : ∀ P, |ent35Coeff D L m (s / 2) (fun _ _ => 0) P| ≤
        ∑ x, ∑ i : Fin m, if P = ent35WordQ x i then s / 2 else 0 := by
      intro P
      rw [hc]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      split_ifs <;> simp [abs_of_nonneg hs2]
    refine le_trans (Finset.sum_le_sum fun P _ => habs P) ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans_le ?_
    simp only [Finset.sum_ite_eq']
    rcases q with ⟨x', p, l⟩ | ⟨y, j⟩
    · calc _ ≤ ∑ x, ∑ i : Fin m, (if x' = x then
              ((if p.1.2 = i then s / 2 else 0) + (if p.1.1 = i then s / 2 else 0)) else 0) := by
            apply Finset.sum_le_sum; intro x _
            apply Finset.sum_le_sum; intro i _
            split_ifs with hmem <;>
            first
              | linarith
              | (exfalso
                 obtain ⟨x'', p', l', heq, hxx, hp⟩ :=
                   (mem_supp_Q x i _).mp (Finset.mem_filter.mp hmem).2
                 simp only [Sum.inl.injEq, Prod.mk.injEq] at heq
                 obtain ⟨h1, h2, h3⟩ := heq
                 subst h1 h2 h3
                 tauto)
        _ = s := by
            rw [Finset.sum_comm]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
            simp only [Finset.mem_univ, if_true]
            ring
    · calc _ = (0 : ℝ) := by
            apply Finset.sum_eq_zero; intro x _
            apply Finset.sum_eq_zero; intro i _
            split_ifs with hmem
            · exfalso
              obtain ⟨x'', p', l', heq, _⟩ := (mem_supp_Q x i _).mp (Finset.mem_filter.mp hmem).2
              exact absurd heq (by simp)
            · rfl
        _ ≤ s := by linarith
