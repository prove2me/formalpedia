-- Prove2me | solution 1 for RoundRobinEq.CancelableBluff.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:12:02.917754+00:00
-- url     : https://prove2.me/submissions/fc1b00fe-77c0-42ed-9439-66fc3b1f033b

import Mathlib
import Definitions.hex_b3.hex_ad.Def_RoundRobinEq_CancelableBluff_Setting

open RoundRobinEq.CancelableBluff

namespace A_RR

variable {M : Type*} [DecidableEq M]

lemma add_common (v : Finset M → ℝ) (hc : IsCancelable v) (S T : Finset M) (g : M)
    (hg : g ∉ S ∪ T) (h : v S ≤ v T) : v (insert g S) ≤ v (insert g T) := by
  by_contra h'
  rw [not_le] at h'
  exact absurd (hc S T g hg h') (not_lt.2 h)

lemma swap1 (v : Finset M → ℝ) (hc : IsCancelable v) (a b : M) (hab : v {b} ≤ v {a})
    (R : Finset M) (ha : a ∉ R) (hb : b ∉ R) : v (insert b R) ≤ v (insert a R) := by
  induction R using Finset.induction_on with
  | empty => simpa using hab
  | insert g R hgR ih =>
    rw [Finset.mem_insert, not_or] at ha hb
    rw [Finset.insert_comm b g, Finset.insert_comm a g]
    apply add_common v hc _ _ g
    · simp only [Finset.mem_union, Finset.mem_insert, not_or]
      exact ⟨⟨Ne.symm hb.1, hgR⟩, Ne.symm ha.1, hgR⟩
    · exact ih ha.2 hb.2

lemma img_succ {k : ℕ} (z : Fin (k + 1) → M) :
    Finset.univ.image z = insert (z (Fin.last k)) (Finset.univ.image (z ∘ Fin.castSucc)) := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Function.comp_apply]
  rw [Fin.exists_fin_succ']
  constructor
  · rintro (⟨i, hi⟩ | h)
    · exact Or.inr ⟨i, hi⟩
    · exact Or.inl h.symm
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inr h.symm
    · exact Or.inl ⟨i, hi⟩

lemma not_mem_rest {k : ℕ} (z : Fin (k + 1) → M) (hz : Function.Injective z) :
    z (Fin.last k) ∉ Finset.univ.image (z ∘ Fin.castSucc) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, not_exists]
  intro i h
  exact Fin.castSucc_ne_last i (hz h)

theorem main (v : Finset M → ℝ) (hc : IsCancelable v) :
    ∀ (k : ℕ) (x y : Fin k → M), Function.Injective x → Function.Injective y →
      (∀ j, v {y j} ≤ v {x j}) → v (Finset.univ.image y) ≤ v (Finset.univ.image x) := by
  intro k
  induction k with
  | zero => intro x y _ _ _; simp
  | succ k ih =>
    intro x y hx hy hxy
    set L := Fin.last k
    have stepA : ∀ y : Fin (k + 1) → M, Function.Injective y → (∀ j, v {y j} ≤ v {x j}) →
        y L = x L → v (Finset.univ.image y) ≤ v (Finset.univ.image x) := by
      intro y hy hxy hL
      rw [img_succ y, img_succ x, hL]
      apply add_common v hc
      · rw [Finset.mem_union, not_or]
        exact ⟨hL ▸ not_mem_rest y hy, not_mem_rest x hx⟩
      · exact ih _ _ (hx.comp (Fin.castSucc_injective k)) (hy.comp (Fin.castSucc_injective k))
          (fun j => hxy _)
    by_cases hL : y L = x L
    · exact stepA y hy hxy hL
    by_cases hmem : x L ∈ Finset.univ.image y
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
      have hiL : i ≠ L := fun h => hL (h ▸ hi)
      set y' := y ∘ Equiv.swap i L with hy'
      have himg : Finset.univ.image y' = Finset.univ.image y := by
        rw [hy', ← Finset.image_image, Finset.image_univ_equiv]
      rw [← himg]
      refine stepA y' (hy.comp (Equiv.injective _)) (fun j => ?_) ?_
      · simp only [hy', Function.comp_apply]
        by_cases hj : j = i
        · subst hj
          rw [Equiv.swap_apply_left]
          calc v {y L} ≤ v {x L} := hxy L
            _ = v {y j} := by rw [hi]
            _ ≤ v {x j} := hxy j
        · by_cases hj' : j = L
          · subst hj'; rw [Equiv.swap_apply_right, hi]
          · rw [Equiv.swap_apply_of_ne_of_ne hj hj']; exact hxy j
      · simp [hy', hi]
    · set y' := Function.update y L (x L) with hy'
      have hinj : Function.Injective y' := by
        intro a b hab
        simp only [hy', Function.update_apply] at hab
        split_ifs at hab with ha hb hb
        · rw [ha, hb]
        · exact absurd (Finset.mem_image.2 ⟨b, Finset.mem_univ _, hab.symm⟩) hmem
        · exact absurd (Finset.mem_image.2 ⟨a, Finset.mem_univ _, hab⟩) hmem
        · exact hy hab
      have hrest : y' ∘ Fin.castSucc = y ∘ Fin.castSucc := by
        funext j; simp only [Function.comp_apply, hy']; exact Function.update_of_ne (Fin.castSucc_ne_last j) _ _
      have hle : v (Finset.univ.image y) ≤ v (Finset.univ.image y') := by
        have e : y' (Fin.last k) = x L := Function.update_self _ _ _
        rw [img_succ y, img_succ y', hrest, e]
        apply swap1 v hc _ _ (hxy L)
        · intro h; apply hmem
          rw [img_succ y]; exact Finset.mem_insert_of_mem h
        · exact not_mem_rest y hy
      refine hle.trans (stepA y' hinj (fun j => ?_) (by simp [hy']))
      by_cases hj : j = L
      · subst hj; simp [hy']
      · simp only [hy', Function.update_of_ne hj]; exact hxy j

end A_RR

theorem solution {M : Type*} [DecidableEq M] (v : Finset M → ℝ) (hv : IsValuation v)
    (hc : IsCancelable v) {k : ℕ} (x y : Fin k → M) (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ j : Fin k, v {y j} ≤ v {x j}) :
    v (Finset.univ.image y) ≤ v (Finset.univ.image x) :=
  A_RR.main v hc k x y hx hy hxy
