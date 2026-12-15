-- Prove2me | solution 1 for LosslessQLTC.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:46:08.326239+00:00
-- url     : https://prove2.me/submissions/f29d8f11-06e4-4154-9319-6db619d624cf

import Mathlib
import Definitions.hex_ca.hex_22.Def_LosslessQLTC_Greedy

open LosslessQLTC

namespace L54

variable {k : ℕ}

/-- Integer-valued rescaled norm. -/
def N (X : SquareComplex k) {s : ℕ} (f : Level X s → ZMod 2) : ℕ :=
  ∑ v : Level X s, if f v ≠ 0 then prodD X.D (Finset.univ \ X.type v.1) else 0

lemma prodD_pos (X : SquareComplex k) (I : Finset (Fin k)) : 0 < prodD X.D I :=
  Finset.prod_pos fun i _ => X.D_pos i

lemma N_eq (X : SquareComplex k) {s : ℕ} (f : Level X s → ZMod 2) :
    (N X f : ℝ) = (prodD X.D Finset.univ : ℝ) * normC X f := by
  unfold N normC
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with h
  · unfold weight
    have h1 : prodD X.D Finset.univ
        = prodD X.D (Finset.univ \ X.type v.1) * prodD X.D (X.type v.1) := by
      unfold prodD
      rw [Finset.prod_sdiff (Finset.subset_univ _)]
    have h2 : (0 : ℝ) < (prodD X.D (X.type v.1) : ℝ) := by exact_mod_cast prodD_pos X _
    rw [h1]; push_cast; field_simp
  · simp

lemma step_lt (X : SquareComplex k) (q : ℕ) {f g : Level X (q + 1) → ZMod 2}
    (h : GreedyStep X q f g) : N X g < N X f := by
  obtain ⟨v, h', _, _, hlt⟩ := h
  have hP : (0 : ℝ) < (prodD X.D Finset.univ : ℝ) := by exact_mod_cast prodD_pos X _
  have : (N X g : ℝ) < N X f := by
    rw [N_eq, N_eq]; exact mul_lt_mul_of_pos_left hlt hP
  exact_mod_cast this

lemma run_le (X : SquareComplex k) (q : ℕ) {n : ℕ} {f g : Level X (q + 1) → ZMod 2}
    (h : GreedyRun X q n f g) : N X g + n ≤ N X f := by
  induction h with
  | refl f => simp
  | step _ hs ih => have := step_lt X q hs; omega

lemma exists_stop (X : SquareComplex k) (q : ℕ) (f : Level X (q + 1) → ZMod 2) :
    ∀ m : ℕ, ∀ (g0 : Level X (q + 1) → ZMod 2) (n0 : ℕ), N X g0 ≤ m → GreedyRun X q n0 f g0 →
      ∃ (n : ℕ) (g : Level X (q + 1) → ZMod 2), GreedyRun X q n f g ∧
        ∀ g', ¬ GreedyStep X q g g' := by
  intro m
  induction m with
  | zero =>
    intro g0 n0 hm hr
    refine ⟨n0, g0, hr, fun g' hs => ?_⟩
    have := step_lt X q hs; omega
  | succ m ih =>
    intro g0 n0 hm hr
    by_cases hstop : ∀ g', ¬ GreedyStep X q g0 g'
    · exact ⟨n0, g0, hr, hstop⟩
    · push_neg at hstop
      obtain ⟨g', hs⟩ := hstop
      have := step_lt X q hs
      exact ih g' (n0 + 1) (by omega) (GreedyRun.step hr hs)

lemma exists_bottom (X : SquareComplex k) :
    ∀ n : ℕ, ∀ v : X.Vtx, (X.type v).card = n →
      ∃ v0, X.type v0 = ∅ ∧ Relation.ReflTransGen X.up v0 v := by
  intro n
  induction n with
  | zero =>
    intro v hv
    exact ⟨v, Finset.card_eq_zero.mp hv, Relation.ReflTransGen.refl⟩
  | succ n ih =>
    intro v hv
    have hne : (X.type v).Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨i, hi⟩ := hne
    have hd := X.deg_down v i hi
    have hpos : 0 < (Finset.univ.filter fun x => X.up x v ∧ X.type x = (X.type v).erase i).card := by
      rw [hd]; exact X.D'_pos i
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hc : (X.type x).card = n := by
      rw [hx.2, Finset.card_erase_of_mem hi, hv]; rfl
    obtain ⟨v0, h0, hr⟩ := ih x hc
    exact ⟨v0, h0, hr.tail hx.1⟩

end L54

open L54 in
theorem solution {k : ℕ} (X : SquareComplex k) (q : ℕ) (hq : q + 1 ≤ k)
    (f : Level X (q + 1) → ZMod 2) :
    (∀ (n : ℕ) (g : Level X (q + 1) → ZMod 2), GreedyRun X q n f g →
      (n : ℝ) ≤ (prodD X.D Finset.univ : ℝ) * normC X f) ∧
    (∃ (n : ℕ) (g : Level X (q + 1) → ZMod 2), GreedyRun X q n f g ∧
      ∀ g', ¬ GreedyStep X q g g') ∧
    (∀ g : Level X (q + 1) → ZMod 2, (∀ g', ¬ GreedyStep X q g g') →
      IsLocallyMinimal X (q + 1) g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n g hr
    rw [← N_eq]
    have := run_le X q hr
    exact_mod_cast (by omega : n ≤ N X f)
  · exact exists_stop X q f (N X f) f 0 le_rfl (GreedyRun.refl f)
  · intro g hstop v j hj h
    by_contra hlt
    push_neg at hlt
    obtain ⟨v0, h0, hreach⟩ := exists_bottom X _ v rfl
    classical
    let h' : LinkCochain X v0 q := fun w =>
      if hw : w.1 ∈ LkLevel X v j then h ⟨w.1, hw⟩ else 0
    have heq : iota X v0 h' q = iota X v h q := by
      funext w
      unfold iota
      by_cases hw : w.1 ∈ LkLevel X v j
      · have hw0 : w.1 ∈ LkLevel X v0 q := by
          unfold LkLevel at hw ⊢
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          refine ⟨hreach.trans hw.1, ?_⟩
          rw [h0]; simpa using w.2
        rw [dif_pos hw0, dif_pos hw]
        simp only [h']
        rw [dif_pos hw]
      · rw [dif_neg hw]
        by_cases hw0 : w.1 ∈ LkLevel X v0 q
        · rw [dif_pos hw0]; simp only [h']; rw [dif_neg hw]
        · rw [dif_neg hw0]
    exact hstop _ ⟨v0, h', h0, by rw [heq], hlt⟩
