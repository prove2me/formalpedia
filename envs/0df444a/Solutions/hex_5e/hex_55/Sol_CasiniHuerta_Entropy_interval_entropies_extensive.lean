-- Prove2me | solution 1 for CasiniHuerta.Entropy.interval_entropies_extensive
-- status  : ACCEPTED   (prove)
-- author  : @naimengye
-- created : 2026-11-25T18:41:13.382746+00:00
-- url     : https://prove2.me/submissions/ca46e2ad-2eec-4457-9b30-87ffe26b8d4f

import Mathlib
import Definitions.hex_ab.hex_42.Def_CasiniHuerta_Entropy_IntervalFamily

open CasiniHuerta.Entropy

namespace CasiniHuertaSolAux

/-- Double sum over a finset. -/
noncomputable def Q (F : ℝ × ℝ → ℝ × ℝ → ℝ) (X : Finset (ℝ × ℝ)) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ X, F x y

/-- Cross sum. -/
noncomputable def K (F : ℝ × ℝ → ℝ × ℝ → ℝ) (X Y : Finset (ℝ × ℝ)) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ Y, F x y

lemma Q_union (F : ℝ × ℝ → ℝ × ℝ → ℝ) {X Y : Finset (ℝ × ℝ)} (h : Disjoint X Y) :
    Q F (X ∪ Y) = Q F X + Q F Y + K F X Y + K F Y X := by
  unfold Q K
  rw [Finset.sum_union h]
  simp_rw [Finset.sum_union h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

lemma K_union_right (F : ℝ × ℝ → ℝ × ℝ → ℝ) (X : Finset (ℝ × ℝ)) {Y Z : Finset (ℝ × ℝ)}
    (h : Disjoint Y Z) : K F X (Y ∪ Z) = K F X Y + K F X Z := by
  unfold K
  simp_rw [Finset.sum_union h]
  rw [Finset.sum_add_distrib]

lemma K_union_left (F : ℝ × ℝ → ℝ × ℝ → ℝ) (X : Finset (ℝ × ℝ)) {Y Z : Finset (ℝ × ℝ)}
    (h : Disjoint Y Z) : K F (Y ∪ Z) X = K F Y X + K F Z X := by
  unfold K
  rw [Finset.sum_union h]

/-- The key identity: for Q-type functionals, the MI is additive. -/
lemma Q_extensive (F : ℝ × ℝ → ℝ × ℝ → ℝ) {A B C : Finset (ℝ × ℝ)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    Q F A + Q F (B ∪ C) - Q F (A ∪ (B ∪ C)) =
      (Q F A + Q F B - Q F (A ∪ B)) + (Q F A + Q F C - Q F (A ∪ C)) := by
  have hABC : Disjoint A (B ∪ C) := Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩
  rw [Q_union F hABC, Q_union F hBC, Q_union F hAB, Q_union F hAC,
    K_union_right F A hBC, K_union_left F A hBC]
  ring

lemma disj {A B : Finset (ℝ × ℝ)} (hA : IsIntervalFamily A) (hAB : DisjointFamilies A B) :
    Disjoint A B := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  have h1 := hA.1 x hxA
  rcases hAB x hxA x hxB with h | h <;> linarith

lemma hr_eq (S₁ : ℝ → ℝ) (X : Finset (ℝ × ℝ)) :
    hrEntropy S₁ X = Q (fun x y => S₁ |x.1 - y.2| - (if x.1 < y.1 then S₁ |x.1 - y.1| else 0)
      - (if x.1 < y.1 then S₁ |x.2 - y.2| else 0)) X := by
  unfold hrEntropy Q
  simp only [Finset.sum_filter, Finset.sum_sub_distrib]

lemma dirac_eq (ε : ℝ) (X : Finset (ℝ × ℝ)) :
    diracEntropy ε X = (1 / 3) * (Q (fun x y => Real.log |x.1 - y.2|
      - (if x.1 < y.1 then Real.log |x.1 - y.1| else 0)
      - (if x.1 < y.1 then Real.log |x.2 - y.2| else 0)) X - (X.card : ℝ) * Real.log ε) := by
  unfold diracEntropy Q
  simp only [Finset.sum_filter, Finset.sum_sub_distrib]

end CasiniHuertaSolAux

open CasiniHuertaSolAux in
theorem solution :
    (∀ (S₁ : ℝ → ℝ) (A B C : Finset (ℝ × ℝ)),
      CasiniHuerta.Entropy.IsIntervalFamily A → CasiniHuerta.Entropy.IsIntervalFamily B →
      CasiniHuerta.Entropy.IsIntervalFamily C →
      CasiniHuerta.Entropy.DisjointFamilies A B → CasiniHuerta.Entropy.DisjointFamilies A C →
      CasiniHuerta.Entropy.DisjointFamilies B C →
      CasiniHuerta.Entropy.familyMI (CasiniHuerta.Entropy.hrEntropy S₁) A (B ∪ C) =
        CasiniHuerta.Entropy.familyMI (CasiniHuerta.Entropy.hrEntropy S₁) A B +
          CasiniHuerta.Entropy.familyMI (CasiniHuerta.Entropy.hrEntropy S₁) A C) ∧
    (∀ (ε : ℝ), 0 < ε → ∀ (A B C : Finset (ℝ × ℝ)),
      CasiniHuerta.Entropy.IsIntervalFamily A → CasiniHuerta.Entropy.IsIntervalFamily B →
      CasiniHuerta.Entropy.IsIntervalFamily C →
      CasiniHuerta.Entropy.DisjointFamilies A B → CasiniHuerta.Entropy.DisjointFamilies A C →
      CasiniHuerta.Entropy.DisjointFamilies B C →
      CasiniHuerta.Entropy.familyMI (CasiniHuerta.Entropy.diracEntropy ε) A (B ∪ C) =
        CasiniHuerta.Entropy.familyMI (CasiniHuerta.Entropy.diracEntropy ε) A B +
          CasiniHuerta.Entropy.familyMI (CasiniHuerta.Entropy.diracEntropy ε) A C) := by
  constructor
  · intro S₁ A B C hA hB _hC hAB hAC hBC
    have dAB := disj hA hAB
    have dAC := disj hA hAC
    have dBC := disj hB hBC
    unfold familyMI
    simp only [hr_eq]
    exact Q_extensive _ dAB dAC dBC
  · intro ε _ A B C hA hB _hC hAB hAC hBC
    have dAB := disj hA hAB
    have dAC := disj hA hAC
    have dBC := disj hB hBC
    have hABC : Disjoint A (B ∪ C) := Finset.disjoint_union_right.mpr ⟨dAB, dAC⟩
    have key := Q_extensive (fun x y => Real.log |x.1 - y.2|
      - (if x.1 < y.1 then Real.log |x.1 - y.1| else 0)
      - (if x.1 < y.1 then Real.log |x.2 - y.2| else 0)) dAB dAC dBC
    unfold familyMI
    simp only [dirac_eq]
    rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint dBC,
      Finset.card_union_of_disjoint dAB, Finset.card_union_of_disjoint dAC]
    push_cast
    linear_combination (1 / 3 : ℝ) * key
