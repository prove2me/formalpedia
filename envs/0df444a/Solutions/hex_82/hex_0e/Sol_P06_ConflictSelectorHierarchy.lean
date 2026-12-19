-- Prove2me | solution 1 for P06_ConflictSelectorHierarchy
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:56:31.340054+00:00
-- url     : https://prove2.me/submissions/dd81434a-ffa5-4a0b-835c-f61f3c4fab9d

import Definitions.hex_15.hex_1a.Def_P06_ConflictSelectorModel

namespace ConflictSelector
open MvPolynomial

variable {ι : Type} [DecidableEq ι]

lemma parity (S : Finset ι) : (∑ T ∈ S.powerset, bit T) = bit S := by
  by_cases h : S = ∅
  · simp [h, bit]
  have hp : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  have htwo : (2 : B) = 0 := by decide
  have hc : (∑ _T ∈ S.powerset, (1 : B)) = 0 := by
    simp [Finset.card_powerset, htwo, zero_pow hp.ne']
  have he : (∅ : Finset ι) ∈ S.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.add_sum_erase _ _ he] at hc ⊢
  have hone : (1 : B) + 1 = 0 := by decide
  rw [show bit (∅ : Finset ι) = 0 by simp [bit], zero_add, show bit S = 1 from if_neg h]
  apply add_left_cancel (a := (1 : B))
  rw [hone, ← hc]
  congr 1
  exact Finset.sum_congr rfl fun T hT => if_neg (Finset.mem_erase.mp hT).1

lemma expansion (p : Poly ι) (S : Finset ι) :
    eval (point S) p = ∑ T ∈ S.powerset, reduced p T := by
  unfold reduced
  rw [eval_eq, Finset.sum_comm (s := S.powerset)]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_powerset]
  by_cases h : m.support ⊆ S
  · rw [if_pos h, Finset.prod_eq_one, mul_one]
    intro i hi
    simp [point, h hi]
  · rw [if_neg h]
    obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
    rw [Finset.prod_eq_zero hi, mul_zero]
    simp [point, hn, zero_pow (Finsupp.mem_support_iff.mp hi)]

lemma unique (p : Poly ι) (U : Finset ι) (h : OnCube p U) :
    ∀ T ⊆ U, reduced p T = bit T := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hT
    have e := (expansion p T).symm.trans ((h T hT).trans (parity T).symm)
    have ht := Finset.mem_powerset.mpr (Finset.Subset.refl T)
    rw [← Finset.add_sum_erase _ _ ht, ← Finset.add_sum_erase _ bit ht] at e
    have eq : (∑ A ∈ T.powerset.erase T, reduced p A) = ∑ A ∈ T.powerset.erase T, bit A := by
      refine Finset.sum_congr rfl fun A hA => ?_
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hA
      have hs := Finset.mem_powerset.mp hm
      exact ih A (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hne⟩) (hs.trans hT)
    rw [eq] at e
    exact add_right_cancel e

lemma squareCoeff (p : Poly ι) (hp : Multilinear p) (T : Finset ι) :
    reduced p T = coeff (square T) p := by
  have hs : (square T).support = T := by
    ext i
    simp [square, Finsupp.mem_support_iff, Finsupp.indicator_apply]
  unfold reduced
  rw [Finset.sum_eq_single (square T), if_pos hs]
  · intro m hm hne
    apply if_neg
    intro e
    apply hne
    ext i
    rw [square, Finsupp.indicator_apply]
    by_cases hi : i ∈ T
    · rw [dif_pos hi]
      have hu := degreeOf_le_iff.mp (hp i) m hm
      have hl := Finsupp.mem_support_iff.mp (e.symm ▸ hi : i ∈ m.support)
      omega
    · rw [dif_neg hi]
      exact not_not.mp (mt Finsupp.mem_support_iff.mpr (by rwa [e]))
  · intro hn
    simp [notMem_support_iff.mp hn]

lemma degree (p : Poly ι) (U : Finset ι) (h : OnCube p U) : U.card ≤ p.totalDegree := by
  by_cases hu : U = ∅
  · simp [hu]
  have one := unique p U h U (Finset.Subset.refl U)
  rw [bit, if_neg hu] at one
  by_contra hn
  have hz : reduced p U = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    apply if_neg
    intro e
    apply hn
    rw [← e]
    refine le_trans ?_ (le_totalDegree hm)
    calc
      m.support.card = ∑ _i ∈ m.support, 1 := by simp
      _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  exact one_ne_zero (one.symm.trans hz)

variable [Fintype ι]

lemma atPoint (d : ℕ) (S : Finset ι) (hd : S.card ≤ d) :
    eval (point S) (selector ι d) = bit S := by
  rw [selector, map_sum, Finset.sum_filter, ← parity S]
  let f := fun T : Finset ι => if 1 ≤ T.card ∧ T.card ≤ d then
      eval (point S) (∏ i ∈ T, (X i : Poly ι)) else 0
  have sub : S.powerset ⊆ (Finset.univ : Finset ι).powerset :=
    fun _ h => Finset.mem_powerset.mpr (Finset.subset_univ _)
  rw [← Finset.sum_subset sub (f := f)]
  · refine Finset.sum_congr rfl fun T hT => ?_
    have hs := Finset.mem_powerset.mp hT
    by_cases he : T = ∅
    · simp [f, he, bit]
    have ht : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    simp only [f, if_pos (And.intro ht ((Finset.card_le_card hs).trans hd)), bit, if_neg he,
      map_prod, eval_X]
    exact Finset.prod_eq_one fun i hi => if_pos (hs hi)
  · intro T _ hT
    obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp (mt Finset.mem_powerset.mpr hT)
    have hz : eval (point S) (∏ j ∈ T, (X j : Poly ι)) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero hi (by simp [point, hn])
    simp only [f, hz, ite_self]

lemma atVector (d : ℕ) (c : ι → B) (hc : (active c).card ≤ d) :
    eval c (selector ι d) = bit (active c) := by
  have e : point (active c) = c := by
    funext i
    have hb : ∀ x : B, x = 0 ∨ x = 1 := by decide
    rcases hb (c i) with h | h <;> simp [point, active, h]
  have h := atPoint d (active c) hc
  rw [e] at h
  exact h

lemma bounds (d : ℕ) : Multilinear (selector ι d) ∧
    (selector ι d).totalDegree = min d (Fintype.card ι) ∧
    constantCoeff (selector ι d) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold selector
    refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun T _ => ?_)
    refine (degreeOf_prod_le i T _).trans ?_
    by_cases hi : i ∈ T <;> simp [degreeOf_X, hi]
  · apply le_antisymm
    · apply totalDegree_finsetSum_le
      intro T hT
      refine (totalDegree_finsetProd T _).trans ?_
      simpa [totalDegree_X] using le_min (Finset.mem_filter.mp hT).2.2 T.card_le_univ
    · obtain ⟨U, _, hu⟩ := Finset.exists_subset_card_eq
        (show min d (Fintype.card ι) ≤ (Finset.univ : Finset ι).card from min_le_right _ _)
      rw [← hu]
      apply degree
      intro S hs
      exact atPoint d S ((Finset.card_le_card hs).trans (hu.le.trans (min_le_left _ _)))
  · have hz := atPoint d (∅ : Finset ι) (by simp)
    have e : point (∅ : Finset ι) = fun _ => 0 := by funext i; simp [point]
    simpa [e, bit, eval_zero'] using hz

end ConflictSelector

open ConflictSelector

theorem solution : ConflictSelector.Statement := by
  intro ι _ _ d
  obtain ⟨hm, hd, hz⟩ := bounds (ι := ι) d
  refine ⟨⟨hm, hd, hz, atVector d⟩, expansion, ?_⟩
  intro p U h
  have lower := degree p U h
  refine ⟨unique p U h, ?_, lower, fun e => by omega⟩
  intro hp T ht
  exact (squareCoeff p hp T).symm.trans (unique p U h T ht)
