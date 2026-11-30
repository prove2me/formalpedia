-- Prove2me | solution 1 for FoundationsML.MultiClass.ovo_error_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:15.193214+00:00
-- url     : https://prove2.me/submissions/6fe4e275-1e8d-43b3-a6eb-3718056e3f79

import Mathlib

open MeasureTheory

theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (k : ℕ) (f : X → Fin k) (hf : Measurable f) (c : Fin k → Fin k → X → Bool)
    (hcm : ∀ l l', Measurable (c l l'))
    (hanti : ∀ l l', l ≠ l' → ∀ x, c l' l x = !c l l' x) (r : ℝ)
    (herr : ∀ l l', l ≠ l' →
      (D {x | (f x = l ∨ f x = l') ∧ (c l l' x = true ↔ f x = l)}).toReal ≤
        r * (D {x | f x = l ∨ f x = l'}).toReal)
    (h : X → Fin k)
    (hvote : ∀ x l', (Finset.univ.filter fun l => l ≠ l' ∧ c l l' x = true).card ≤
      (Finset.univ.filter fun l => l ≠ h x ∧ c l (h x) x = true).card) :
    (D {x | h x ≠ f x}).toReal ≤ ((k : ℝ) - 1) * r := by
  classical
  simp only [← measureReal_def] at herr ⊢
  set A : Fin k → Fin k → Set X := fun l l' => {x | f x = l' ∧ c l l' x = false} with hAdef
  set a : Fin k → Fin k → ℝ := fun l l' => D.real (A l l') with hadef
  set p : Fin k → ℝ := fun y => D.real {x | f x = y} with hpdef
  have hmf : ∀ y, MeasurableSet {x | f x = y} := fun y => hf (measurableSet_singleton y)
  have hmA : ∀ l l', MeasurableSet (A l l') := fun l l' =>
    (hmf l').inter (hcm l l' (measurableSet_singleton false))
  -- Step 1: union bound
  have hsub : {x | h x ≠ f x} ⊆ ⋃ l' : Fin k, ⋃ l ∈ Finset.univ.erase l', A l l' := by
    intro x hx
    have hx' : h x ≠ f x := hx
    by_contra hcon
    have hall : ∀ l, l ≠ f x → c l (f x) x = true := by
      intro l hl
      by_contra hc
      apply hcon
      simp only [Set.mem_iUnion]
      exact ⟨f x, l, Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩, rfl, by simpa using hc⟩
    have hw1 : (Finset.univ.filter fun l => l ≠ f x ∧ c l (f x) x = true) =
        Finset.univ.erase (f x) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h => h.1, fun hl => ⟨hl, hall l hl⟩⟩
    have hw2 : (Finset.univ.filter fun l => l ≠ h x ∧ c l (h x) x = true) ⊆
        (Finset.univ.erase (h x)).erase (f x) := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨?_, hl.1⟩
      intro hlf
      subst hlf
      have h1 := hanti (h x) (f x) hx' x
      rw [hall (h x) hx'] at h1
      rw [h1] at hl
      simp at hl
    have hv := hvote x (f x)
    rw [hw1] at hv
    have hv2 := hv.trans (Finset.card_le_card hw2)
    have hfx : f x ∈ Finset.univ.erase (h x) := Finset.mem_erase.2 ⟨hx'.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hfx, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hv2
    have hk2 : 2 ≤ k := by
      have : 1 ≤ (Finset.univ.erase (h x)).card := Finset.card_pos.2 ⟨f x, hfx⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
      omega
    omega
  have h1 : D.real {x | h x ≠ f x} ≤ ∑ l', ∑ l ∈ Finset.univ.erase l', a l l' := by
    refine (measureReal_mono hsub).trans ?_
    refine (measureReal_iUnion_fintype_le _).trans ?_
    exact Finset.sum_le_sum fun l' _ => measureReal_biUnion_finset_le _ _
  -- Step 2: pairing
  have hpair : ∀ l l', l ≠ l' → a l l' + a l' l ≤ r * (p l + p l') := by
    intro l l' hll
    have hU : A l l' ∪ A l' l = {x | (f x = l ∨ f x = l') ∧ (c l l' x = true ↔ f x = l)} := by
      ext x
      simp only [hAdef, Set.mem_union, Set.mem_setOf_eq]
      have ha := hanti l l' hll x
      constructor
      · rintro (⟨hf1, hc⟩ | ⟨hf1, hc⟩)
        · refine ⟨Or.inr hf1, ?_⟩
          rw [hc, hf1]; simp [Ne.symm hll]
        · refine ⟨Or.inl hf1, ?_⟩
          rw [ha] at hc
          simp only [Bool.not_eq_false'] at hc
          simp [hc, hf1]
      · rintro ⟨hf1 | hf1, hc⟩
        · right; refine ⟨hf1, ?_⟩
          rw [ha]; have := hc.2 hf1; simp [this]
        · left; refine ⟨hf1, ?_⟩
          by_contra hct
          simp only [Bool.not_eq_false] at hct
          have := hc.1 hct
          exact hll (this.symm.trans hf1)
    have hdisj : Disjoint (A l l') (A l' l) := by
      rw [Set.disjoint_left]
      rintro x ⟨hx1, -⟩ ⟨hx2, -⟩
      exact hll (hx2.symm.trans hx1)
    have hP : {x | f x = l ∨ f x = l'} = {x | f x = l} ∪ {x | f x = l'} := rfl
    have hdisj2 : Disjoint {x | f x = l} {x | f x = l'} := by
      rw [Set.disjoint_left]; rintro x hx1 hx2; exact hll ((hx1 : f x = l).symm.trans hx2)
    have e1 : a l l' + a l' l = D.real {x | (f x = l ∨ f x = l') ∧ (c l l' x = true ↔ f x = l)} := by
      rw [← hU, measureReal_union hdisj (hmA l' l)]
    have e2 : D.real {x | f x = l ∨ f x = l'} = p l + p l' := by
      rw [hP, measureReal_union hdisj2 (hmf l')]
    rw [e1, ← e2]
    exact herr l l' hll
  have hpsum : ∑ y, p y = 1 := by
    have := sum_measureReal_preimage_singleton (μ := D) Finset.univ (f := f)
      (fun y _ => hf (measurableSet_singleton y))
    simp only [Finset.coe_univ, Set.preimage_univ] at this
    rw [measureReal_def, measure_univ, ENNReal.toReal_one] at this
    exact this
  -- Step 3: double counting
  set T := ∑ l', ∑ l ∈ Finset.univ.erase l', a l l' with hT
  have hswap : T = ∑ l', ∑ l ∈ Finset.univ.erase l', a l' l := by
    simp only [hT, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
  have h2T : 2 * T ≤ r * (2 * ((k : ℝ) - 1)) := by
    have : 2 * T = ∑ l', ∑ l ∈ Finset.univ.erase l', (a l l' + a l' l) := by
      rw [two_mul]; nth_rewrite 2 [hswap]
      rw [← Finset.sum_add_distrib]; simp only [Finset.sum_add_distrib]
    rw [this]
    calc ∑ l', ∑ l ∈ Finset.univ.erase l', (a l l' + a l' l)
        ≤ ∑ l', ∑ l ∈ Finset.univ.erase l', r * (p l + p l') :=
          Finset.sum_le_sum fun l' _ => Finset.sum_le_sum fun l hl =>
            hpair l l' (Finset.ne_of_mem_erase hl)
      _ = r * (2 * ((k : ℝ) - 1)) := by
          have hk : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with hk | hk
            · subst hk; simp at hpsum
            · exact hk
          have e1 : ∀ l', ∑ l ∈ Finset.univ.erase l', p l = 1 - p l' := fun l' => by
            rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), hpsum]
          have e2 : ∀ l', ∑ _l ∈ Finset.univ.erase l', p l' = ((k : ℝ) - 1) * p l' := fun l' => by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk]
            push_cast; ring
          have e3 : ∀ l', ∑ l ∈ Finset.univ.erase l', r * (p l + p l') =
              r * ((1 - p l') + ((k : ℝ) - 1) * p l') := fun l' => by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, e1, e2]
          simp only [e3]
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            hpsum]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  linarith
