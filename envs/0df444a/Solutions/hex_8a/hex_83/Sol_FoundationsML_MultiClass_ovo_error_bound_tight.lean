-- Prove2me | solution 1 for FoundationsML.MultiClass.ovo_error_bound_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:54:03.625042+00:00
-- url     : https://prove2.me/submissions/1e7949e2-779d-41cb-84a9-5968feb8371f

import Mathlib

open MeasureTheory

namespace OVOT

lemma real_apply_fin {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (t : Finset X) :
    ((∑ x, ENNReal.ofReal (w x) • Measure.dirac x) (↑t : Set X)).toReal = ∑ x ∈ t, w x := by
  classical
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _))]
  rw [← Finset.sum_subset (Finset.subset_univ t) (fun x _ hx => by
    rw [Measure.dirac_apply' _ ((t : Set X).toFinite.measurableSet)]
    simp [hx])]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Measure.dirac_apply' _ ((t : Set X).toFinite.measurableSet)]
  simp [Finset.mem_coe.2 hx, ENNReal.toReal_ofReal (hw x)]

/-- tournament score at point `(y, j)`: `j` first, then `y`, then the others by index -/
def sc {k : ℕ} (x : Fin k × Fin k) (z : Fin k) : ℕ :=
  if z = x.2 then k + 1 else if z = x.1 then k else z.val

lemma sc_top' {k : ℕ} (x : Fin k × Fin k) (z : Fin k) (h : z = x.2) : sc x z = k + 1 := by
  unfold sc; rw [if_pos h]

lemma sc_snd {k : ℕ} (x : Fin k × Fin k) (z : Fin k) (h1 : z ≠ x.2) (h2 : z = x.1) : sc x z = k := by
  unfold sc; rw [if_neg h1, if_pos h2]

lemma sc_val {k : ℕ} (x : Fin k × Fin k) (z : Fin k) (h1 : z ≠ x.2) (h2 : z ≠ x.1) :
    sc x z = z.val := by
  unfold sc; rw [if_neg h1, if_neg h2]

lemma sc_inj {k : ℕ} (x : Fin k × Fin k) (a b : Fin k) (hab : a ≠ b) : sc x a ≠ sc x b := by
  have ha := a.isLt; have hb := b.isLt
  have hv : a.val ≠ b.val := fun e => hab (Fin.ext e)
  by_cases h1 : a = x.2
  · have hb2 : b ≠ x.2 := fun e => hab (h1.trans e.symm)
    rw [sc_top' x a h1]
    by_cases h3 : b = x.1
    · rw [sc_snd x b hb2 h3]; omega
    · rw [sc_val x b hb2 h3]; omega
  · by_cases h2 : a = x.1
    · rw [sc_snd x a h1 h2]
      by_cases h3 : b = x.2
      · rw [sc_top' x b h3]; omega
      · have hb1 : b ≠ x.1 := fun e => hab (h2.trans e.symm)
        rw [sc_val x b h3 hb1]; omega
    · rw [sc_val x a h1 h2]
      by_cases h3 : b = x.2
      · rw [sc_top' x b h3]; omega
      · by_cases h4 : b = x.1
        · rw [sc_snd x b h3 h4]; omega
        · rw [sc_val x b h3 h4]; exact hv

lemma sc_top {k : ℕ} (x : Fin k × Fin k) (a : Fin k) (ha : a ≠ x.2) : sc x a < sc x x.2 := by
  have := a.isLt
  rw [sc_top' x x.2 rfl]
  by_cases h : a = x.1
  · rw [sc_snd x a ha h]; omega
  · rw [sc_val x a ha h]; omega

lemma memW {k : ℕ} (a b : Fin k) (hab : a ≠ b) (x : Fin k × Fin k) :
    ((x.1 = a ∨ x.1 = b) ∧ (decide (sc x a < sc x b) = true ↔ x.1 = a)) ↔
      (x = (b, a) ∨ x = (a, b)) := by
  obtain ⟨y, j⟩ := x
  have ha := a.isLt; have hb := b.isLt
  simp only [Prod.mk.injEq, decide_eq_true_eq]
  by_cases hya : y = a
  · subst hya
    have hyb : y ≠ b := hab
    simp only [true_or, true_and, iff_true, hyb, false_and, false_or]
    by_cases hjb : j = b
    · subst hjb
      rw [sc_snd (y, j) y hab rfl, sc_top' (y, j) j rfl]; simp
    · have hb1 : b ≠ j := Ne.symm hjb
      rw [sc_val (y, j) b hb1 (Ne.symm hyb)]
      constructor
      · intro hlt; exfalso
        by_cases hyj : y = j
        · rw [sc_top' (y, j) y hyj] at hlt; omega
        · rw [sc_snd (y, j) y hyj rfl] at hlt; omega
      · intro h; exact absurd h hjb
  · by_cases hyb : y = b
    · subst hyb
      simp only [or_true, true_and, hya, iff_false, false_and, and_true, or_false, not_lt]
      by_cases hja : j = a
      · subst hja
        rw [sc_top' (y, j) j rfl, sc_snd (y, j) y (Ne.symm hab) rfl]; simp
      · rw [sc_val (y, j) a (Ne.symm hja) (Ne.symm hya)]
        constructor
        · intro hle; exfalso
          by_cases hyj : y = j
          · rw [sc_top' (y, j) y hyj] at hle; omega
          · rw [sc_snd (y, j) y hyj rfl] at hle; omega
        · intro h; exact absurd h hja
    · simp [hya, hyb]

lemma sum_ite_diag {k : ℕ} (y : Fin k) (A B : ℝ) :
    ∑ j : Fin k, (if j = y then A else B) = A + ((k : ℝ) - 1) * B := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), if_pos rfl]
  rw [Finset.sum_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj)), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; exact y.elim0
    · exact h
  rw [Nat.cast_sub this]; push_cast; ring

end OVOT

open OVOT in
theorem solution (k : ℕ) (hk : 2 ≤ k) (r : ℝ) (hr : 0 ≤ r)
    (hr1 : ((k : ℝ) - 1) * r ≤ 1) :
    ∃ (X : Type) (_ : MeasurableSpace X) (D : Measure X) (_ : IsProbabilityMeasure D)
      (f : X → Fin k) (c : Fin k → Fin k → X → Bool) (h : X → Fin k),
      Measurable f ∧ (∀ l l', Measurable (c l l')) ∧
      (∀ l l', l ≠ l' → ∀ x, c l' l x = !c l l' x) ∧
      (∀ l l', l ≠ l' →
        (D {x | (f x = l ∨ f x = l') ∧ (c l l' x = true ↔ f x = l)}).toReal =
          r * (D {x | f x = l ∨ f x = l'}).toReal) ∧
      (∀ x l', (Finset.univ.filter fun l => l ≠ l' ∧ c l l' x = true).card ≤
        (Finset.univ.filter fun l => l ≠ h x ∧ c l (h x) x = true).card) ∧
      (D {x | h x ≠ f x}).toReal = ((k : ℝ) - 1) * r := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set w0 : ℝ := (1 - ((k : ℝ) - 1) * r) / k with hw0
  set w : Fin k × Fin k → ℝ := fun x => if x.2 = x.1 then w0 else r / k with hwdef
  have hw : ∀ x, 0 ≤ w x := by
    intro x; simp only [hwdef]; split_ifs
    · exact div_nonneg (by linarith) hk0.le
    · positivity
  set D : Measure (Fin k × Fin k) := ∑ x, ENNReal.ofReal (w x) • Measure.dirac x with hD
  have hDreal : ∀ t : Finset (Fin k × Fin k), (D ↑t).toReal = ∑ x ∈ t, w x := fun t =>
    real_apply_fin w hw t
  have hrow : ∀ y : Fin k, ∑ j : Fin k, w (y, j) = 1 / k := by
    intro y
    simp only [hwdef]
    rw [sum_ite_diag y w0 (r / k), hw0]
    field_simp; ring
  have htot : ∑ x, w x = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hprob : IsProbabilityMeasure D := by
    constructor
    have h1 := hDreal Finset.univ
    rw [Finset.coe_univ, htot] at h1
    have hne : D Set.univ ≠ ⊤ := by
      rw [hD, Measure.coe_finset_sum, Finset.sum_apply]
      exact ENNReal.sum_ne_top.2 fun x _ => by
        rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    rw [← ENNReal.ofReal_toReal hne, h1, ENNReal.ofReal_one]
  refine ⟨Fin k × Fin k, inferInstance, D, hprob, fun x => x.1,
    fun a b x => decide (sc x a < sc x b), fun x => x.2,
    measurable_of_countable _, fun l l' => measurable_of_countable _, ?_, ?_, ?_, ?_⟩
  · intro l l' hll x
    have hne := sc_inj x l l' hll
    rcases lt_or_gt_of_ne hne with h1 | h1
    · simp [h1, not_lt.2 h1.le]
    · simp [h1, not_lt.2 h1.le]
  · intro a b hab
    have hne : ((b, a) : Fin k × Fin k) ≠ (a, b) := by
      intro e; simp only [Prod.mk.injEq] at e; exact hab e.2
    have hW : {x : Fin k × Fin k | (x.1 = a ∨ x.1 = b) ∧ (decide (sc x a < sc x b) = true ↔ x.1 = a)}
        = ↑({(b, a), (a, b)} : Finset (Fin k × Fin k)) := by
      ext x; rw [Set.mem_setOf_eq, memW a b hab x]; simp
    have hP : {x : Fin k × Fin k | x.1 = a ∨ x.1 = b} =
        ↑(Finset.univ.filter fun x : Fin k × Fin k => x.1 = a ∨ x.1 = b) := by
      ext x; simp
    simp only
    rw [hW, hP, hDreal, hDreal, Finset.sum_pair hne, Finset.sum_filter, Fintype.sum_prod_type]
    have hrow2 : ∀ y : Fin k, (∑ j : Fin k, if (y, j).1 = a ∨ (y, j).1 = b then w (y, j) else 0) =
        if y = a ∨ y = b then 1 / (k : ℝ) else 0 := by
      intro y
      by_cases hy : y = a ∨ y = b
      · simp only [hy, if_true]; exact hrow y
      · simp only [hy, if_false, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl (fun y _ => hrow2 y), ← Finset.sum_filter]
    have hf2 : (Finset.univ.filter fun y : Fin k => y = a ∨ y = b) = {a, b} := by ext y; simp
    rw [hf2, Finset.sum_pair hab]
    have hw1 : w (b, a) = r / k := by simp only [hwdef]; rw [if_neg hab]
    have hw2 : w (a, b) = r / k := by simp only [hwdef]; rw [if_neg (Ne.symm hab)]
    rw [hw1, hw2]; ring
  · intro x l'
    have h1 : (Finset.univ.filter fun l => l ≠ x.2 ∧ decide (sc x l < sc x x.2) = true) =
        Finset.univ.erase x.2 := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
        decide_eq_true_eq]
      exact ⟨fun h => h.1, fun hl => ⟨hl, sc_top x l hl⟩⟩
    have h2 : (Finset.univ.filter fun l => l ≠ l' ∧ decide (sc x l < sc x l') = true) ⊆
        Finset.univ.erase l' := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact Finset.mem_erase.2 ⟨hl.1, Finset.mem_univ _⟩
    rw [h1]
    refine (Finset.card_le_card h2).trans (le_of_eq ?_)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_erase_of_mem (Finset.mem_univ _)]
  · have hE : {x : Fin k × Fin k | x.2 ≠ x.1} =
        ↑(Finset.univ.filter fun x : Fin k × Fin k => x.2 ≠ x.1) := by ext x; simp
    simp only
    rw [hE, hDreal, Finset.sum_filter, Fintype.sum_prod_type]
    have hrow3 : ∀ y : Fin k, (∑ j : Fin k, if (y, j).2 ≠ (y, j).1 then w (y, j) else 0) =
        ((k : ℝ) - 1) * (r / k) := by
      intro y
      have : ∀ j : Fin k, (if (y, j).2 ≠ (y, j).1 then w (y, j) else 0) =
          if j = y then 0 else r / k := by
        intro j
        by_cases hj : j = y
        · simp [hj]
        · simp only [hj, if_false, ne_eq, not_false_eq_true, if_true, hwdef]
      rw [Finset.sum_congr rfl (fun j _ => this j), sum_ite_diag]; ring
    rw [Finset.sum_congr rfl (fun y _ => hrow3 y), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
