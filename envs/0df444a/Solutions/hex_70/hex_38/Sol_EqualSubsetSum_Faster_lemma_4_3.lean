-- Prove2me | solution 1 for EqualSubsetSum.Faster.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:10:59.773162+00:00
-- url     : https://prove2.me/submissions/22fa8722-b85e-439b-a64b-442de237c81e

import Mathlib
import Definitions.hex_b0.hex_5c.Def_EqualSubsetSum_Faster_Problem
import Definitions.hex_a6.hex_0d.Def_EqualSubsetSum_Faster_Detector

open EqualSubsetSum.Faster

private lemma detTruncZero (d : ℕ) : truncAlt d 0 = 1 := by
  classical
  induction d with
  | zero => simp [truncAlt]
  | succ d ih =>
    rw [truncAlt, Finset.sum_range_succ]
    change truncAlt d 0 + (-1 : ℤ) ^ (d + 1) * (Nat.choose 0 (d + 1) : ℤ) = 1
    simp [ih, Nat.choose_zero_succ]

private lemma detTruncPos {d c : ℕ} (hd : Even d) (hc : c ≠ 0) :
    truncAlt d c = ((c - 1).choose d : ℤ) := by
  classical
  cases c with
  | zero => exact (hc rfl).elim
  | succ c =>
    simpa [truncAlt, hd.neg_one_pow] using
      (Int.alternating_sum_range_choose_eq_choose (n := c) (m := d))

private lemma detNoConflict {n : ℕ} (τ : Fin n → PosType) (a b : Fin n → ℤ)
    (h : ∀ i, a i - b i = -1 ∨ a i - b i = 0 ∨ a i - b i = 1) :
    conflicts τ a b = 0 := by
  classical
  by_contra hn
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn : 0 < (confX τ a ∩ confY τ b).card)
  have hi' := h i
  cases ht : τ i <;> simp [confX, confY, ht] at hi <;> omega

lemma detBound {n : ℕ} (τ : Fin n → PosType) (y : Fin n → ℤ)
    (A' B' : Finset (Fin n → ℤ))
    (hA : ∀ a ∈ A', ∀ i, FirstDigitOK (τ i) (a i))
    (hB : ∀ b ∈ B', ∀ i, SecondDigitOK (τ i) (b i))
    (d j : ℕ) (hd : Even d) (keep : sharedLabels τ y j A' B' → Bool)
    (a : Fin n → ℤ) (ha : a ∈ A') :
    (partnerCount y B' a : ℤ) ≤ correctedCount τ y d j A' B' keep a ∧
      (0 : ℤ) ≤ partnerCount y B' a := by
  classical
  refine ⟨?_, by positivity⟩
  have hpool (b : Fin n → ℤ) (hp : (a, b) ∈ correctionPool τ y d j A' B' keep) :
      weightedSum b y = weightedSum a y ∧ d < conflicts τ a b := by
    rcases (Finset.mem_filter.mp hp).2 with ⟨⟨ℓ, _, hL, hR⟩, htail⟩
    obtain ⟨J, _, hJ⟩ := Finset.mem_image.mp hL
    obtain ⟨K, _, hK⟩ := Finset.mem_image.mp hR
    exact ⟨(congrArg Prod.fst hK).trans (congrArg Prod.fst hJ).symm, htail⟩
  have hpoint (b : Fin n → ℤ) :
      (if IsValidPair y a b then (1 : ℤ) else 0) + (if a = b then 1 else 0) +
        (if (a, b) ∈ correctionPool τ y d j A' B' keep then ((conflicts τ a b - 1).choose d : ℤ) else 0) ≤
      (if weightedSum b y = weightedSum a y then truncAlt d (conflicts τ a b) else 0) := by
    by_cases hc : conflicts τ a b = 0
    · have hp : (a, b) ∉ correctionPool τ y d j A' B' keep := by
        intro h
        have ht := (hpool b h).2
        omega
      by_cases hab : a = b
      · subst b
        have hv : ¬ IsValidPair y a a := fun h => h.1 rfl
        simp [hv, hc, hp, detTruncZero]
      · by_cases hv : IsValidPair y a b
        · simp [hv, hab, hp, hv.2.1.symm, hc, detTruncZero]
        · simp only [if_neg hv, if_neg hab, if_neg hp, hc, detTruncZero, add_zero]
          split <;> norm_num
    · have hv : ¬ IsValidPair y a b := fun h => hc (detNoConflict τ a b h.2.2)
      have hab : a ≠ b := by
        intro heq
        subst b
        exact hc (detNoConflict τ a a (by intro i; simp))
      simp only [if_neg hv, if_neg hab, zero_add, detTruncPos hd hc]
      by_cases hp : (a, b) ∈ correctionPool τ y d j A' B' keep
      · simp [hp, (hpool b hp).1]
      · simp only [if_neg hp]
        split <;> positivity
  have hsum := Finset.sum_le_sum (s := B') (fun b _ => hpoint b)
  have hcount : (∑ b ∈ B', if IsValidPair y a b then (1 : ℤ) else 0) =
      (partnerCount y B' a : ℤ) := by
    rw [← Finset.sum_filter]
    simp [partnerCount]
  simp only [Finset.sum_add_distrib, hcount, Finset.sum_ite_eq] at hsum
  unfold correctedCount upperCount
  rw [Finset.sum_filter]
  linarith only [hsum]


lemma labelWitnesses {n : ℕ} (τ : Fin n → PosType) (y : Fin n → ℤ)
    (A' B' : Finset (Fin n → ℤ)) (d j : ℕ) (a b : Fin n → ℤ)
    (ha : a ∈ A') (hb : b ∈ B') (hk : weightedSum a y = weightedSum b y)
    (htail : d < conflicts τ a b) :
    ∃ T : Finset (sharedLabels τ y j A' B'),
      T.card = (conflicts τ a b).choose j ∧
      {keep | (a, b) ∉ correctionPool τ y d j A' B' keep} ⊆
        Set.univ.pi (fun l => if l ∈ T then ({false} : Set Bool) else Set.univ) := by
  classical
  let C := (confX τ a ∩ confY τ b).powersetCard j
  have both (J : C) : (weightedSum a y, J.val) ∈ labelsA τ y j a ∧
      (weightedSum a y, J.val) ∈ labelsB τ y j b := by
    have hJ : J.val ⊆ confX τ a ∩ confY τ b ∧ J.val.card = j :=
      Finset.mem_powersetCard.mp J.property
    constructor
    · unfold labelsA
      exact Finset.mem_image.mpr ⟨J.val, Finset.mem_powersetCard.mpr
        ⟨fun i hi => (Finset.mem_inter.mp (hJ.1 hi)).1, hJ.2⟩, rfl⟩
    · rw [hk]
      unfold labelsB
      exact Finset.mem_image.mpr ⟨J.val, Finset.mem_powersetCard.mpr
        ⟨fun i hi => (Finset.mem_inter.mp (hJ.1 hi)).2, hJ.2⟩, rfl⟩
  let label : C ↪ sharedLabels τ y j A' B' :=
    { toFun := fun J => ⟨(weightedSum a y, J.val), by
        unfold sharedLabels
        exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨a, ha, (both J).1⟩,
          Finset.mem_biUnion.mpr ⟨b, hb, (both J).2⟩⟩⟩
      inj' := by
        intro J K h
        exact Subtype.ext (congrArg (fun l : sharedLabels τ y j A' B' => l.val.2) h) }
  refine ⟨C.attach.map label, ?_, ?_⟩
  · simp only [Finset.card_map, Finset.card_attach, C, Finset.card_powersetCard, conflicts]
  · intro keep hmiss l _
    by_cases hl : l ∈ C.attach.map label
    · simp only [if_pos hl, Set.mem_singleton_iff]
      obtain ⟨J, _, rfl⟩ := Finset.mem_map.mp hl
      cases hkeep : keep (label J) with
      | false => rfl
      | true =>
        exfalso
        apply hmiss
        unfold correctionPool
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩,
          ⟨label J, hkeep, (both J).1, (both J).2⟩, htail⟩
    · simp only [if_neg hl, Set.mem_univ]


open EqualSubsetSum.Faster

theorem scalarBound (n d j c : ℕ) (hdc : d < c) (hjd : j ≤ d + 1) :
    (1 - (samplingProb n d j : ℝ)) ^ (c.choose j) ≤ Real.exp (-(16 * (n : ℝ))) := by
  have hdc' : d + 1 ≤ c := hdc
  cases hu : samplingExponent n d j with
  | zero =>
      have hc : c.choose j ≠ 0 := (Nat.choose_pos (hjd.trans hdc')).ne'
      simpa only [samplingProb, hu, pow_zero, sub_self, zero_pow hc] using
        (Real.exp_nonneg (-(16 * (n : ℝ))))
  | succ k =>
      have hprev : 32 * n * 2 ^ k ≤ (d + 1).choose j := by
        by_contra! h
        have hle : samplingExponent n d j ≤ k := by
          unfold samplingExponent
          exact csInf_le' (show k ∈ {u : ℕ | (d + 1).choose j < 32 * n * 2 ^ u} from h)
        omega
      have hcount : 32 * n * 2 ^ k ≤ c.choose j :=
        hprev.trans (Nat.choose_le_choose j hdc')
      have hreal : 32 * (n : ℝ) * 2 ^ k ≤ (c.choose j : ℝ) := by
        exact_mod_cast hcount
      have hmass : 16 * (n : ℝ) ≤ (c.choose j : ℝ) * (samplingProb n d j : ℝ) := by
        change 16 * (n : ℝ) ≤ (c.choose j : ℝ) * (1 / 2 : ℝ) ^ samplingExponent n d j
        rw [hu, div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
        rw [pow_succ]
        linarith only [hreal]
      calc
        (1 - (samplingProb n d j : ℝ)) ^ (c.choose j) ≤
            Real.exp (-(samplingProb n d j : ℝ)) ^ (c.choose j) := by
              apply pow_le_pow_left₀ (sub_nonneg.mpr (samplingProb n d j).property.2)
              linarith only [Real.add_one_le_exp (-(samplingProb n d j : ℝ))]
        _ = Real.exp ((c.choose j : ℝ) * -(samplingProb n d j : ℝ)) :=
          (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (-(16 * (n : ℝ))) := by
          apply Real.exp_le_exp.mpr
          simpa only [mul_neg, neg_le_neg_iff] using hmass


open MeasureTheory ProbabilityTheory

private lemma rectangleMass {n : ℕ} (S : Finset (ℤ × Finset (Fin n)))
    (p : unitInterval) (T : Finset S) :
    keepMeasure S p (Set.univ.pi (fun l => if l ∈ T then ({false} : Set Bool) else Set.univ)) =
      ENNReal.ofReal ((1 - (p : ℝ)) ^ T.card) := by
  classical
  let μ := bernoulliMeasure true false p
  have hfalse : μ ({false} : Set Bool) = ENNReal.ofReal (1 - (p : ℝ)) := by
    have hr : μ.real ({false} : Set Bool) = 1 - (p : ℝ) :=
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp) (by simp)
    rw [← hr, ofReal_measureReal]
  unfold keepMeasure
  rw [Measure.pi_pi, ENNReal.ofReal_pow (sub_nonneg.mpr p.property.2)]
  calc
    _ = ∏ l : S, if l ∈ T then ENNReal.ofReal (1 - (p : ℝ)) else 1 := by
      apply Finset.prod_congr rfl
      intro l _
      by_cases h : l ∈ T
      · simpa only [if_pos h] using hfalse
      · simp [h]
    _ = _ := by rw [Finset.prod_ite_mem_eq]; simp


theorem solution {n : ℕ} (τ : Fin n → PosType) (y : Fin n → ℤ) (A' B' : Finset (Fin n → ℤ))
    (hA : ∀ a ∈ A', ∀ i, FirstDigitOK (τ i) (a i))
    (hB : ∀ b ∈ B', ∀ i, SecondDigitOK (τ i) (b i))
    (d j : ℕ) (hd : Even d) (hdn : d ≤ n) (hj : 1 ≤ j) (hjd : j ≤ d + 1) :
    (∀ keep : sharedLabels τ y j A' B' → Bool, ∀ a ∈ A',
        (partnerCount y B' a : ℤ) ≤ correctedCount τ y d j A' B' keep a ∧
          (0 : ℤ) ≤ partnerCount y B' a) ∧
    (∀ a ∈ A', ∀ b ∈ B', weightedSum a y = weightedSum b y → d < conflicts τ a b →
        keepMeasure (sharedLabels τ y j A' B') (samplingProb n d j)
            {keep | (a, b) ∉ correctionPool τ y d j A' B' keep}
          ≤ ENNReal.ofReal (Real.exp (-(16 * (n : ℝ))))) := by
  classical
  constructor
  · intro keep a ha
    exact detBound τ y A' B' hA hB d j hd keep a ha
  · intro a ha b hb hk ht
    obtain ⟨T, hcard, hsub⟩ := labelWitnesses τ y A' B' d j a b ha hb hk ht
    refine (measure_mono (μ := keepMeasure _ (samplingProb n d j)) hsub).trans ?_
    rw [rectangleMass, hcard]
    exact ENNReal.ofReal_le_ofReal (scalarBound n d j (conflicts τ a b) ht hjd)
