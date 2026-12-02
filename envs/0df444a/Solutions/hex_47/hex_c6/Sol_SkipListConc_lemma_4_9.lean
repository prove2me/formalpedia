-- Prove2me | solution 1 for SkipListConc.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T05:04:12.080745+00:00
-- url     : https://prove2.me/submissions/e055583c-9b34-4593-9998-8f3f801780d4

import Mathlib
import Definitions.hex_cd.hex_1c.Def_SkipListConc_gapLen
import Definitions.hex_ce.hex_8d.Def_SkipListConc_Mp

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.L49

open SkipListConc

lemma gapLen_le {Ω : Type*} (mark : ℕ → Ω → Bool) (i : ℕ) (ω : Ω) : gapLen mark i ω ≤ i :=
  Nat.find_le (Or.inl rfl)

lemma le_gapLen_iff {Ω : Type*} (mark : ℕ → Ω → Bool) (i a : ℕ) (ω : Ω) :
    a ≤ gapLen mark i ω ↔ ∀ b < a, b ≠ i ∧ mark (i - b) ω = false := by
  unfold gapLen
  rw [Nat.le_find_iff]
  refine forall₂_congr fun b _ => ?_
  simp [not_or]

lemma measurable_gapLen {Ω : Type*} [MeasurableSpace Ω] (mark : ℕ → Ω → Bool)
    (hmeas : ∀ i, Measurable (mark i)) (i : ℕ) : Measurable (fun ω => gapLen mark i ω) := by
  have hge : ∀ a, MeasurableSet {ω | a ≤ gapLen mark i ω} := by
    intro a
    have : {ω | a ≤ gapLen mark i ω} = ⋂ b ∈ Finset.range a,
        {ω | b ≠ i ∧ mark (i - b) ω = false} := by
      ext ω; simp [le_gapLen_iff]
    rw [this]
    refine Finset.measurableSet_biInter _ fun b _ => ?_
    by_cases hb : b = i
    · simp [hb]
    · simp only [ne_eq, hb, not_false_eq_true, true_and]
      exact (hmeas _) (measurableSet_singleton false)
  refine measurable_to_countable' fun a => ?_
  have : (fun ω => gapLen mark i ω) ⁻¹' {a} =
      {ω | a ≤ gapLen mark i ω} \ {ω | a + 1 ≤ gapLen mark i ω} := by
    ext ω; simp; omega
  rw [this]
  exact (hge a).diff (hge (a + 1))

lemma tail_gap (p : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (mark : ℕ → Ω → Bool)
    (hmeas : ∀ i, Measurable (mark i))
    (hind : iIndepFun (fun i : Finset.Icc 1 N => mark i) P)
    (hprob : ∀ i ∈ Finset.Icc 1 N, ENNReal.ofReal p ≤ P {ω | mark i ω = true})
    (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) (hi : i ∈ Finset.Icc 1 N) (a : ℕ) :
    P {ω | a ≤ gapLen mark i ω} ≤ ENNReal.ofReal (1 - p) ^ a := by
  have hi' := Finset.mem_Icc.1 hi
  by_cases hai : a ≤ i
  · set T : Finset (Finset.Icc 1 N) :=
      Finset.subtype (fun x => x ∈ Finset.Icc 1 N) (Finset.Ioc (i - a) i) with hT
    have hsub : {ω | a ≤ gapLen mark i ω} ⊆
        ⋂ j ∈ T, (fun ω => mark (j : ℕ) ω) ⁻¹' {false} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, le_gapLen_iff] at hω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      intro j hj
      have hj' := Finset.mem_subtype.1 hj
      rw [Finset.mem_Ioc] at hj'
      have := (hω (i - j) (by omega)).2
      have e : i - (i - (j : ℕ)) = j := by omega
      rwa [e] at this
    have hindep := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind) T
      (sets := fun _ => {false}) (fun _ _ => measurableSet_singleton _)
    have hcard : T.card = a := by
      rw [hT, Finset.card_subtype]
      have : (Finset.Ioc (i - a) i).filter (fun x => x ∈ Finset.Icc 1 N) = Finset.Ioc (i - a) i := by
        apply Finset.filter_true_of_mem
        intro x hx
        rw [Finset.mem_Ioc] at hx
        rw [Finset.mem_Icc]; omega
      rw [this, Nat.card_Ioc]; omega
    calc P {ω | a ≤ gapLen mark i ω}
        ≤ P (⋂ j ∈ T, (fun ω => mark (j : ℕ) ω) ⁻¹' {false}) := measure_mono hsub
      _ = ∏ j ∈ T, P ((fun ω => mark (j : ℕ) ω) ⁻¹' {false}) := hindep
      _ ≤ ∏ j ∈ T, ENNReal.ofReal (1 - p) := by
          refine Finset.prod_le_prod' fun j _ => ?_
          have hj := hprob j j.2
          have hm : MeasurableSet {ω | mark (j : ℕ) ω = true} :=
            (hmeas _) (measurableSet_singleton true)
          have : (fun ω => mark (j : ℕ) ω) ⁻¹' {false} = {ω | mark (j : ℕ) ω = true}ᶜ := by
            ext ω; simp
          rw [this, prob_compl_eq_one_sub hm]
          calc 1 - P {ω | mark (j : ℕ) ω = true} ≤ 1 - ENNReal.ofReal p :=
                tsub_le_tsub_left hj _
            _ = ENNReal.ofReal (1 - p) := by
                rw [ENNReal.ofReal_sub 1 hp0.le, ENNReal.ofReal_one]
      _ = ENNReal.ofReal (1 - p) ^ a := by rw [Finset.prod_const, hcard]
  · have : {ω | a ≤ gapLen mark i ω} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt (gapLen_le mark i ω) (by omega)
    rw [this]; simp

lemma exp_layer (η : ℝ) (A N : ℕ) (h : A ≤ N) :
    Real.exp (η * A) = 1 + ∑ a ∈ Finset.range N,
      (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) * (if a + 1 ≤ A then 1 else 0) := by
  have h1 : ∑ a ∈ Finset.range N,
      (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) * (if a + 1 ≤ A then 1 else 0) =
      ∑ a ∈ Finset.range A, (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1
    ext a; simp; omega
  rw [h1]
  have := Finset.sum_range_sub (fun a : ℕ => Real.exp (η * (a : ℝ))) A
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, Real.exp_zero] at this
  rw [this]; ring

lemma real_sum_le (p η : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hη0 : 0 < η)
    (hη1 : η < Real.log (1 / (1 - p))) (N : ℕ) :
    1 + ∑ a ∈ Finset.range N,
      (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) * (1 - p) ^ (a + 1) ≤ Mp p η := by
  have hr : (1 - p) * Real.exp η < 1 := by
    have : Real.exp η < 1 / (1 - p) := by
      calc Real.exp η < Real.exp (Real.log (1 / (1 - p))) := Real.exp_lt_exp.2 hη1
        _ = 1 / (1 - p) := Real.exp_log (by apply div_pos one_pos; linarith)
    rw [lt_div_iff₀ (by linarith)] at this
    linarith
  have hr0 : 0 ≤ (1 - p) * Real.exp η := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hg := (hasSum_geometric_of_lt_one hr0 hr).mul_left ((Real.exp η - 1) * (1 - p))
  have hterm : ∀ a : ℕ, (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) * (1 - p) ^ (a + 1) =
      (Real.exp η - 1) * (1 - p) * ((1 - p) * Real.exp η) ^ a := by
    intro a
    rw [mul_add, mul_one, Real.exp_add, mul_pow]
    ring_nf
    rw [← Real.exp_nat_mul]
    ring_nf
  simp only [hterm]
  have hle := sum_le_hasSum (Finset.range N) (fun i _ => by
    have h1 : 0 ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
    have h2 : 0 ≤ 1 - p := by linarith
    exact mul_nonneg (mul_nonneg h1 h2) (pow_nonneg hr0 _)) hg
  have hpos : 0 < 1 - (1 - p) * Real.exp η := by linarith
  have : Mp p η = 1 + (Real.exp η - 1) * (1 - p) * (1 - (1 - p) * Real.exp η)⁻¹ := by
    unfold Mp
    field_simp
    ring
  rw [this]
  linarith

lemma mgf_gap (p : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (mark : ℕ → Ω → Bool)
    (hmeas : ∀ i, Measurable (mark i))
    (hind : iIndepFun (fun i : Finset.Icc 1 N => mark i) P)
    (hprob : ∀ i ∈ Finset.Icc 1 N, ENNReal.ofReal p ≤ P {ω | mark i ω = true})
    (hp0 : 0 < p) (hp1 : p < 1) (η : ℝ) (hη0 : 0 < η)
    (hη1 : η < Real.log (1 / (1 - p))) (i : ℕ) (hi : i ∈ Finset.Icc 1 N) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (η * (gapLen mark i ω : ℝ))) ∂P ≤
      ENNReal.ofReal (Mp p η) := by
  have hi' := Finset.mem_Icc.1 hi
  have hd : ∀ a : ℕ, 0 ≤ Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a) := by
    intro a
    have : Real.exp (η * a) ≤ Real.exp (η * ((a : ℝ) + 1)) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (η * (gapLen mark i ω : ℝ))) =
      1 + ∑ a ∈ Finset.range N,
        ENNReal.ofReal (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) *
        Set.indicator {ω | a + 1 ≤ gapLen mark i ω} (fun _ => (1 : ENNReal)) ω := by
    intro ω
    rw [exp_layer η (gapLen mark i ω) N ((gapLen_le mark i ω).trans hi'.2)]
    have : ∀ a ∈ Finset.range N, 0 ≤ (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) *
        (if a + 1 ≤ gapLen mark i ω then (1:ℝ) else 0) := by
      intro a _
      split_ifs
      · simpa using hd a
      · simp
    rw [ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg this),
      ENNReal.ofReal_sum_of_nonneg this, ENNReal.ofReal_one]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a + 1 ≤ gapLen mark i ω
    · rw [if_pos h, Set.indicator_of_mem (by exact h)]; simp
    · rw [if_neg h, Set.indicator_of_notMem (by exact h)]; simp
  have hmE : ∀ a, MeasurableSet {ω | a + 1 ≤ gapLen mark i ω} := by
    intro a
    exact (measurableSet_le measurable_const (measurable_gapLen mark hmeas i))
  simp_rw [hpt]
  have hmT : ∀ a ∈ Finset.range N, Measurable (fun ω => ENNReal.ofReal
        (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) *
        Set.indicator {ω | a + 1 ≤ gapLen mark i ω} (fun _ => (1 : ENNReal)) ω) :=
    fun a _ => measurable_const.mul (measurable_const.indicator (hmE a))
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_finset_sum (Finset.range N) hmT]
  have hstep : ∀ a ∈ Finset.range N,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) *
        Set.indicator {ω | a + 1 ≤ gapLen mark i ω} (fun _ => (1 : ENNReal)) ω ∂P ≤
      ENNReal.ofReal ((Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) * (1 - p) ^ (a + 1)) := by
    intro a _
    rw [lintegral_const_mul _ (measurable_const.indicator (hmE a)),
      lintegral_indicator_const (hmE a), one_mul, ENNReal.ofReal_mul (hd a), ENNReal.ofReal_pow (by linarith)]
    exact mul_le_mul_right (tail_gap p P N mark hmeas hind hprob hp0 hp1 i hi (a + 1)) _
  calc _ ≤ 1 + ∑ a ∈ Finset.range N, ENNReal.ofReal
        ((Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) * (1 - p) ^ (a + 1)) :=
        add_le_add le_rfl (Finset.sum_le_sum hstep)
    _ = ENNReal.ofReal (1 + ∑ a ∈ Finset.range N,
        (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) * (1 - p) ^ (a + 1)) := by
        have hnn : ∀ a ∈ Finset.range N,
            0 ≤ (Real.exp (η * ((a : ℝ) + 1)) - Real.exp (η * a)) * (1 - p) ^ (a + 1) :=
          fun a _ => mul_nonneg (hd a) (pow_nonneg (by linarith) _)
        rw [ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg hnn),
          ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.ofReal_one]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (real_sum_le p η hp0 hp1 hη0 hη1 N)


lemma jensen_real (N : ℕ) (w A : ℕ → ℝ) (hw : ∀ i ∈ Finset.Icc 1 N, 0 ≤ w i) (S : ℝ) (hS0 : 0 < S)
    (hS : ∑ i ∈ Finset.Icc 1 N, w i ≤ S) (η : ℝ) :
    Real.exp (η * (∑ i ∈ Finset.Icc 1 N, w i * A i) / S) ≤
      ∑ i ∈ Finset.Icc 1 N, (w i / S) * Real.exp (η * A i) +
        (1 - (∑ i ∈ Finset.Icc 1 N, w i) / S) := by
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 N := by simp
  set W := ∑ i ∈ Finset.Icc 1 N, w i with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg hw
  have hWS : W / S ≤ 1 := (div_le_one hS0).2 hS
  have key := convexOn_exp.map_sum_le (t := insert 0 (Finset.Icc 1 N))
    (w := fun j => if j = 0 then 1 - W / S else w j / S)
    (p := fun j => if j = 0 then 0 else η * A j)
    (by
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp; linarith
      · have : j ≠ 0 := by have := (Finset.mem_Icc.1 hj).1; omega
        simp only [this, if_false]
        exact div_nonneg (hw j hj) hS0.le)
    (by
      rw [Finset.sum_insert h0]
      simp only [if_true]
      have : ∑ x ∈ Finset.Icc 1 N, (if x = 0 then 1 - W / S else w x / S) = W / S := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj => ?_
        have : j ≠ 0 := by have := (Finset.mem_Icc.1 hj).1; omega
        simp [this]
      rw [this]; ring)
    (fun _ _ => Set.mem_univ _)
  rw [Finset.sum_insert h0, Finset.sum_insert h0] at key
  simp only [if_true, smul_eq_mul, mul_zero, Real.exp_zero, zero_add] at key
  have e1 : ∑ x ∈ Finset.Icc 1 N, (if x = 0 then 1 - W / S else w x / S) *
      (if x = 0 then (0:ℝ) else η * A x) = η * (∑ i ∈ Finset.Icc 1 N, w i * A i) / S := by
    rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun (j : ℕ) hj => ?_
    have : j ≠ 0 := by have := (Finset.mem_Icc.1 hj).1; omega
    simp only [this, if_false]; ring
  have e2 : ∑ x ∈ Finset.Icc 1 N, (if x = 0 then 1 - W / S else w x / S) *
      Real.exp (if x = 0 then (0:ℝ) else η * A x) =
      ∑ i ∈ Finset.Icc 1 N, (w i / S) * Real.exp (η * A i) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≠ 0 := by have := (Finset.mem_Icc.1 hj).1; omega
    simp [this]
  rw [e1, e2] at key
  linarith


lemma mgf_main (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (mark : ℕ → Ω → Bool)
    (hmeas : ∀ i, Measurable (mark i))
    (hind : iIndepFun (fun i : Finset.Icc 1 N => mark i) P)
    (hprob : ∀ i ∈ Finset.Icc 1 N, ENNReal.ofReal p ≤ P {ω | mark i ω = true})
    (w : ℕ → ℝ) (hw : ∀ i ∈ Finset.Icc 1 N, 0 ≤ w i) (S : ℝ) (hS0 : 0 < S)
    (hS : ∑ i ∈ Finset.Icc 1 N, w i ≤ S) (η : ℝ) (hη0 : 0 < η)
    (hη1 : η < Real.log (1 / (1 - p))) :
    ∫⁻ ω, ENNReal.ofReal
        (Real.exp (η * (∑ i ∈ Finset.Icc 1 N, w i * (gapLen mark i ω : ℝ)) / S)) ∂P ≤
      ENNReal.ofReal (Real.exp ((Mp p η - 1) * (∑ i ∈ Finset.Icc 1 N, w i) / S)) := by
  set W := ∑ i ∈ Finset.Icc 1 N, w i with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg hw
  have hWS : W / S ≤ 1 := (div_le_one hS0).2 hS
  have hMp : 0 < Mp p η := by
    have hr : (1 - p) * Real.exp η < 1 := by
      have : Real.exp η < 1 / (1 - p) := by
        calc Real.exp η < Real.exp (Real.log (1 / (1 - p))) := Real.exp_lt_exp.2 hη1
          _ = 1 / (1 - p) := Real.exp_log (by apply div_pos one_pos; linarith)
      rw [lt_div_iff₀ (by linarith)] at this
      linarith
    unfold Mp; exact div_pos hp0 (by linarith)
  have hnnw : ∀ i ∈ Finset.Icc 1 N, 0 ≤ w i / S := fun i hi => div_nonneg (hw i hi) hS0.le
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (η * (∑ i ∈ Finset.Icc 1 N, w i * (gapLen mark i ω : ℝ)) / S)) ≤
      ∑ i ∈ Finset.Icc 1 N, ENNReal.ofReal (w i / S) *
        ENNReal.ofReal (Real.exp (η * (gapLen mark i ω : ℝ))) + ENNReal.ofReal (1 - W / S) := by
    intro ω
    have := jensen_real N w (fun i => (gapLen mark i ω : ℝ)) hw S hS0 hS η
    refine (ENNReal.ofReal_le_ofReal this).trans ?_
    have hn : ∀ i ∈ Finset.Icc 1 N, 0 ≤ (w i / S) * Real.exp (η * (gapLen mark i ω : ℝ)) :=
      fun i hi => mul_nonneg (hnnw i hi) (Real.exp_pos _).le
    rw [ENNReal.ofReal_add (Finset.sum_nonneg hn) (by linarith), ENNReal.ofReal_sum_of_nonneg hn]
    refine le_of_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ENNReal.ofReal_mul (hnnw i hi)]
  have hmeasI : ∀ i ∈ Finset.Icc 1 N, Measurable (fun ω => ENNReal.ofReal (w i / S) *
        ENNReal.ofReal (Real.exp (η * (gapLen mark i ω : ℝ)))) := by
    intro i _
    exact measurable_const.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_from_nat.comp (measurable_gapLen mark hmeas i)))))
  calc _ ≤ ∫⁻ ω, (∑ i ∈ Finset.Icc 1 N, ENNReal.ofReal (w i / S) *
        ENNReal.ofReal (Real.exp (η * (gapLen mark i ω : ℝ))) + ENNReal.ofReal (1 - W / S)) ∂P :=
        lintegral_mono hpt
    _ = ∑ i ∈ Finset.Icc 1 N, ENNReal.ofReal (w i / S) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (η * (gapLen mark i ω : ℝ))) ∂P + ENNReal.ofReal (1 - W / S) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finset_sum (Finset.Icc 1 N) hmeasI]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hmg : Measurable (fun ω => ENNReal.ofReal (Real.exp (η * (gapLen mark i ω : ℝ)))) :=
          ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (measurable_from_nat.comp (measurable_gapLen mark hmeas i))))
        rw [lintegral_const_mul _ hmg]
    _ ≤ ∑ i ∈ Finset.Icc 1 N, ENNReal.ofReal (w i / S) * ENNReal.ofReal (Mp p η) +
        ENNReal.ofReal (1 - W / S) := by
        gcongr with i hi
        exact mgf_gap p P N mark hmeas hind hprob hp0 hp1 η hη0 hη1 i hi
    _ = ENNReal.ofReal (1 + (Mp p η - 1) * W / S) := by
        have hn : ∀ i ∈ Finset.Icc 1 N, 0 ≤ (w i / S) * Mp p η :=
          fun i hi => mul_nonneg (hnnw i hi) hMp.le
        have h1 : ∑ i ∈ Finset.Icc 1 N, ENNReal.ofReal (w i / S) * ENNReal.ofReal (Mp p η) =
            ENNReal.ofReal (W / S * Mp p η) := by
          calc _ = ∑ i ∈ Finset.Icc 1 N, ENNReal.ofReal ((w i / S) * Mp p η) :=
                Finset.sum_congr rfl fun i hi => (ENNReal.ofReal_mul (hnnw i hi)).symm
            _ = ENNReal.ofReal (∑ i ∈ Finset.Icc 1 N, (w i / S) * Mp p η) :=
                (ENNReal.ofReal_sum_of_nonneg hn).symm
            _ = _ := by
                congr 1
                rw [← Finset.sum_mul, ← Finset.sum_div]
        rw [h1, ← ENNReal.ofReal_add (mul_nonneg (div_nonneg hW0 hS0.le) hMp.le) (by linarith)]
        congr 1
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp ((Mp p η - 1) * W / S)])


end SkipListConc.Dev.L49

namespace SkipListConc

open SkipListConc.Dev.L49 in
theorem chk_lemma_4_9 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (mark : ℕ → Ω → Bool)
    (hmeas : ∀ i, Measurable (mark i))
    (hind : iIndepFun (fun i : Finset.Icc 1 N => mark i) P)
    (hprob : ∀ i ∈ Finset.Icc 1 N, ENNReal.ofReal p ≤ P {ω | mark i ω = true})
    (w : ℕ → ℝ) (hw : ∀ i ∈ Finset.Icc 1 N, 0 ≤ w i) (S : ℝ)
    (hS : ∑ i ∈ Finset.Icc 1 N, w i ≤ S) (η : ℝ) (hη0 : 0 < η)
    (hη1 : η < Real.log (1 / (1 - p))) :
    ∫⁻ ω, ENNReal.ofReal
        (Real.exp (η * (∑ i ∈ Finset.Icc 1 N, w i * (gapLen mark i ω : ℝ)) / S)) ∂P ≤
      ENNReal.ofReal (Real.exp ((Mp p η - 1) * (∑ i ∈ Finset.Icc 1 N, w i) / S)) ∧
    ∀ u : ℝ, 0 ≤ u →
      P {ω | (Mp p η - 1) / η * (∑ i ∈ Finset.Icc 1 N, w i) + S / η * u <
          ∑ i ∈ Finset.Icc 1 N, w i * (gapLen mark i ω : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-u)) := by
  have hW0 : 0 ≤ ∑ i ∈ Finset.Icc 1 N, w i := Finset.sum_nonneg hw
  rcases (hW0.trans hS).eq_or_lt with hS0 | hS0
  · -- S = 0
    have hS0' : S = 0 := hS0.symm
    have hW : ∑ i ∈ Finset.Icc 1 N, w i = 0 := le_antisymm (hS0' ▸ hS) hW0
    have hwi : ∀ i ∈ Finset.Icc 1 N, w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hw).1 hW
    have hC : ∀ ω, ∑ i ∈ Finset.Icc 1 N, w i * (gapLen mark i ω : ℝ) = 0 :=
      fun ω => Finset.sum_eq_zero fun i hi => by simp [hwi i hi]
    refine ⟨?_, fun u hu => ?_⟩
    · simp only [hS0', div_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ,
        mul_one, le_refl]
    · have : {ω | (Mp p η - 1) / η * (∑ i ∈ Finset.Icc 1 N, w i) + S / η * u <
          ∑ i ∈ Finset.Icc 1 N, w i * (gapLen mark i ω : ℝ)} = ∅ := by
        ext ω
        simp [hC, hW, hS0']
      rw [this]; simp
  · have hmg := mgf_main p hp0 hp1 P N mark hmeas hind hprob w hw S hS0 hS η hη0 hη1
    refine ⟨hmg, fun u hu => ?_⟩
    set W := ∑ i ∈ Finset.Icc 1 N, w i with hW
    set a : ℝ := (Mp p η - 1) * W / S with ha
    have hmC : Measurable (fun ω => ENNReal.ofReal
        (Real.exp (η * (∑ i ∈ Finset.Icc 1 N, w i * (gapLen mark i ω : ℝ)) / S))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_const.mul
          (measurable_from_nat.comp (measurable_gapLen mark hmeas i)))).div_const S))
    have hsub : {ω | (Mp p η - 1) / η * W + S / η * u <
          ∑ i ∈ Finset.Icc 1 N, w i * (gapLen mark i ω : ℝ)} ⊆
        {ω | ENNReal.ofReal (Real.exp (a + u)) ≤ ENNReal.ofReal
          (Real.exp (η * (∑ i ∈ Finset.Icc 1 N, w i * (gapLen mark i ω : ℝ)) / S))} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.2
      have h1 : η * ((Mp p η - 1) / η * W + S / η * u) <
          η * ∑ i ∈ Finset.Icc 1 N, w i * (gapLen mark i ω : ℝ) := mul_lt_mul_of_pos_left hω hη0
      have h2 : η * ((Mp p η - 1) / η * W + S / η * u) = (Mp p η - 1) * W + S * u := by
        field_simp
      rw [h2] at h1
      have h3 : a + u = ((Mp p η - 1) * W + S * u) / S := by
        rw [ha]; field_simp
      rw [h3]
      exact div_le_div_of_nonneg_right h1.le hS0.le
    have hmk := mul_meas_ge_le_lintegral₀ (μ := P) hmC.aemeasurable (ENNReal.ofReal (Real.exp (a + u)))
    have hε0 : ENNReal.ofReal (Real.exp (a + u)) ≠ 0 := by
      simpa using Real.exp_pos _
    have hεtop : ENNReal.ofReal (Real.exp (a + u)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hid : ENNReal.ofReal (Real.exp (a + u)) * ENNReal.ofReal (Real.exp (-u)) =
        ENNReal.ofReal (Real.exp a) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    calc _ ≤ P {ω | ENNReal.ofReal (Real.exp (a + u)) ≤ ENNReal.ofReal
          (Real.exp (η * (∑ i ∈ Finset.Icc 1 N, w i * (gapLen mark i ω : ℝ)) / S))} :=
          measure_mono hsub
      _ ≤ _ := by
        have h4 : ENNReal.ofReal (Real.exp (a + u)) * P {ω | ENNReal.ofReal (Real.exp (a + u)) ≤
            ENNReal.ofReal (Real.exp (η * (∑ i ∈ Finset.Icc 1 N, w i * (gapLen mark i ω : ℝ)) / S))} ≤
            ENNReal.ofReal (Real.exp (a + u)) * ENNReal.ofReal (Real.exp (-u)) :=
          hmk.trans (hmg.trans (le_of_eq hid.symm))
        exact (ENNReal.mul_le_mul_iff_right hε0 hεtop).1 h4

end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_lemma_4_9 := @SkipListConc.chk_lemma_4_9
