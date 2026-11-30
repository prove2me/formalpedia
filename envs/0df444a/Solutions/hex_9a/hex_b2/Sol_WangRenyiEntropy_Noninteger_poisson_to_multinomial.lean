-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.poisson_to_multinomial
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:03:58.781663+00:00
-- url     : https://prove2.me/submissions/b610920c-c9c1-4d48-8960-418a5002af15

import Definitions.hex_cf.hex_e8.Def_WangRenyiEntropy_Noninteger_SamplingExperiment
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace POIS
open WangRenyiEntropy.Noninteger
lemma pw_meas {d : ℕ} (s : Set (PoissonWord d)) : MeasurableSet s := by
  have h : ∀ a, MeasurableSet[MeasurableSpace.map (Sigma.mk a) inferInstance] s :=
    fun a => (Set.to_countable (Sigma.mk a ⁻¹' s)).measurableSet
  exact MeasurableSpace.measurableSet_iInf.2 h
instance pw_msc {d : ℕ} : MeasurableSingletonClass (PoissonWord d) := ⟨fun _ => pw_meas _⟩
lemma poi_apply (r : ℝ≥0) (T : Set ℕ) :
    poissonMeasure r T = ∑' N, poissonMeasure r {N} * T.indicator 1 N := by
  rw [poissonMeasure, Measure.sum_apply _ (Set.to_countable T).measurableSet]
  congr 1; ext N
  rw [Measure.sum_smul_dirac_singleton, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (Set.to_countable T).measurableSet]
lemma poi_tsum (r : ℝ≥0) : ∑' N, poissonMeasure r {N} = 1 := by
  have := poi_apply r Set.univ
  simp only [Set.indicator_univ, Pi.one_apply, mul_one] at this
  rw [← this, measure_univ]
lemma pwl_lintegral {d : ℕ} (M : ℝ) (p : Law d) (f : PoissonWord d → ℝ≥0∞) :
    ∫⁻ w, f w ∂poissonWordLaw M p =
      ∑' N, ∑ u : Word d N, poissonMeasure (Real.toNNReal M) {N} *
        ENNReal.ofReal (∏ j, p.val (u j)) * f ⟨N, u⟩ := by
  rw [poissonWordLaw, lintegral_sum_measure, ENNReal.tsum_sigma']
  congr 1; ext N
  rw [tsum_fintype]
  congr 1; ext u
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
lemma mult_lintegral {d n : ℕ} (p : Law d) (f : Word d n → ℝ≥0∞) :
    ∫⁻ w, f w ∂multinomialLaw n p = ∑ u : Word d n, ENNReal.ofReal (∏ j, p.val (u j)) * f u := by
  rw [multinomialLaw, lintegral_finsetSum_measure]
  congr 1; ext u
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
lemma sum_word_prod {d k : ℕ} (p : Law d) :
    ∑ u : Word d k, ENNReal.ofReal (∏ j, p.val (u j)) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => Finset.prod_nonneg fun j _ => p.2.1 _)]
  rw [← Fintype.sum_pow (fun i => p.val i) k, p.2.2, one_pow, ENNReal.ofReal_one]
lemma mult_total {d n : ℕ} (p : Law d) : multinomialLaw n p Set.univ = 1 := by
  rw [← setLIntegral_one, Measure.restrict_univ, mult_lintegral]
  simp only [mul_one]; exact sum_word_prod p
lemma success_le_one {d n : ℕ} (p : Law d) (A : Estimator (Word d n)) (t ε : ℝ) :
    successProbability (multinomialLaw n p) A t ε ≤ 1 := by
  unfold successProbability
  calc ∫⁻ w, (A w : Measure ℝ) {z | |z - t| ≤ ε} ∂multinomialLaw n p
      ≤ ∫⁻ w, 1 ∂multinomialLaw n p := lintegral_mono fun w => prob_le_one
    _ = 1 := by rw [lintegral_one, mult_total]
lemma sum_split {d n k : ℕ} (p : Law d) (g : Word d n → ℝ≥0∞) :
    ∑ u : Word d (n + k), ENNReal.ofReal (∏ j, p.val (u j)) * g (fun j => u (Fin.castAdd k j)) =
      ∑ u : Word d n, ENNReal.ofReal (∏ j, p.val (u j)) * g u := by
  rw [← (Fin.appendEquiv n k).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u1 _ => ?_
  simp only [Fin.appendEquiv_apply, Fin.append_left]
  have : ∀ u2 : Word d k, ENNReal.ofReal (∏ j, p.val (Fin.append u1 u2 j)) =
      ENNReal.ofReal (∏ j, p.val (u1 j)) * ENNReal.ofReal (∏ j, p.val (u2 j)) := by
    intro u2
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => p.2.1 _)]
  simp_rw [this]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_word_prod, mul_one]
end POIS
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators Nat
namespace POIS
open WangRenyiEntropy.Noninteger
def cnt {d N : ℕ} (u : Word d N) : Fin d → ℕ :=
  fun i => (Finset.univ.filter fun j => u j = i).card
lemma wordCounts_eq {d : ℕ} (w : PoissonWord d) : wordCounts w = cnt w.2 := rfl
lemma cnt_cons {d M : ℕ} (a : Fin d) (y : Fin M → Fin d) (i : Fin d) :
    cnt (Fin.cons a y : Fin (M+1) → Fin d) i = cnt y i + if a = i then 1 else 0 := by
  unfold cnt
  rw [Fin.card_filter_univ_succ']
  simp [add_comm]
lemma sum_cnt {d M : ℕ} (y : Fin M → Fin d) : ∑ i, cnt y i = M := by
  unfold cnt
  have := (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := y) (fun j _ => Finset.mem_univ (y j)))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm
lemma sum_prod_descFactorial {d : ℕ} (X : Fin d → ℕ) :
    ∀ M : ℕ, ∑ y : Fin M → Fin d, ∏ i, (X i).descFactorial (cnt y i) =
      (∑ i, X i).descFactorial M
  | 0 => by simp [cnt]
  | M+1 => by
    rw [← (Fin.consEquiv (fun _ : Fin (M+1) => Fin d)).sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    change ∑ y : Fin M → Fin d, ∑ a : Fin d,
      ∏ i, (X i).descFactorial (cnt (Fin.cons a y : Fin (M+1) → Fin d) i) = _
    have key : ∀ y : Fin M → Fin d,
        ∑ a, ∏ i, (X i).descFactorial (cnt (Fin.cons a y : Fin (M+1) → Fin d) i)
        = (∏ i, (X i).descFactorial (cnt y i)) * ((∑ i, X i) - M) := by
      intro y
      have h1 : ∀ a, ∏ i, (X i).descFactorial (cnt (Fin.cons a y : Fin (M+1) → Fin d) i) =
          (X a - cnt y a) * ∏ i, (X i).descFactorial (cnt y i) := by
        intro a
        have : ∀ i, (X i).descFactorial (cnt (Fin.cons a y : Fin (M+1) → Fin d) i) =
            (if a = i then X a - cnt y a else 1) * (X i).descFactorial (cnt y i) := by
          intro i
          rw [cnt_cons]
          split_ifs with h
          · subst h; rw [Nat.descFactorial_succ]
          · simp
        simp_rw [this, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, if_true]
      simp_rw [h1, ← Finset.sum_mul]
      rw [mul_comm]
      by_cases hP : ∏ i, (X i).descFactorial (cnt y i) = 0
      · simp [hP]
      · congr 1
        have hle : ∀ i, cnt y i ≤ X i := by
          intro i
          by_contra h
          apply hP
          exact Finset.prod_eq_zero (Finset.mem_univ i)
            (Nat.descFactorial_eq_zero_iff_lt.2 (lt_of_not_ge h))
        have hs := sum_cnt y
        conv_rhs => rw [← hs]
        exact (Nat.sub_eq_of_eq_add (by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => (Nat.sub_add_cancel (hle i)).symm)).symm
    simp_rw [key, ← Finset.sum_mul, sum_prod_descFactorial X M, Nat.descFactorial_succ]
    ring
lemma card_fiber {d N : ℕ} (c : Fin d → ℕ) (hc : ∑ i, c i = N) :
    (Finset.univ.filter fun u : Word d N => cnt u = c).card * ∏ i, (c i)! = N ! := by
  have h := sum_prod_descFactorial c N
  rw [hc, Nat.descFactorial_self] at h
  rw [← h, Finset.card_eq_sum_ones, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · subst hu; simp [Nat.descFactorial_self]
  · symm
    have : ∃ i, c i < cnt u i := by
      by_contra hno
      push Not at hno
      apply hu
      have hs : ∑ i, cnt u i = ∑ i, c i := by rw [sum_cnt, hc]
      funext i
      exact le_antisymm (hno i) (by
        by_contra hlt; push Not at hlt
        have := Finset.sum_lt_sum (fun j _ => hno j) ⟨i, Finset.mem_univ _, hlt⟩
        omega)
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.descFactorial_eq_zero_iff_lt.2 hi)
lemma prod_word_eq {d N : ℕ} (f : Fin d → ℝ) (u : Word d N) :
    ∏ j, f (u j) = ∏ i, f i ^ cnt u i := by
  rw [← Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.univ) (g := u)
    (fun _ _ => Finset.mem_univ _) f]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_const]; rfl
lemma countLaw_singleton {d : ℕ} (M : ℝ) (p : Law d) (c : Fin d → ℕ) :
    countLaw M p {c} = ∏ i, poissonMeasure (Real.toNNReal (M * p.val i)) {c i} := by
  rw [countLaw, Measure.pi_singleton]
lemma pwl_singleton {d : ℕ} (M : ℝ) (p : Law d) (w : PoissonWord d) :
    poissonWordLaw M p {w} = poissonMeasure (Real.toNNReal M) {w.1} *
      ENNReal.ofReal (∏ j, p.val (w.2 j)) := by
  rw [poissonWordLaw, Measure.sum_smul_dirac_singleton]
theorem pwl_factor {d : ℕ} (M : ℝ) (hM : 0 ≤ M) (p : Law d) (w : PoissonWord d) :
    poissonWordLaw M p {w} = countLaw M p {wordCounts w} *
      ((∏ i, ((wordCounts w i)! : ℝ≥0∞)) / ((w.1)! : ℝ≥0∞)) := by
  obtain ⟨N, u⟩ := w
  rw [pwl_singleton, countLaw_singleton, wordCounts_eq]
  simp only
  set c := cnt u
  have hsum : ∑ i, c i = N := sum_cnt u
  simp_rw [poissonMeasure_singleton]
  have hMp : ∀ i, ((Real.toNNReal (M * p.val i) : ℝ≥0) : ℝ) = M * p.val i := fun i =>
    Real.coe_toNNReal _ (mul_nonneg hM (p.2.1 i))
  have hM' : ((Real.toNNReal M : ℝ≥0) : ℝ) = M := Real.coe_toNNReal _ hM
  simp_rw [hMp, hM']
  have hcast : (∏ i, ((c i)! : ℝ≥0∞)) / ((N)! : ℝ≥0∞) =
      ENNReal.ofReal ((∏ i, ((c i)! : ℝ)) / (N ! : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_prod_of_nonneg
      (fun i _ => by positivity)]
    simp
  rw [hcast, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by
      have := p.2.1 i; positivity),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => by have := p.2.1 i; positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [prod_word_eq]
  have hexp : ∏ i, Real.exp (-(M * p.val i)) = Real.exp (-M) := by
    rw [← Real.exp_sum]; congr 1
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, p.2.2, mul_one]
  have hpow : ∏ i, (M * p.val i) ^ c i = M ^ N * ∏ i, p.val i ^ c i := by
    simp_rw [mul_pow]; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  have hfac : ∀ i, ((c i)! : ℝ) ≠ 0 := fun i => by positivity
  have hN : (N ! : ℝ) ≠ 0 := by positivity
  calc Real.exp (-M) * M ^ N / (N ! : ℝ) * ∏ i, p.val i ^ c i
      = (Real.exp (-M) * (M ^ N * ∏ i, p.val i ^ c i)) *
          ((∏ i, ((c i)! : ℝ))⁻¹ * ((∏ i, ((c i)! : ℝ)) / (N ! : ℝ))) := by
        have : (∏ i, ((c i)! : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hfac i
        field_simp
    _ = _ := by
        rw [← hexp, ← hpow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
          ← mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
theorem fiber_weight_sum {d : ℕ} (c : Fin d → ℕ) :
    ∑ u ∈ (Finset.univ.filter fun u : Word d (∑ i, c i) => cnt u = c),
      (∏ i, ((c i)! : ℝ≥0∞)) / (((∑ i, c i))! : ℝ≥0∞) = 1 := by
  rw [Finset.sum_const, nsmul_eq_mul]
  have h := card_fiber (N := ∑ i, c i) c rfl
  rw [← mul_div_assoc, ENNReal.div_eq_one_iff (by positivity) (by simp)]
  exact_mod_cast h
lemma meas_wordCounts {d : ℕ} : Measurable (wordCounts (d := d)) := fun _ _ => pw_meas _
theorem map_wordCounts {d : ℕ} (M : ℝ) (hM : 0 ≤ M) (p : Law d) :
    Measure.map wordCounts (poissonWordLaw M p) = countLaw M p := by
  rw [Measure.ext_iff_singleton]
  intro c
  rw [Measure.map_apply meas_wordCounts (measurableSet_singleton c),
    ← lintegral_indicator_one (pw_meas _), pwl_lintegral]
  rw [tsum_eq_single (∑ i, c i)]
  · have : ∀ u : Word d (∑ i, c i), poissonMeasure (Real.toNNReal M) {∑ i, c i} *
        ENNReal.ofReal (∏ j, p.val (u j)) *
        (wordCounts ⁻¹' {c}).indicator 1 (⟨∑ i, c i, u⟩ : PoissonWord d) =
        if cnt u = c then countLaw M p {c} *
          ((∏ i, ((c i)! : ℝ≥0∞)) / (((∑ i, c i))! : ℝ≥0∞)) else 0 := by
      intro u
      have h1 := pwl_factor M hM p ⟨∑ i, c i, u⟩
      rw [pwl_singleton] at h1
      by_cases hu : cnt u = c
      · rw [if_pos hu, Set.indicator_of_mem (by simpa [wordCounts_eq] using hu), Pi.one_apply,
          mul_one, h1, wordCounts_eq]
        simp only [hu]
      · rw [if_neg hu, Set.indicator_of_notMem (by simpa [wordCounts_eq] using hu), mul_zero]
    simp_rw [this]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 := fiber_weight_sum c
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    calc _ = countLaw M p {c} * (↑(Finset.univ.filter fun u : Word d (∑ i, c i) => cnt u = c).card *
          ((∏ i, ((c i)! : ℝ≥0∞)) / (((∑ i, c i))! : ℝ≥0∞))) := by ring
      _ = _ := by rw [h2, mul_one]
  · intro N hN
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [Set.indicator_of_notMem, mul_zero]
    intro hu
    simp only [Set.mem_preimage, Set.mem_singleton_iff, wordCounts_eq] at hu
    apply hN
    rw [← hu, sum_cnt]
theorem countLaw_lintegral {d : ℕ} (M : ℝ) (hM : 0 ≤ M) (p : Law d) (h : (Fin d → ℕ) → ℝ≥0∞) :
    ∫⁻ c, h c ∂countLaw M p =
      ∑' N, ∑ u : Word d N, poissonMeasure (Real.toNNReal M) {N} *
        ENNReal.ofReal (∏ j, p.val (u j)) * h (cnt u) := by
  rw [← map_wordCounts M hM p, lintegral_map (measurable_of_countable h) meas_wordCounts,
    pwl_lintegral]
  rfl
end POIS
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace POIS
open WangRenyiEntropy.Noninteger
noncomputable def splitVal {d N : ℕ} (f : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) (w : Word d N)
    (ab : ℕ × ℕ) : ℝ :=
  if h : ab.1 + ab.2 ≤ N then
    f (cnt (fun j : Fin ab.1 => w (Fin.castLE h (Fin.castAdd ab.2 j))),
       cnt (fun j : Fin ab.2 => w (Fin.castLE h (Fin.natAdd ab.1 j))))
  else 0
noncomputable def PP (r : ℝ≥0) (ab : ℕ × ℕ) : ℝ≥0∞ :=
  poissonMeasure r {ab.1} * poissonMeasure r {ab.2}
lemma PP_tsum (r : ℝ≥0) : ∑' ab, PP r ab = 1 := by
  unfold PP
  rw [ENNReal.tsum_prod (f := fun a b => poissonMeasure r {a} * poissonMeasure r {b})]
  simp_rw [ENNReal.tsum_mul_left, poi_tsum, mul_one, poi_tsum]
noncomputable def splitMeas {d N : ℕ} (r : ℝ≥0) (f : (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (w : Word d N) : Measure ℝ :=
  Measure.sum fun ab : ℕ × ℕ => PP r ab • Measure.dirac (splitVal f w ab)
lemma splitMeas_apply {d N : ℕ} (r : ℝ≥0) (f : (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (w : Word d N) (S : Set ℝ) (hS : MeasurableSet S) :
    splitMeas r f w S = ∑' ab, PP r ab * S.indicator 1 (splitVal f w ab) := by
  rw [splitMeas, Measure.sum_apply _ hS]
  congr 1; ext ab
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
instance splitMeas_prob {d N : ℕ} (r : ℝ≥0) (f : (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (w : Word d N) : IsProbabilityMeasure (splitMeas r f w) := by
  constructor
  rw [splitMeas_apply r f w _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  exact PP_tsum r
lemma omega_append {d a b : ℕ} (p : Law d) (u1 : Word d a) (u2 : Word d b) :
    ENNReal.ofReal (∏ j, p.val (Fin.append u1 u2 j)) =
      ENNReal.ofReal (∏ j, p.val (u1 j)) * ENNReal.ofReal (∏ j, p.val (u2 j)) := by
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => p.2.1 _)]
noncomputable def Tab {d : ℕ} (p : Law d) (G : (Fin d → ℕ) × (Fin d → ℕ) → ℝ≥0∞) (a b : ℕ) : ℝ≥0∞ :=
  ∑ u1 : Word d a, ∑ u2 : Word d b, ENNReal.ofReal (∏ j, p.val (u1 j)) *
    ENNReal.ofReal (∏ j, p.val (u2 j)) * G (cnt u1, cnt u2)
lemma Tab_le_one {d : ℕ} (p : Law d) (G : (Fin d → ℕ) × (Fin d → ℕ) → ℝ≥0∞) (hG : ∀ x, G x ≤ 1)
    (a b : ℕ) : Tab p G a b ≤ 1 := by
  unfold Tab
  calc _ ≤ ∑ u1 : Word d a, ∑ u2 : Word d b, ENNReal.ofReal (∏ j, p.val (u1 j)) *
      ENNReal.ofReal (∏ j, p.val (u2 j)) := by
        refine Finset.sum_le_sum fun u1 _ => Finset.sum_le_sum fun u2 _ => ?_
        exact mul_le_of_le_one_right bot_le (hG _)
    _ = 1 := by simp_rw [← Finset.mul_sum, sum_word_prod, mul_one]; exact sum_word_prod p
lemma split_sum {d N a b : ℕ} (h : a + b ≤ N) (p : Law d) (f : (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (S : Set ℝ) :
    ∑ w : Word d N, ENNReal.ofReal (∏ j, p.val (w j)) * S.indicator 1 (splitVal f w (a, b)) =
      Tab p (fun x => S.indicator 1 (f x)) a b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have e : ∀ w : Word d (a + b + k), splitVal f w (a, b) =
      (fun u' : Word d (a + b) => f (cnt (fun j : Fin a => u' (Fin.castAdd b j)),
        cnt (fun j : Fin b => u' (Fin.natAdd a j)))) (fun j => w (Fin.castAdd k j)) := by
    intro w
    exact dif_pos h
  simp_rw [e]
  rw [sum_split p (fun u' : Word d (a + b) => S.indicator 1 (f (cnt (fun j : Fin a =>
      u' (Fin.castAdd b j)), cnt (fun j : Fin b => u' (Fin.natAdd a j)))))]
  rw [← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type]
  unfold Tab
  refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
  simp only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right]
  rw [omega_append]
lemma sum_PP_eq_lintegral (r : ℝ≥0) (F : ℕ × ℕ → ℝ≥0∞) :
    ∑' ab, PP r ab * F ab = ∫⁻ ab, F ab ∂((poissonMeasure r).prod (poissonMeasure r)) := by
  rw [lintegral_countable']
  congr 1; ext ab
  rw [mul_comm, PP, ← Measure.prod_prod, Set.singleton_prod_singleton]
lemma tail_PP (n : ℝ) (hn : 0 ≤ n) (N : ℕ) :
    ∑' ab, PP (Real.toNNReal n) ab * (if N < ab.1 + ab.2 then 1 else 0) =
      poissonMeasure (Real.toNNReal (2 * n)) {k | N < k} := by
  rw [sum_PP_eq_lintegral]
  have h2 : Real.toNNReal (2 * n) = Real.toNNReal n + Real.toNNReal n := by
    rw [two_mul, Real.toNNReal_add hn hn]
  rw [h2, ← poissonMeasure_conv_poissonMeasure, Measure.conv,
    Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet,
    ← lintegral_indicator_one (Set.to_countable _).measurableSet]
  congr 1; ext ab
  by_cases h : N < ab.1 + ab.2 <;> simp [h, Set.indicator]
end POIS
open WangRenyiEntropy.Noninteger POIS
theorem solution (d : ℕ) (n : ℝ) (hn : 0 ≤ n) (N : ℕ)
    (f : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) :
    ∃ A : Estimator (Word d N), ∀ (p : Law d) (target ε : ℝ),
      (twoBatchLaw n p) {xy | |f xy - target| ≤ ε} ≤
        successProbability (multinomialLaw N p) A target ε +
          poissonMeasure (Real.toNNReal (2 * n)) {k | N < k} := by
  set r := Real.toNNReal n
  refine ⟨fun w => ⟨splitMeas r f w, inferInstance⟩, fun p t ε => ?_⟩
  set S : Set ℝ := {z | |z - t| ≤ ε}
  have hS : MeasurableSet S := (isClosed_le (by fun_prop) continuous_const).measurableSet
  set G : (Fin d → ℕ) × (Fin d → ℕ) → ℝ≥0∞ := fun x => S.indicator 1 (f x)
  have hG : ∀ x, G x ≤ 1 := fun x => by
    simp only [G, Set.indicator]; split_ifs <;> simp
  have hTB : (twoBatchLaw n p) {xy | |f xy - t| ≤ ε} = ∑' ab, PP r ab * Tab p G ab.1 ab.2 := by
    rw [← lintegral_indicator_one (Set.to_countable _).measurableSet, twoBatchLaw,
      lintegral_prod _ (measurable_of_countable _).aemeasurable]
    have hind : ∀ x y, ({xy | |f xy - t| ≤ ε} : Set ((Fin d → ℕ) × (Fin d → ℕ))).indicator 1 (x, y)
        = G (x, y) := by
      intro x y; simp [G, S, Set.indicator]
    simp_rw [hind]
    simp_rw [countLaw_lintegral n hn p]
    simp only [PP]
    rw [ENNReal.tsum_prod (f := fun a b => poissonMeasure r {a} * poissonMeasure r {b} *
      Tab p G a b)]
    congr 1; ext a
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    congr 1; ext b
    simp only [Tab]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u1 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u2 _ => ?_
    ring
  have hMul : successProbability (multinomialLaw N p) (fun w => ⟨splitMeas r f w, inferInstance⟩) t ε
      = ∑' ab, PP r ab * ∑ w : Word d N, ENNReal.ofReal (∏ j, p.val (w j)) *
          S.indicator 1 (splitVal f w ab) := by
    unfold successProbability
    rw [mult_lintegral]
    change ∑ w : Word d N, ENNReal.ofReal (∏ j, p.val (w j)) * splitMeas r f w S = _
    simp_rw [splitMeas_apply r f _ S hS, ← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    congr 1; ext ab
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [hTB, hMul, ← tail_PP n hn N, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ab => ?_
  by_cases h : ab.1 + ab.2 ≤ N
  · rw [if_neg (by omega), mul_zero, add_zero]
    have := split_sum (a := ab.1) (b := ab.2) h p f S
    rw [this]
  · rw [if_pos (by omega), mul_one]
    calc PP r ab * Tab p G ab.1 ab.2 ≤ PP r ab * 1 := by gcongr; exact Tab_le_one p G hG _ _
      _ ≤ _ := by rw [mul_one]; exact le_add_self
