-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.two_prior_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:32:12.717997+00:00
-- url     : https://prove2.me/submissions/efbd2ca8-4153-48c2-ac84-277a61eeb4cd

import Definitions.hex_cf.hex_e8.Def_WangRenyiEntropy_Noninteger_SamplingExperiment
import Mathlib
import Definitions.hex_53.hex_56.Def_WangRenyiEntropy_Noninteger_Estimator
import Definitions.hex_35.hex_97.Def_WangRenyiEntropy_Noninteger_HardInstance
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
open scoped ENNReal NNReal BigOperators Nat
namespace TPAux
open WangRenyiEntropy.Noninteger POIS
noncomputable def kap {d : ℕ} (w : PoissonWord d) : ℝ≥0∞ :=
  (∏ i, ((wordCounts w i)! : ℝ≥0∞)) / ((w.1)! : ℝ≥0∞)
lemma kap_ne_top {d : ℕ} (w : PoissonWord d) : kap w ≠ ⊤ := by
  unfold kap
  apply ENNReal.div_ne_top
  · exact ENNReal.prod_ne_top (fun i _ => by simp)
  · simp [Nat.factorial_ne_zero]
lemma tsum_count_le {d : ℕ} (f : (Fin d → ℕ) → ℝ≥0∞) :
    ∑' w : PoissonWord d, kap w * f (wordCounts w) ≤ ∑' c, f c := by
  rw [ENNReal.tsum_sigma']
  have hN : ∀ N : ℕ, ∑' u : Word d N, kap ⟨N, u⟩ * f (wordCounts ⟨N, u⟩) =
      ∑' c, ((Finset.univ.image (cnt (d := d) (N := N)) : Finset (Fin d → ℕ)) : Set _).indicator f c := by
    intro N
    rw [tsum_fintype, ← sum_eq_tsum_indicator]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image cnt)
      (g := cnt) (fun u _ => Finset.mem_image_of_mem _ (Finset.mem_univ u))]
    apply Finset.sum_congr rfl
    intro c hc
    obtain ⟨u0, -, rfl⟩ := Finset.mem_image.1 hc
    have hsum : ∑ i, cnt u0 i = N := sum_cnt u0
    set c := cnt u0 with hcdef
    clear_value c
    subst hsum
    have : ∀ u ∈ Finset.univ.filter (fun u : Word d (∑ i, c i) => cnt u = c),
        kap (⟨∑ i, c i, u⟩ : PoissonWord d) * f (wordCounts ⟨∑ i, c i, u⟩) =
        (∏ i, ((c i)! : ℝ≥0∞)) / (((∑ i, c i))! : ℝ≥0∞) * f c := by
      intro u hu
      have hu' : cnt u = c := (Finset.mem_filter.1 hu).2
      simp only [kap, wordCounts_eq, hu']
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, fiber_weight_sum, one_mul]
  simp_rw [hN]
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro c
  rw [tsum_eq_single (∑ i, c i)]
  · exact Set.indicator_le_self _ _ _
  · intro N hN'
    rw [Set.indicator_of_notMem]
    intro hc
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
    exact hN' (sum_cnt u).symm
lemma pw_lint {d : ℕ} (M : ℝ) (p : Law d) (f : PoissonWord d → ℝ≥0∞) :
    ∫⁻ w, f w ∂poissonWordLaw M p = ∑' w, poissonWordLaw M p {w} * f w := by
  rw [pwl_lintegral, ENNReal.tsum_sigma']
  congr 1; ext N
  rw [tsum_fintype]
  congr 1; ext u
  rw [pwl_singleton]
lemma pw_total {d : ℕ} (M : ℝ) (p : Law d) : ∑' w, poissonWordLaw M p {w} = 1 := by
  have h := pwl_lintegral M p (fun _ => 1)
  rw [pw_lint] at h
  simp only [mul_one] at h
  rw [h]
  simp_rw [← Finset.mul_sum, sum_word_prod, mul_one]
  exact poi_tsum _
lemma meas_mass {Θ : Type} [MeasurableSpace Θ] {d : ℕ} (M : ℝ) (P : Θ → Law d)
    (hP : ∀ i, Measurable fun θ => (P θ).val i) (w : PoissonWord d) :
    Measurable fun θ => poissonWordLaw M (P θ) {w} := by
  simp_rw [pwl_singleton]
  exact measurable_const.mul (ENNReal.measurable_ofReal.comp
    (Finset.measurable_prod _ fun j _ => hP _))
lemma meas_entropy {Θ : Type} [MeasurableSpace Θ] {d : ℕ} (α : ℝ) (P : Θ → Law d)
    (hP : ∀ i, Measurable fun θ => (P θ).val i) :
    Measurable fun θ => entropy α (P θ) := by
  unfold entropy QAlgorithms.Papers.Independent.Advance50.P23.classicalRenyi
    QAlgorithms.Papers.Independent.Advance50.P23.hayashiShannon
  split_ifs
  · exact (Finset.measurable_sum _ fun a _ => (hP a).mul (Real.measurable_log.comp (hP a))).neg
  · apply Measurable.div_const
    apply Real.measurable_log.comp
    apply Finset.measurable_sum
    intro a _
    exact Measurable.ite (measurableSet_eq_fun (hP a) measurable_const) measurable_const
      ((hP a).pow_const α)
lemma sub_le_ofReal_abs (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    a - b ≤ ENNReal.ofReal |a.toReal - b.toReal| := by
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
    ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)
end TPAux
open WangRenyiEntropy.Noninteger TPAux POIS
theorem solution {Θ : Type} [MeasurableSpace Θ] (α : ℝ) (d : ℕ)
    (M ε h₀ h₁ : ℝ) (hM : 0 ≤ M)
    (π₀ π₁ : Measure Θ) [IsProbabilityMeasure π₀] [IsProbabilityMeasure π₁]
    (P : Θ → Law d) (hP : ∀ i, Measurable fun θ => (P θ).val i)
    (hsep : 4 * ε < |h₀ - h₁|)
    (hconc₀ : π₀ {θ | ε < |entropy α (P θ) - h₀|} ≤ 1 / 100)
    (hconc₁ : π₁ {θ | ε < |entropy α (P θ) - h₁|} ≤ 1 / 100)
    (htv : ∑' c : Fin d → ℕ, ENNReal.ofReal |(∫⁻ θ, countLaw M (P θ) {c} ∂π₀).toReal -
        (∫⁻ θ, countLaw M (P θ) {c} ∂π₁).toReal| ≤ 1 / 10) :
    ∀ A : Estimator (PoissonWord d), ∃ θ : Θ,
      successProbability (poissonWordLaw M (P θ)) A (entropy α (P θ)) ε < (3 / 5 : ℝ≥0∞) := by
  intro A
  by_contra hcon
  push Not at hcon
  let F : ℝ → Set ℝ := fun h => {z | |z - h| ≤ 2 * ε}
  have hFm : ∀ h, MeasurableSet (F h) := fun h =>
    measurableSet_le ((measurable_id.sub measurable_const).abs) measurable_const
  have hdisj : Disjoint (F h₀) (F h₁) := by
    rw [Set.disjoint_left]
    intro z hz0 hz1
    simp only [F, Set.mem_ofPred_eq] at hz0 hz1
    have : |h₀ - h₁| ≤ |z - h₀| + |z - h₁| := by
      calc |h₀ - h₁| = |(z - h₁) - (z - h₀)| := by ring_nf
        _ ≤ |z - h₁| + |z - h₀| := abs_sub _ _
        _ = _ := add_comm _ _
    linarith
  let W : Measure Θ → PoissonWord d → ℝ≥0∞ := fun π w => ∫⁻ θ, poissonWordLaw M (P θ) {w} ∂π
  let Q : Measure Θ → (Fin d → ℕ) → ℝ≥0∞ := fun π c => ∫⁻ θ, countLaw M (P θ) {c} ∂π
  have hWQ : ∀ π w, W π w = Q π (wordCounts w) * kap w := by
    intro π w
    simp only [W, Q]
    simp_rw [pwl_factor M hM]
    exact lintegral_mul_const' _ _ (kap_ne_top w)
  have hint : ∀ (π : Measure Θ) [IsProbabilityMeasure π] (h : ℝ),
      π {θ | ε < |entropy α (P θ) - h|} ≤ 1 / 100 →
      (3 / 5 : ℝ≥0∞) * (1 - 1 / 100) ≤ ∑' w, W π w * (A w : Measure ℝ) (F h) := by
    intro π _ h hc
    have hG : MeasurableSet {θ | ε < |entropy α (P θ) - h|} :=
      measurableSet_lt measurable_const (((meas_entropy α P hP).sub measurable_const).abs)
    have hGc : (1 : ℝ≥0∞) - 1 / 100 ≤ π {θ | ε < |entropy α (P θ) - h|}ᶜ := by
      rw [prob_compl_eq_one_sub hG]
      exact tsub_le_tsub_left hc 1
    have hpt : ∀ θ, {θ | ε < |entropy α (P θ) - h|}ᶜ.indicator (fun _ => (3 / 5 : ℝ≥0∞)) θ ≤
        ∑' w, poissonWordLaw M (P θ) {w} * (A w : Measure ℝ) (F h) := by
      intro θ
      by_cases hθ : θ ∈ {θ | ε < |entropy α (P θ) - h|}ᶜ
      · rw [Set.indicator_of_mem hθ, ← pw_lint]
        refine le_trans (hcon θ) (lintegral_mono fun w => measure_mono ?_)
        intro z hz
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hθ
        simp only [Set.mem_ofPred_eq, F] at hz ⊢
        calc |z - h| = |(z - entropy α (P θ)) + (entropy α (P θ) - h)| := by ring_nf
          _ ≤ |z - entropy α (P θ)| + |entropy α (P θ) - h| := abs_add_le _ _
          _ ≤ 2 * ε := by linarith
      · rw [Set.indicator_of_notMem hθ]; exact bot_le
    calc (3 / 5 : ℝ≥0∞) * (1 - 1 / 100)
        ≤ (3 / 5 : ℝ≥0∞) * π {θ | ε < |entropy α (P θ) - h|}ᶜ := by gcongr
      _ = ∫⁻ θ, {θ | ε < |entropy α (P θ) - h|}ᶜ.indicator (fun _ => (3 / 5 : ℝ≥0∞)) θ ∂π := by
          rw [lintegral_indicator_const hG.compl]
      _ ≤ ∫⁻ θ, ∑' w, poissonWordLaw M (P θ) {w} * (A w : Measure ℝ) (F h) ∂π :=
          lintegral_mono hpt
      _ = ∑' w, W π w * (A w : Measure ℝ) (F h) := by
          rw [lintegral_tsum (fun w => ((meas_mass M P hP w).mul_const _).aemeasurable)]
          congr 1; ext w
          exact lintegral_mul_const _ (meas_mass M P hP w)
  have hW1 : ∑' w, W π₁ w = 1 := by
    simp only [W]
    rw [← lintegral_tsum (fun w => (meas_mass M P hP w).aemeasurable)]
    simp_rw [pw_total]
    simp
  have hQfin : ∀ π [IsProbabilityMeasure π] c, Q π c ≠ ⊤ := by
    intro π _ c
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc Q π c ≤ ∫⁻ _, 1 ∂π := lintegral_mono fun θ => by
          haveI : IsProbabilityMeasure (countLaw M (P θ)) := by unfold countLaw; infer_instance
          exact prob_le_one
      _ = 1 := by simp
  have hdiff : ∑' w, (W π₀ w - W π₁ w) ≤ 1 / 10 := by
    calc ∑' w, (W π₀ w - W π₁ w)
        = ∑' w, kap w * (Q π₀ (wordCounts w) - Q π₁ (wordCounts w)) := by
          congr 1; ext w
          rw [hWQ, hWQ, ← ENNReal.sub_mul (fun _ _ => kap_ne_top w), mul_comm]
      _ ≤ ∑' c, (Q π₀ c - Q π₁ c) := tsum_count_le (fun c => Q π₀ c - Q π₁ c)
      _ ≤ ∑' c, ENNReal.ofReal |(Q π₀ c).toReal - (Q π₁ c).toReal| :=
          ENNReal.tsum_le_tsum fun c => sub_le_ofReal_abs _ _ (hQfin _ c) (hQfin _ c)
      _ ≤ 1 / 10 := htv
  have hup : ∑' w, (W π₀ w * (A w : Measure ℝ) (F h₀) + W π₁ w * (A w : Measure ℝ) (F h₁)) ≤
      1 + 1 / 10 := by
    calc ∑' w, (W π₀ w * (A w : Measure ℝ) (F h₀) + W π₁ w * (A w : Measure ℝ) (F h₁))
        ≤ ∑' w, (W π₁ w + (W π₀ w - W π₁ w)) := by
          apply ENNReal.tsum_le_tsum
          intro w
          have h01 : (A w : Measure ℝ) (F h₀) + (A w : Measure ℝ) (F h₁) ≤ 1 := by
            rw [← measure_union hdisj (hFm h₁)]; exact prob_le_one
          have ha0 : (A w : Measure ℝ) (F h₀) ≤ 1 := prob_le_one
          calc W π₀ w * (A w : Measure ℝ) (F h₀) + W π₁ w * (A w : Measure ℝ) (F h₁)
              ≤ (W π₁ w + (W π₀ w - W π₁ w)) * (A w : Measure ℝ) (F h₀) +
                  W π₁ w * (A w : Measure ℝ) (F h₁) := by
                gcongr; exact le_add_tsub
            _ = W π₁ w * ((A w : Measure ℝ) (F h₀) + (A w : Measure ℝ) (F h₁)) +
                  (W π₀ w - W π₁ w) * (A w : Measure ℝ) (F h₀) := by ring
            _ ≤ W π₁ w * 1 + (W π₀ w - W π₁ w) * 1 := by gcongr
            _ = _ := by simp
      _ = ∑' w, W π₁ w + ∑' w, (W π₀ w - W π₁ w) := ENNReal.tsum_add
      _ ≤ 1 + 1 / 10 := by rw [hW1]; gcongr
  have hlow := add_le_add (hint π₀ h₀ hconc₀) (hint π₁ h₁ hconc₁)
  rw [← ENNReal.tsum_add] at hlow
  have := le_trans hlow hup
  have hnum : (1 : ℝ≥0∞) + 1 / 10 < 3 / 5 * (1 - 1 / 100) + 3 / 5 * (1 - 1 / 100) := by
    rw [← ENNReal.toReal_lt_toReal (by simp) (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])]
    rw [ENNReal.toReal_add (by simp) (by simp [ENNReal.div_eq_top]),
      ENNReal.toReal_add (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])
        (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top]),
      ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (by simp [ENNReal.div_le_iff]) (by simp)]
    simp [ENNReal.toReal_div]
    norm_num
  exact absurd this (not_le.2 hnum)
