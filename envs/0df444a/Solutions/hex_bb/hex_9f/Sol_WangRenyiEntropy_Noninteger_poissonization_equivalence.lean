-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.poissonization_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:35:51.440054+00:00
-- url     : https://prove2.me/submissions/961ad421-a93f-4d4a-8520-8bb4301df166

import Mathlib
import Definitions.hex_cf.hex_e8.Def_WangRenyiEntropy_Noninteger_SamplingExperiment
import Theorems.hex_5d.hex_31.Thm_WangRenyiEntropy_Noninteger_prefix_reduction
import Theorems.hex_9f.hex_7e.Thm_WangRenyiEntropy_Noninteger_poisson_inequalities
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace FACT
noncomputable def cnt (z : Fin 60 → ℝ) (j : Fin 60) : ℕ := (Finset.univ.filter (fun i => z i ≤ z j)).card
noncomputable def term (z : Fin 60 → ℝ) (j : Fin 60) : ℝ :=
  if 60 < 2 * cnt z j then z j else Finset.univ.sup' Finset.univ_nonempty z
noncomputable def med (z : Fin 60 → ℝ) : ℝ :=
  - Finset.univ.sup' Finset.univ_nonempty (fun j => - term z j)
lemma measurable_cnt (j : Fin 60) : Measurable (fun z => cnt z j) := by
  have : (fun z : Fin 60 → ℝ => cnt z j) = fun z => ∑ i, if z i ≤ z j then 1 else 0 := by
    funext z; unfold cnt; rw [Finset.card_filter]
  rw [this]
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))
    measurable_const measurable_const
lemma measurable_term (j : Fin 60) : Measurable (fun z => term z j) := by
  unfold term
  refine Measurable.ite ?_ (measurable_pi_apply j) ?_
  · have : {z : Fin 60 → ℝ | 60 < 2 * cnt z j} = (fun z => cnt z j) ⁻¹' {k | 60 < 2 * k} := rfl
    rw [this]; exact measurable_cnt j (MeasurableSet.of_discrete)
  · have h := Finset.measurable_sup' (δ := Fin 60 → ℝ) (α := ℝ) Finset.univ_nonempty
      (f := fun i (z : Fin 60 → ℝ) => z i) (fun i _ => measurable_pi_apply i)
    convert h using 1
    funext z; rw [Finset.sup'_apply]
lemma measurable_med : Measurable med := by
  have h := Finset.measurable_sup' (δ := Fin 60 → ℝ) (α := ℝ) Finset.univ_nonempty
      (f := fun j (z : Fin 60 → ℝ) => - term z j) (fun j _ => (measurable_term j).neg)
  have : med = fun z => - (Finset.univ.sup' Finset.univ_nonempty
      (fun j (z : Fin 60 → ℝ) => - term z j)) z := by
    funext z; unfold med; rw [Finset.sup'_apply]
  rw [this]; exact h.neg
lemma med_mem (z : Fin 60 → ℝ) (a b : ℝ)
    (h : 30 < (Finset.univ.filter (fun i => z i ∈ Set.Icc a b)).card) :
    med z ∈ Set.Icc a b := by
  set J := Finset.univ.filter (fun i => z i ∈ Set.Icc a b) with hJ
  have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j0, hj0J, hmax⟩ := J.exists_max_image z hJne
  have hj0 : z j0 ∈ Set.Icc a b := (Finset.mem_filter.mp hj0J).2
  have hcnt0 : J.card ≤ cnt z j0 := by
    unfold cnt
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmax i hi
  have hterm0 : term z j0 = z j0 := by
    unfold term; rw [if_pos (by omega)]
  constructor
  · unfold med
    rw [le_neg]
    apply Finset.sup'_le
    intro j _
    rw [neg_le_neg_iff]
    unfold term
    split_ifs with hc
    · by_contra hlt
      push Not at hlt
      have hdisj : Disjoint (Finset.univ.filter (fun i => z i ≤ z j)) J := by
        rw [Finset.disjoint_left]
        intro i hi hiJ
        have h1 := (Finset.mem_filter.mp hi).2
        have h2 := (Finset.mem_filter.mp hiJ).2
        exact absurd (lt_of_le_of_lt h1 hlt) (not_lt.mpr h2.1)
      have := Finset.card_union_of_disjoint hdisj
      have hle := Finset.card_le_univ ((Finset.univ.filter (fun i => z i ≤ z j)) ∪ J)
      simp only [Fintype.card_fin] at hle
      unfold cnt at hc
      omega
    · exact le_trans hj0.1 (Finset.le_sup' z (Finset.mem_univ j0))
  · unfold med
    rw [neg_le]
    calc -b ≤ - term z j0 := by rw [hterm0]; linarith [hj0.2]
      _ ≤ _ := Finset.le_sup' (fun j => - term z j) (Finset.mem_univ j0)
end FACT
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace FACT
open WangRenyiEntropy.Noninteger
lemma pw_meas {d : ℕ} (s : Set (PoissonWord d)) : MeasurableSet s := by
  have h : ∀ a, MeasurableSet[MeasurableSpace.map (Sigma.mk a) inferInstance] s :=
    fun a => (Set.to_countable (Sigma.mk a ⁻¹' s)).measurableSet
  exact MeasurableSpace.measurableSet_iInf.2 h
instance fact_pw_msc {d : ℕ} : MeasurableSingletonClass (PoissonWord d) := ⟨fun _ => pw_meas _⟩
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
end FACT
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace FACT
open WangRenyiEntropy.Noninteger
def blk {d n : ℕ} (w : Word d (60 * n)) (i : Fin 60) : Word d n :=
  fun j => w (finProdFinEquiv (i, j))
def blkEquiv (d n : ℕ) : Word d (60 * n) ≃ (Fin 60 → Word d n) where
  toFun := blk
  invFun b := fun x => b (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
  left_inv w := by
    funext x
    show w (finProdFinEquiv ((finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2)) = w x
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv b := by funext i j; simp [blk]
noncomputable def ampEst {d n : ℕ} (A : Estimator (Word d n)) : Estimator (Word d (60 * n)) :=
  fun w => ⟨(Measure.pi (fun i => (A (blk w i) : Measure ℝ))).map med,
    Measure.isProbabilityMeasure_map measurable_med.aemeasurable⟩
def ms {d k : ℕ} (p : Law d) (u : Word d k) : ℝ := ∏ j, p.val (u j)
lemma ms_nonneg {d k : ℕ} (p : Law d) (u : Word d k) : 0 ≤ ms p u :=
  Finset.prod_nonneg fun j _ => p.2.1 _
lemma sum_ms {d k : ℕ} (p : Law d) : ∑ u : Word d k, ms p u = 1 := by
  unfold ms; rw [← Fintype.sum_pow (fun i => p.val i) k, p.2.2, one_pow]
lemma ms_blk {d n : ℕ} (p : Law d) (w : Word d (60 * n)) :
    ms p w = ∏ i, ms p (blk w i) := by
  unfold ms blk
  rw [← Fintype.prod_prod_type' (f := fun i j => p.val (w (finProdFinEquiv (i, j))))]
  exact (Fintype.prod_equiv finProdFinEquiv _ _ (fun x => rfl)).symm
lemma sum_prod_blk {d n : ℕ} (p : Law d) (h : Word d n → ℝ) :
    ∑ w : Word d (60 * n), ms p w * ∏ i, h (blk w i) = (∑ u, ms p u * h u) ^ 60 := by
  calc ∑ w : Word d (60 * n), ms p w * ∏ i, h (blk w i)
      = ∑ w : Word d (60 * n), ∏ i, (ms p (blk w i) * h (blk w i)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [ms_blk, Finset.prod_mul_distrib]
    _ = ∑ b : Fin 60 → Word d n, ∏ i, (ms p (b i) * h (b i)) :=
        Fintype.sum_equiv (blkEquiv d n) _ _ (fun w => rfl)
    _ = ∏ _i : Fin 60, ∑ u, ms p u * h u := (Fintype.prod_sum (fun (_ : Fin 60) (u : Word d n) => ms p u * h u)).symm
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
lemma succ_real {d k : ℕ} (p : Law d) (A : Estimator (Word d k)) (t ε : ℝ) :
    successProbability (multinomialLaw k p) A t ε =
      ENNReal.ofReal (∑ u : Word d k, ms p u * (A u : Measure ℝ).real {z | |z - t| ≤ ε}) := by
  unfold successProbability
  rw [mult_lintegral, ENNReal.ofReal_sum_of_nonneg
    (fun u _ => mul_nonneg (ms_nonneg p u) measureReal_nonneg)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [ENNReal.ofReal_mul (ms_nonneg p u), measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl
lemma meas_S (t ε : ℝ) : MeasurableSet {z : ℝ | |z - t| ≤ ε} :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet
lemma S_eq (t ε : ℝ) : {z : ℝ | |z - t| ≤ ε} = Set.Icc (t - ε) (t + ε) := by
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_sub_le_iff]; constructor <;>
    intro h <;> constructor <;> linarith [h.1, h.2]
noncomputable def gS (S : Set ℝ) (z : ℝ) : ℝ := 1 - S.indicator (fun _ => (1 / 2 : ℝ)) z
lemma amp_point {d n : ℕ} (A : Estimator (Word d n)) (w : Word d (60 * n)) (t ε : ℝ) :
    1 - 2 ^ 30 * ∏ i, (1 - (A (blk w i) : Measure ℝ).real {z | |z - t| ≤ ε} / 2) ≤
      (ampEst A w : Measure ℝ).real {z | |z - t| ≤ ε} := by
  set S : Set ℝ := {z | |z - t| ≤ ε} with hSdef
  have hS : MeasurableSet S := meas_S t ε
  set μ : Measure (Fin 60 → ℝ) := Measure.pi (fun i => (A (blk w i) : Measure ℝ)) with hμ
  have hamp : (ampEst A w : Measure ℝ) = μ.map med := rfl
  set c : (Fin 60 → ℝ) → ℕ := fun z => (Finset.univ.filter (fun i => z i ∈ S)).card with hc
  have hcm : Measurable c := by
    have : c = fun z => ∑ i, if z i ∈ S then 1 else 0 := by
      funext z; rw [hc]; dsimp only; rw [Finset.card_filter]
    rw [this]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite (measurable_pi_apply i hS) measurable_const measurable_const
  set G : Set (Fin 60 → ℝ) := c ⁻¹' {k | 30 < k} with hG
  have hGm : MeasurableSet G := hcm (MeasurableSet.of_discrete)
  have hGsub : G ⊆ med ⁻¹' S := by
    intro z hz
    have := med_mem z (t - ε) (t + ε) (by
      have h' : 30 < c z := hz
      have e : (Finset.univ.filter (fun i => z i ∈ Set.Icc (t - ε) (t + ε))) =
          Finset.univ.filter (fun i => z i ∈ S) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hSdef, S_eq]
      rw [e]; exact h')
    show med z ∈ S
    rw [hSdef, S_eq]; exact this
  have hgi : ∀ i, Integrable (gS S) (A (blk w i) : Measure ℝ) := fun i =>
    (integrable_const 1).sub ((integrable_const (1 / 2 : ℝ)).indicator hS)
  have hgint : ∀ i, ∫ z, gS S z ∂(A (blk w i) : Measure ℝ) =
      1 - (A (blk w i) : Measure ℝ).real S / 2 := by
    intro i
    unfold gS
    rw [integral_sub (integrable_const 1) ((integrable_const (1 / 2 : ℝ)).indicator hS),
      integral_const, integral_indicator_const _ hS]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  have hprod : ∫ z, ∏ i, gS S (z i) ∂μ = ∏ i, (1 - (A (blk w i) : Measure ℝ).real S / 2) := by
    rw [hμ, integral_fintype_prod_eq_prod (fun _ => gS S)]
    exact Finset.prod_congr rfl fun i _ => hgint i
  have hpint : Integrable (fun z : Fin 60 → ℝ => ∏ i, gS S (z i)) μ :=
    Integrable.fintype_prod (f := fun _ => gS S) hgi
  have hgval : ∀ x, gS S x = if x ∈ S then 1 / 2 else 1 := by
    intro x; unfold gS; by_cases hx : x ∈ S <;> simp [hx] <;> norm_num
  have hgnn : ∀ x, 0 ≤ gS S x := by intro x; rw [hgval]; split_ifs <;> norm_num
  have hpt : ∀ z, Gᶜ.indicator (fun _ => (1 : ℝ)) z ≤ 2 ^ 30 * ∏ i, gS S (z i) := by
    intro z
    by_cases hz : z ∈ Gᶜ
    · rw [Set.indicator_of_mem hz]
      have hcz : c z ≤ 30 := by
        have : ¬ (30 < c z) := hz
        omega
      have : ∏ i, gS S (z i) = (1 / 2 : ℝ) ^ c z := by
        simp_rw [hgval]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rw [this]
      have h1 : (1 / 2 : ℝ) ^ 30 ≤ (1 / 2 : ℝ) ^ c z :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hcz
      nlinarith
    · rw [Set.indicator_of_notMem hz]
      exact mul_nonneg (by norm_num) (Finset.prod_nonneg fun i _ => hgnn _)
  have hGc : μ.real Gᶜ ≤ 2 ^ 30 * ∏ i, (1 - (A (blk w i) : Measure ℝ).real S / 2) := by
    rw [← integral_indicator_one hGm.compl, ← hprod, ← integral_const_mul]
    exact integral_mono ((integrable_const 1).indicator hGm.compl) (hpint.const_mul _) hpt
  have hG1 : μ.real G = 1 - μ.real Gᶜ := by
    rw [measureReal_compl hGm, probReal_univ]; ring
  have hmono : μ.real G ≤ μ.real (med ⁻¹' S) := measureReal_mono hGsub
  rw [hamp, map_measureReal_apply measurable_med hS]
  linarith
theorem amplify {d n : ℕ} (A : Estimator (Word d n)) (T : Law d → ℝ) (ε : ℝ)
    (hA : ∀ p, ENNReal.ofReal (13 / 20) ≤ successProbability (multinomialLaw n p) A (T p) ε) :
    ∀ p, ENNReal.ofReal (9 / 10) ≤
      successProbability (multinomialLaw (60 * n) p) (ampEst A) (T p) ε := by
  intro p
  set S : Set ℝ := {z | |z - T p| ≤ ε} with hSdef
  have h0 := hA p
  rw [succ_real] at h0 ⊢
  set s := ∑ u : Word d n, ms p u * (A u : Measure ℝ).real S with hs
  have hs13 : 13 / 20 ≤ s := (ENNReal.ofReal_le_ofReal_iff (by
    exact Finset.sum_nonneg fun u _ => mul_nonneg (ms_nonneg p u) measureReal_nonneg)).1 h0
  apply ENNReal.ofReal_le_ofReal
  have hsum_h : ∑ u : Word d n, ms p u * (1 - (A u : Measure ℝ).real S / 2) = 1 - s / 2 := by
    have : ∀ u : Word d n, ms p u * (1 - (A u : Measure ℝ).real S / 2) =
        ms p u - (ms p u * (A u : Measure ℝ).real S) / 2 := fun u => by ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, sum_ms]
  have hhnn : 0 ≤ 1 - s / 2 := by
    rw [← hsum_h]
    refine Finset.sum_nonneg fun u _ => mul_nonneg (ms_nonneg p u) ?_
    have := measureReal_le_one (μ := (A u : Measure ℝ)) (s := S)
    linarith
  have hpow : (1 - s / 2) ^ 60 ≤ (27 / 40 : ℝ) ^ 60 :=
    pow_le_pow_left₀ hhnn (by linarith) 60
  have hnum : (2 : ℝ) ^ 30 * (27 / 40) ^ 60 ≤ 1 / 10 := by norm_num
  calc (9 / 10 : ℝ) ≤ 1 - 2 ^ 30 * (1 - s / 2) ^ 60 := by nlinarith
    _ = ∑ w : Word d (60 * n), ms p w *
          (1 - 2 ^ 30 * ∏ i, (1 - (A (blk w i) : Measure ℝ).real S / 2)) := by
        rw [← hsum_h, ← sum_prod_blk p (fun u => 1 - (A u : Measure ℝ).real S / 2)]
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_ms, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        ring
    _ ≤ _ := Finset.sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (amp_point A w (T p) ε) (ms_nonneg p w)
end FACT
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace FACT
open WangRenyiEntropy.Noninteger
lemma prefix_sum {d n N : ℕ} (h : n ≤ N) (p : Law d) (g : Word d n → ℝ≥0∞) :
    ∑ u : Word d N, ENNReal.ofReal (∏ j, p.val (u j)) * g (fun j => u (Fin.castLE h j)) =
      ∑ u : Word d n, ENNReal.ofReal (∏ j, p.val (u j)) * g u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact sum_split p g
lemma poi_split (r : ℝ≥0) (N1 : ℕ) :
    ∑ N : Fin (N1 + 1), poissonMeasure r {(N : ℕ)} + poissonMeasure r {k | N1 < k} = 1 := by
  have h1 : ∑ N : Fin (N1 + 1), poissonMeasure r {(N : ℕ)} = poissonMeasure r {k | k ≤ N1} := by
    rw [Fin.sum_univ_eq_sum_range (fun N => poissonMeasure r {N}), sum_measure_singleton]
    congr 1; ext k; simp [Nat.lt_succ_iff]
  rw [h1]
  have : {k : ℕ | N1 < k} = {k | k ≤ N1}ᶜ := by ext k; simp
  rw [this, measure_add_measure_compl (MeasurableSet.of_discrete), measure_univ]
noncomputable def simMeas {d : ℕ} (r : ℝ≥0) (N1 : ℕ) (B : Estimator (PoissonWord d))
    (w : Word d N1) : Measure ℝ :=
  (∑ N : Fin (N1 + 1), poissonMeasure r {(N : ℕ)} •
      (B ⟨N, fun j => w (Fin.castLE (Nat.lt_succ_iff.mp N.2) j)⟩ : Measure ℝ)) +
    poissonMeasure r {k | N1 < k} • Measure.dirac 0
lemma simMeas_univ {d : ℕ} (r : ℝ≥0) (N1 : ℕ) (B : Estimator (PoissonWord d)) (w : Word d N1) :
    simMeas r N1 B w Set.univ = 1 := by
  rw [simMeas, Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact poi_split r N1
noncomputable def simEst {d : ℕ} (r : ℝ≥0) (N1 : ℕ) (B : Estimator (PoissonWord d)) :
    Estimator (Word d N1) :=
  fun w => ⟨simMeas r N1 B w, ⟨simMeas_univ r N1 B w⟩⟩
lemma poi_word_succ {d : ℕ} (M : ℝ) (p : Law d) (B : Estimator (PoissonWord d)) (t ε : ℝ) :
    successProbability (poissonWordLaw M p) B t ε =
      ∑' N, poissonMeasure (Real.toNNReal M) {N} *
        ∑ u : Word d N, ENNReal.ofReal (∏ j, p.val (u j)) *
          (B ⟨N, u⟩ : Measure ℝ) {z | |z - t| ≤ ε} := by
  unfold successProbability
  rw [pwl_lintegral]
  congr 1; ext N
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring
lemma g_le_one {d N : ℕ} (p : Law d) (f : Word d N → ℝ≥0∞) (hf : ∀ u, f u ≤ 1) :
    ∑ u : Word d N, ENNReal.ofReal (∏ j, p.val (u j)) * f u ≤ 1 := by
  calc _ ≤ ∑ u : Word d N, ENNReal.ofReal (∏ j, p.val (u j)) * 1 :=
        Finset.sum_le_sum fun u _ => by gcongr; exact hf u
    _ = 1 := by simp only [mul_one]; exact sum_word_prod p
theorem sim {d : ℕ} (M : ℝ) (N1 : ℕ) (B : Estimator (PoissonWord d)) (p : Law d) (t ε : ℝ) :
    successProbability (poissonWordLaw M p) B t ε ≤
      successProbability (multinomialLaw N1 p) (simEst (Real.toNNReal M) N1 B) t ε +
        poissonMeasure (Real.toNNReal M) {k | N1 < k} := by
  set r := Real.toNNReal M
  set S : Set ℝ := {z | |z - t| ≤ ε}
  set g : ℕ → ℝ≥0∞ := fun N => ∑ u : Word d N, ENNReal.ofReal (∏ j, p.val (u j)) *
    (B ⟨N, u⟩ : Measure ℝ) S with hg
  have hg1 : ∀ N, g N ≤ 1 := fun N => g_le_one p _ (fun u => prob_le_one)
  have hmult : ∑ N : Fin (N1 + 1), poissonMeasure r {(N : ℕ)} * g N ≤
      successProbability (multinomialLaw N1 p) (simEst r N1 B) t ε := by
    unfold successProbability
    rw [mult_lintegral]
    calc ∑ N : Fin (N1 + 1), poissonMeasure r {(N : ℕ)} * g N
        = ∑ w : Word d N1, ENNReal.ofReal (∏ j, p.val (w j)) *
            ∑ N : Fin (N1 + 1), poissonMeasure r {(N : ℕ)} *
              (B ⟨N, fun j => w (Fin.castLE (Nat.lt_succ_iff.mp N.2) j)⟩ : Measure ℝ) S := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun N _ => ?_
          rw [hg]; dsimp only
          have hps := prefix_sum (Nat.lt_succ_iff.mp N.2) p (fun u => (B ⟨N, u⟩ : Measure ℝ) S)
          try simp only at hps
          rw [← hps, Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
      _ ≤ _ := by
          refine Finset.sum_le_sum fun w _ => ?_
          gcongr
          show _ ≤ simMeas r N1 B w S
          rw [simMeas, Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply]
          simp only [Measure.smul_apply, smul_eq_mul]
          exact le_self_add
  rw [poi_word_succ]
  change ∑' N, poissonMeasure r {N} * g N ≤ _
  have hsplit : ∀ N, poissonMeasure r {N} * g N ≤
      (if N < N1 + 1 then poissonMeasure r {N} * g N else 0) +
        poissonMeasure r {N} * Set.indicator {k | N1 < k} 1 N := by
    intro N
    by_cases h : N < N1 + 1
    · rw [if_pos h]; exact le_self_add
    · rw [if_neg h, zero_add, Set.indicator_of_mem (show N ∈ {k | N1 < k} by
        simp only [Set.mem_setOf_eq]; omega), Pi.one_apply, mul_one]
      calc _ ≤ poissonMeasure r {N} * 1 := by gcongr; exact hg1 N
        _ = _ := mul_one _
  calc ∑' N, poissonMeasure r {N} * g N
      ≤ ∑' N, ((if N < N1 + 1 then poissonMeasure r {N} * g N else 0) +
          poissonMeasure r {N} * Set.indicator {k | N1 < k} 1 N) := ENNReal.tsum_le_tsum hsplit
    _ = ∑ N : Fin (N1 + 1), poissonMeasure r {(N : ℕ)} * g N + poissonMeasure r {k | N1 < k} := by
        rw [ENNReal.tsum_add, ← poi_apply]
        congr 1
        rw [tsum_eq_sum (s := Finset.range (N1 + 1)) (fun N hN => by
          rw [if_neg (by simpa using hN)])]
        rw [Finset.sum_congr rfl fun N hN => if_pos (Finset.mem_range.mp hN)]
        exact (Fin.sum_univ_eq_sum_range (fun N => poissonMeasure r {N} * g N) (N1 + 1)).symm
    _ ≤ _ := by gcongr
lemma comb (x y : ℝ≥0∞) (a b c : ℝ) (h : ENNReal.ofReal a ≤ x + y) (hy : y ≤ ENNReal.ofReal b)
    (hb : 0 ≤ b) (hc0 : 0 ≤ c) (hc : c + b ≤ a) : ENNReal.ofReal c ≤ x := by
  have h2 : ENNReal.ofReal c + ENNReal.ofReal b ≤ x + ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_add hc0 hb]
    calc _ ≤ ENNReal.ofReal a := ENNReal.ofReal_le_ofReal hc
      _ ≤ x + y := h
      _ ≤ _ := by gcongr
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2
lemma two_thirds : (2 / 3 : ℝ≥0∞) = ENNReal.ofReal (2 / 3) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
theorem small_mean {d : ℕ} (M : ℝ) (hM0 : 0 ≤ M) (hM : M < 1 / 3) (B : Estimator (PoissonWord d))
    (T : Law d → ℝ) (ε : ℝ)
    (hB : ∀ p, (2 / 3 : ℝ≥0∞) ≤ successProbability (poissonWordLaw M p) B (T p) ε) :
    ∀ p q, |T p - T q| ≤ 2 * ε := by
  intro p q
  by_contra hfar
  push Not at hfar
  set r := Real.toNNReal M
  set e := Real.exp (-M) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc0 : poissonMeasure r {0} = ENNReal.ofReal e := by
    rw [poissonMeasure_singleton]; simp [r, Real.coe_toNNReal _ hM0, he]
  set R := ∑' N, if N = 0 then (0 : ℝ≥0∞) else poissonMeasure r {N} with hRdef
  have hR : R = ENNReal.ofReal (1 - e) := by
    have h1 : poissonMeasure r {0} + R = 1 := by
      rw [← poi_tsum r, ENNReal.tsum_eq_add_tsum_ite 0, hRdef]
      congr 1
      exact tsum_congr fun N => by by_cases h : N = 0 <;> simp [h]
    rw [ENNReal.ofReal_sub _ he0, ENNReal.ofReal_one, ← hc0]
    rw [add_comm] at h1
    exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) h1
  set w0 : Word d 0 := default
  have hsucc : ∀ p' : Law d, successProbability (poissonWordLaw M p') B (T p') ε ≤
      ENNReal.ofReal (e * (B ⟨0, w0⟩ : Measure ℝ).real {z | |z - T p'| ≤ ε} + (1 - e)) := by
    intro p'
    set S : Set ℝ := {z | |z - T p'| ≤ ε}
    rw [poi_word_succ, ENNReal.tsum_eq_add_tsum_ite 0]
    have hg0 : ∑ u : Word d 0, ENNReal.ofReal (∏ j, p'.val (u j)) * (B ⟨0, u⟩ : Measure ℝ) S =
        ENNReal.ofReal ((B ⟨0, w0⟩ : Measure ℝ).real S) := by
      rw [Fintype.sum_unique]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one, one_mul]
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hg0, hc0, ENNReal.ofReal_add (mul_nonneg he0 measureReal_nonneg) (by linarith),
      ENNReal.ofReal_mul he0, ← hR]
    refine add_le_add (le_refl _) (ENNReal.tsum_le_tsum fun N => ?_)
    split_ifs
    · exact le_rfl
    · calc _ ≤ poissonMeasure r {N} * 1 := by
            gcongr; exact g_le_one p' _ (fun u => prob_le_one)
        _ = _ := mul_one _
  have hp := le_trans (hB p) (hsucc p)
  have hq := le_trans (hB q) (hsucc q)
  rw [two_thirds] at hp hq
  have hp' := (ENNReal.ofReal_le_ofReal_iff (by
    have := mul_nonneg he0 (measureReal_nonneg (μ := (B ⟨0, w0⟩ : Measure ℝ))
      (s := {z | |z - T p| ≤ ε})); linarith)).1 hp
  have hq' := (ENNReal.ofReal_le_ofReal_iff (by
    have := mul_nonneg he0 (measureReal_nonneg (μ := (B ⟨0, w0⟩ : Measure ℝ))
      (s := {z | |z - T q| ≤ ε})); linarith)).1 hq
  have hdisj : Disjoint {z : ℝ | |z - T p| ≤ ε} {z | |z - T q| ≤ ε} := by
    rw [Set.disjoint_left]
    intro z h1 h2
    simp only [Set.mem_setOf_eq] at h1 h2
    have : |T p - T q| ≤ |z - T p| + |z - T q| := by
      calc |T p - T q| = |(z - T q) - (z - T p)| := by ring_nf
        _ ≤ |z - T q| + |z - T p| := abs_sub _ _
        _ = _ := add_comm _ _
    linarith
  have hab : (B ⟨0, w0⟩ : Measure ℝ).real {z | |z - T p| ≤ ε} +
      (B ⟨0, w0⟩ : Measure ℝ).real {z | |z - T q| ≤ ε} ≤ 1 := by
    rw [← measureReal_union hdisj (meas_S _ _)]
    exact measureReal_le_one
  have hexp : Real.exp (1 / 3) < 3 / 2 := by
    have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 3) (by norm_num) (by norm_num)
    norm_num at this ⊢; linarith
  have he23 : 2 / 3 < e := by
    have h1 : Real.exp (-(1 / 3)) ≤ e := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(1 / 3)) * Real.exp (1 / 3) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 3 : ℝ)]
  nlinarith [measureReal_nonneg (μ := (B ⟨0, w0⟩ : Measure ℝ)) (s := {z | |z - T p| ≤ ε}),
    measureReal_nonneg (μ := (B ⟨0, w0⟩ : Measure ℝ)) (s := {z | |z - T q| ≤ ε})]
theorem zero_sample {d : ℕ} (hd : 1 ≤ d) (T : Law d → ℝ) (ε : ℝ)
    (h : ∀ p q, |T p - T q| ≤ 2 * ε) :
    ∃ A : Estimator (Word d 0), ∀ p, (2 / 3 : ℝ≥0∞) ≤
      successProbability (multinomialLaw 0 p) A (T p) ε := by
  let p0 : Law d := ⟨fun i => if i = ⟨0, hd⟩ then 1 else 0, by
    unfold QAlgorithms.Papers.Independent.Information100.P56.IsLaw
    refine ⟨fun i => by show (0:ℝ) ≤ if i = ⟨0, hd⟩ then 1 else 0; split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_ite_eq']; simp⟩
  have hbdA : BddAbove (Set.range T) := ⟨T p0 + 2 * ε, by
    rintro _ ⟨p, rfl⟩; have := h p p0; rw [abs_le] at this; linarith⟩
  have hbdB : BddBelow (Set.range T) := ⟨T p0 - 2 * ε, by
    rintro _ ⟨p, rfl⟩; have := h p p0; rw [abs_le] at this; linarith⟩
  set a := sInf (Set.range T)
  set b := sSup (Set.range T)
  have hne : (Set.range T).Nonempty := ⟨T p0, p0, rfl⟩
  have hba : b ≤ a + 2 * ε := by
    apply csSup_le hne
    rintro _ ⟨p, rfl⟩
    have : T p - 2 * ε ≤ a := le_csInf hne (by
      rintro _ ⟨q, rfl⟩; have := h p q; rw [abs_le] at this; linarith)
    linarith
  refine ⟨fun _ => ⟨Measure.dirac ((a + b) / 2), inferInstance⟩, fun p => ?_⟩
  have hap : a ≤ T p := csInf_le hbdB ⟨p, rfl⟩
  have hpb : T p ≤ b := le_csSup hbdA ⟨p, rfl⟩
  have hin : (a + b) / 2 ∈ {z : ℝ | |z - T p| ≤ ε} := by
    simp only [Set.mem_setOf_eq, abs_le]; constructor <;> linarith
  unfold successProbability
  simp only [ProbabilityMeasure.coe_mk]
  rw [Measure.dirac_apply_of_mem hin, lintegral_one, mult_total, two_thirds]
  exact ENNReal.ofReal_le_one.mpr (by norm_num)
end FACT
open WangRenyiEntropy.Noninteger FACT in
theorem solution (α : ℝ) (hα : 0 < α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal c * poissonComplexity α ε d ≤ multinomialComplexity α ε d ∧
      multinomialComplexity α ε d ≤ ENNReal.ofReal C * poissonComplexity α ε d := by
  refine ⟨1 / 120, 1380, by norm_num, by norm_num, fun d hd ε hε => ⟨?_, ?_⟩⟩
  · unfold multinomialComplexity
    apply le_sInf
    rintro r ⟨n, rfl, A, hA⟩
    obtain ⟨m, hm0, hmn, hPA⟩ : ∃ m : ℝ, 0 ≤ m ∧ m ≤ 120 * n ∧ PoissonAchievable α ε d m := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain ⟨A', hA'⟩ := prefix_reduction d 0 A
        refine ⟨0, le_rfl, by simp, le_rfl, A', fun p => ?_⟩
        have h1 := hA' 0 p (entropy α p) ε le_rfl
        have hz : poissonMeasure (Real.toNNReal 0) {k : ℕ | k < 0} = 0 := by simp
        rw [hz, add_zero] at h1
        exact le_trans (hA p) h1
      · have hA13 : ∀ p, ENNReal.ofReal (13 / 20) ≤
            successProbability (multinomialLaw n p) A (entropy α p) ε := fun p =>
          le_trans (by rw [two_thirds]; exact ENNReal.ofReal_le_ofReal (by norm_num)) (hA p)
        have hamp := amplify A (fun p => entropy α p) ε hA13
        obtain ⟨A', hA'⟩ := prefix_reduction d (60 * n) (ampEst A)
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        refine ⟨120 * n, by positivity, le_rfl, by positivity, A', fun p => ?_⟩
        have h1 := hA' (120 * n) p (entropy α p) ε (by positivity)
        have hPI := poisson_inequalities (Real.toNNReal (120 * n)) 1 le_rfl 1 (1 / 2) one_pos
          (by norm_num) (by norm_num)
        obtain ⟨-, -, -, -, -, -, -, h8⟩ := hPI
        have hlam : ((Real.toNNReal (120 * (n : ℝ)) : ℝ)) = 120 * n :=
          Real.coe_toNNReal _ (by positivity)
        have htail : poissonMeasure (Real.toNNReal (120 * n)) {k | k < 60 * n} ≤
            ENNReal.ofReal (1 / 16) := by
          calc _ ≤ poissonMeasure (Real.toNNReal (120 * n))
                {x : ℕ | (x : ℝ) ≤ (1 - 1 / 2) * ((Real.toNNReal (120 * (n : ℝ)) : ℝ))} := by
                apply measure_mono
                intro k hk
                simp only [Set.mem_setOf_eq] at hk ⊢
                rw [hlam]
                have : (k : ℝ) < 60 * n := by exact_mod_cast hk
                linarith
            _ ≤ _ := h8
            _ ≤ _ := by
                apply ENNReal.ofReal_le_ofReal
                rw [hlam]
                have h15 : Real.exp (-(1 / 2) ^ 2 * (120 * n) / 2) ≤ Real.exp (-15) :=
                  Real.exp_le_exp.mpr (by nlinarith)
                have h16 : 16 ≤ Real.exp 15 := by linarith [Real.add_one_le_exp (15 : ℝ)]
                have : Real.exp (-15) * Real.exp 15 = 1 := by rw [← Real.exp_add]; norm_num
                nlinarith [Real.exp_pos (-15 : ℝ)]
        rw [two_thirds]
        exact comb _ _ (9 / 10) (1 / 16) (2 / 3) (le_trans (hamp p) h1) htail
          (by norm_num) (by norm_num) (by norm_num)
    have hle : poissonComplexity α ε d ≤ ENNReal.ofReal m := sInf_le ⟨m, rfl, hPA⟩
    calc ENNReal.ofReal (1 / 120) * poissonComplexity α ε d
        ≤ ENNReal.ofReal (1 / 120) * ENNReal.ofReal m := by gcongr
      _ ≤ ENNReal.ofReal (1 / 120) * ENNReal.ofReal (120 * n) := by
          gcongr
      _ = (n : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_mul (by norm_num), show (1 / 120 : ℝ) * (120 * n) = n by ring]
          exact ENNReal.ofReal_natCast n
  · have key : ∀ m, PoissonAchievable α ε d m →
        ∃ n : ℕ, (n : ℝ) ≤ 1380 * m ∧ MultinomialAchievable α ε d n := by
      rintro m ⟨hm0, B, hB⟩
      by_cases hm : m < 1 / 3
      · have hclose := small_mean m hm0 hm B (fun p => entropy α p) ε hB
        obtain ⟨A, hA⟩ := zero_sample hd (fun p => entropy α p) ε hclose
        exact ⟨0, by simp; positivity, A, hA⟩
      · push Not at hm
        set N1 := ⌈20 * m⌉₊ with hN1
        have hN1le : 20 * m ≤ N1 := Nat.le_ceil _
        have hN1lt : (N1 : ℝ) < 20 * m + 1 := Nat.ceil_lt_add_one (by positivity)
        have hPI := poisson_inequalities (Real.toNNReal m) 1 le_rfl 19 (1 / 2) (by norm_num)
          (by norm_num) (by norm_num)
        obtain ⟨-, -, -, -, -, -, h7, -⟩ := hPI
        have hlam : ((Real.toNNReal m : ℝ≥0) : ℝ) = m := Real.coe_toNNReal _ hm0
        have htail : poissonMeasure (Real.toNNReal m) {k | N1 < k} ≤ ENNReal.ofReal (1 / 1000) := by
          calc _ ≤ poissonMeasure (Real.toNNReal m)
                {x : ℕ | (1 + 19) * ((Real.toNNReal m : ℝ≥0) : ℝ) ≤ x} := by
                apply measure_mono
                intro k hk
                simp only [Set.mem_setOf_eq] at hk ⊢
                rw [hlam]
                have : (N1 : ℝ) < k := by exact_mod_cast hk
                linarith
            _ ≤ _ := h7
            _ ≤ _ := by
                apply ENNReal.ofReal_le_ofReal
                rw [hlam]
                set q := Real.exp 19 / Real.rpow (1 + 19) (1 + 19) with hq
                have h20 : Real.rpow (1 + 19) (1 + 19) = (20 : ℝ) ^ (20 : ℕ) := by
                  rw [show (1 + 19 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_eq_pow,
                    Real.rpow_natCast]
                  norm_num
                have he19 : Real.exp 19 ≤ 3 ^ 19 := by
                  have : Real.exp 19 = Real.exp 1 ^ 19 := by
                    rw [← Real.exp_nat_mul]; norm_num
                  rw [this]
                  exact pow_le_pow_left₀ (Real.exp_pos 1).le
                    (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) 19
                have hq0 : 0 < q := by rw [hq, h20]; positivity
                have hq1 : q ≤ (1 / 1000) ^ 3 := by
                  rw [hq, h20, div_le_iff₀ (by positivity)]
                  calc Real.exp 19 ≤ 3 ^ 19 := he19
                    _ ≤ _ := by norm_num
                have hq1' : q ≤ 1 := le_trans hq1 (by norm_num)
                calc Real.rpow q m ≤ Real.rpow q (1 / 3) := by
                      rw [Real.rpow_eq_pow, Real.rpow_eq_pow]
                      exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1' hm
                  _ ≤ Real.rpow ((1 / 1000) ^ 3) (1 / 3) := by
                      rw [Real.rpow_eq_pow, Real.rpow_eq_pow]
                      exact Real.rpow_le_rpow hq0.le hq1 (by norm_num)
                  _ = 1 / 1000 := by
                      rw [Real.rpow_eq_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                      norm_num
        set A1 := simEst (Real.toNNReal m) N1 B
        have hA1 : ∀ p, ENNReal.ofReal (13 / 20) ≤
            successProbability (multinomialLaw N1 p) A1 (entropy α p) ε := by
          intro p
          have h1 := le_trans (hB p) (sim m N1 B p (entropy α p) ε)
          rw [two_thirds] at h1
          exact comb _ _ (2 / 3) (1 / 1000) (13 / 20) h1 htail (by norm_num) (by norm_num)
            (by norm_num)
        have hamp := amplify A1 (fun p => entropy α p) ε hA1
        refine ⟨60 * N1, ?_, ampEst A1, fun p => ?_⟩
        · push_cast; nlinarith
        · rw [two_thirds]
          exact le_trans (ENNReal.ofReal_le_ofReal (by norm_num)) (hamp p)
    have hMul : ∀ m, PoissonAchievable α ε d m →
        multinomialComplexity α ε d ≤ ENNReal.ofReal m * ENNReal.ofReal 1380 := by
      intro m hm
      obtain ⟨n, hn, hach⟩ := key m hm
      calc multinomialComplexity α ε d ≤ (n : ℝ≥0∞) := sInf_le ⟨n, rfl, hach⟩
        _ = ENNReal.ofReal n := (ENNReal.ofReal_natCast n).symm
        _ ≤ ENNReal.ofReal (1380 * m) := ENNReal.ofReal_le_ofReal hn
        _ = _ := by rw [mul_comm, ENNReal.ofReal_mul hm.1]
    have hdiv : multinomialComplexity α ε d / ENNReal.ofReal 1380 ≤ poissonComplexity α ε d := by
      apply le_sInf
      rintro r ⟨m, rfl, hm⟩
      exact ENNReal.div_le_of_le_mul (hMul m hm)
    calc multinomialComplexity α ε d
        = multinomialComplexity α ε d / ENNReal.ofReal 1380 * ENNReal.ofReal 1380 :=
          (ENNReal.div_mul_cancel (by simp) ENNReal.ofReal_ne_top).symm
      _ ≤ poissonComplexity α ε d * ENNReal.ofReal 1380 := by gcongr
      _ = _ := mul_comm _ _
