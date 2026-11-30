-- Prove2me | solution 1 for PalmQueueing.Formulas.pasta
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:06:29.626252+00:00
-- url     : https://prove2.me/submissions/1f19138b-7016-4458-a3cc-f8abc3696d32

import Theorems.hex_cc.hex_d2.Thm_PalmQueueing_Palm_mecke_formula
import Theorems.hex_54.hex_76.Thm_PalmQueueing_Palm_inversion_formula
import Theorems.hex_b8.hex_22.Thm_PalmQueueing_Ergodic_pointwise_flow
import Mathlib
import Definitions.hex_f7.hex_36.Def_PalmQueueing_Palm_PointProcess
import Definitions.hex_09.hex_59.Def_PalmQueueing_Palm_StochasticIntensity

namespace PastaAux

open MeasureTheory Filter Topology
open scoped ENNReal
open PalmQueueing.Palm

variable {Ω : Type*} [MeasurableSpace Ω]

lemma count_apply (N : PointProcess Ω) (ω : Ω) (C : Set ℝ) (hC : MeasurableSet C) :
    N.count ω C = ∑' n : ℤ, C.indicator (fun _ => (1:ℝ≥0∞)) (N.T n ω) := by
  simp [PointProcess.count, Measure.sum_apply _ hC, Measure.dirac_apply' _ hC]
  rfl

lemma count_Ioc_ne_top (N : PointProcess Ω) (ω : Ω) (a b : ℝ) :
    N.count ω (Set.Ioc a b) ≠ ⊤ := by
  rw [count_apply N ω _ measurableSet_Ioc]
  obtain ⟨n0, hn0⟩ := eventually_atBot.1 ((N.tendsto_atBot ω).eventually (eventually_le_atBot a))
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 ((N.tendsto_atTop ω).eventually (eventually_gt_atTop b))
  rw [tsum_eq_sum (s := Finset.Icc n0 n1)]
  · exact ENNReal.sum_ne_top.2 fun n _ => by
      unfold Set.indicator; split_ifs <;> simp
  · intro n hn
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    apply Set.indicator_of_notMem
    rcases hn with h | h
    · have := hn0 n h.le; simp only [Set.mem_Ioc, not_and_or, not_lt]; left; exact this
    · have := hn1 n h.le; simp only [Set.mem_Ioc, not_and_or, not_le]; right; exact this

lemma measurable_shiftT (θ : Flow Ω) (N : PointProcess Ω) (n : ℤ) :
    Measurable fun ω => θ (N.T n ω) ω :=
  θ.measurable_uncurry.comp ((N.measurable_T n).prodMk measurable_id)

lemma flow_add (θ : Flow Ω) (s t : ℝ) (ω : Ω) : θ s (θ t ω) = θ (s + t) ω := by
  have := θ.map_add s t
  exact (congrFun this ω).symm

lemma flow_zero (θ : Flow Ω) (ω : Ω) : θ 0 ω = ω := by
  have := θ.map_zero
  exact congrFun this ω

lemma count_eq_zero_iff (N : PointProcess Ω) (ω : Ω) (C : Set ℝ) (hC : MeasurableSet C) :
    N.count ω C = 0 ↔ ∀ n, N.T n ω ∉ C := by
  rw [count_apply N ω C hC, ENNReal.tsum_eq_zero]
  simp [Set.indicator_apply_eq_zero]

lemma count_singleton_ne_zero_iff (N : PointProcess Ω) (ω : Ω) (x : ℝ) :
    N.count ω {x} ≠ 0 ↔ ∃ n, N.T n ω = x := by
  rw [Ne, count_eq_zero_iff N ω {x} (measurableSet_singleton x)]
  push_neg
  simp

lemma range_shift (S : PalmSetting Ω) (ω : Ω) (s x : ℝ) :
    (∃ k, S.N.T k (S.θ s ω) = x) ↔ ∃ n, S.N.T n ω = x + s := by
  rw [← count_singleton_ne_zero_iff, ← count_singleton_ne_zero_iff,
    S.compatible s ω _ (measurableSet_singleton x)]
  have : ((fun u => u - s) ⁻¹' {x}) = {x + s} := by
    ext u; simp [sub_eq_iff_eq_add]
  rw [this]

lemma succ_step {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (hr : ∀ x, (∃ k, f k = x) ↔ (∃ k, g k = x)) (k : ℤ) (hk : f k = g k) :
    f (k + 1) = g (k + 1) := by
  obtain ⟨j, hj⟩ := (hr (f (k + 1))).1 ⟨_, rfl⟩
  have hjk : k < j := hg.lt_iff_lt.1 (by rw [hj, ← hk]; exact hf (lt_add_one k))
  by_contra hne
  have hne' : j ≠ k + 1 := by
    intro h; subst h; exact hne hj.symm
  have hlt : k + 1 < j := lt_of_le_of_ne (by omega) (Ne.symm hne')
  obtain ⟨i, hi⟩ := (hr (g (k + 1))).2 ⟨_, rfl⟩
  have h1 : k < i := hf.lt_iff_lt.1 (by rw [hi, hk]; exact hg (lt_add_one k))
  have h2 : i < k + 1 := hf.lt_iff_lt.1 (by rw [hi, ← hj]; exact hg hlt)
  omega

lemma pred_step {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (hr : ∀ x, (∃ k, f k = x) ↔ (∃ k, g k = x)) (k : ℤ) (hk : f k = g k) :
    f (k - 1) = g (k - 1) := by
  obtain ⟨j, hj⟩ := (hr (f (k - 1))).1 ⟨_, rfl⟩
  have hjk : j < k := hg.lt_iff_lt.1 (by rw [hj, ← hk]; exact hf (by omega))
  by_contra hne
  have hne' : j ≠ k - 1 := by
    intro h; subst h; exact hne hj.symm
  have hlt : j < k - 1 := lt_of_le_of_ne (by omega) hne'
  obtain ⟨i, hi⟩ := (hr (g (k - 1))).2 ⟨_, rfl⟩
  have h1 : i < k := hf.lt_iff_lt.1 (by rw [hi, hk]; exact hg (by omega))
  have h2 : k - 1 < i := hf.lt_iff_lt.1 (by rw [hi, ← hj]; exact hg hlt)
  omega

lemma strictMono_range_eq {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (hr : ∀ x, (∃ k, f k = x) ↔ (∃ k, g k = x))
    (hf0 : f 0 ≤ 0) (hf1 : 0 < f 1) (hg0 : g 0 ≤ 0) (hg1 : 0 < g 1) : f = g := by
  have h0 : f 0 = g 0 := by
    obtain ⟨j, hj⟩ := (hr (f 0)).1 ⟨_, rfl⟩
    obtain ⟨i, hi⟩ := (hr (g 0)).2 ⟨_, rfl⟩
    have hj1 : j < 1 := hg.lt_iff_lt.1 (by rw [hj]; linarith)
    have hi1 : i < 1 := hf.lt_iff_lt.1 (by rw [hi]; linarith)
    rcases lt_or_eq_of_le (show j ≤ 0 by omega) with hj0 | hj0
    · have h1 : g j < g 0 := hg hj0
      have h2 : f i ≤ f 0 := hf.monotone (by omega)
      linarith
    · subst hj0; exact hj.symm
  funext k
  induction k using Int.induction_on with
  | zero => exact h0
  | succ n ih => exact succ_step hf hg hr n ih
  | pred n ih => exact pred_step hf hg hr (-(n:ℤ)) ih

/-- **Relabeling**: the points of `θ_s ω` are `T_{m+k}(ω) - s`. -/
lemma shift_T (S : PalmSetting Ω) (ω : Ω) (s : ℝ) (m : ℤ)
    (hm : S.N.T m ω ≤ s ∧ s < S.N.T (m + 1) ω)
    (k : ℤ) : S.N.T k (S.θ s ω) = S.N.T (m + k) ω - s := by
  have hf : StrictMono fun k => S.N.T (m + k) ω - s := by
    intro a b hab
    simp only
    have := S.N.strictMono ω (show m + a < m + b by omega)
    linarith
  have := strictMono_range_eq hf (S.N.strictMono (S.θ s ω)) ?_ ?_ ?_ (S.N.zero_le _)
    (S.N.lt_one _)
  · exact (congrFun this k).symm
  · intro x
    rw [range_shift]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨m + k, by linarith⟩
    · rintro ⟨n, hn⟩
      exact ⟨n - m, by
        show S.N.T (m + (n - m)) ω - s = x; rw [show m + (n - m) = n by ring]; linarith⟩
  · show S.N.T (m + 0) ω - s ≤ 0
    rw [add_zero]; linarith [hm.1]
  · show 0 < S.N.T (m + 1) ω - s
    linarith [hm.2]

lemma shift_T_at (S : PalmSetting Ω) (ω : Ω) (n k : ℤ) :
    S.N.T k (S.θ (S.N.T n ω) ω) = S.N.T (n + k) ω - S.N.T n ω :=
  shift_T S ω _ n ⟨le_rfl, S.N.strictMono ω (lt_add_one n)⟩ k

/-! ### Part 1: the stochastic intensity integration formula on the predictable σ-field -/

lemma pred_le (H : History Ω) :
    H.predictableSigma ≤ (inferInstance : MeasurableSpace (ℝ × Ω)) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨a, b, A, hA, rfl⟩
  exact measurableSet_Ioc.prod (H.le_top a A hA)

lemma rect_eq (S : PalmSetting Ω) (H : History Ω) (hhist : H.IsHistoryOf S.N)
    (hint : HasConstantIntensity H S.N S.P S.lam) (a b : ℝ) (hab : a < b)
    (A : Set Ω) (hA : MeasurableSet[H.F a] A) :
    ∫⁻ ω, A.indicator (fun ω => S.N.count ω (Set.Ioc a b)) ω ∂S.P
      = ENNReal.ofReal (S.lam * (b - a)) * S.P A := by
  have := S.isProb
  set X : Ω → ℝ := fun ω => (S.N.count ω (Set.Ioc a b)).toReal with hXdef
  have hXm : Measurable X := (hhist a b hab.le).mono (H.le_top b) le_rfl
  have hA' : MeasurableSet A := H.le_top a A hA
  have hlam := hint.1
  have hint2 := hint.2 a b hab.le
  have hXi : Integrable X S.P := by
    by_contra hni
    rw [condExp_of_not_integrable hni] at hint2
    have hpos : 0 < S.lam * (b - a) := mul_pos hlam (by linarith)
    have : ∀ᵐ ω ∂S.P, False := hint2.mono fun ω h => by
      simp only [Pi.zero_apply] at h; linarith
    rw [ae_iff] at this
    simp at this
  have h1 : ∫ x in A, X x ∂S.P = S.P.real A * (S.lam * (b - a)) := by
    rw [← setIntegral_condExp (H.le_top a) hXi hA]
    rw [setIntegral_congr_ae hA' (hint2.mono fun ω h _ => h), setIntegral_const, smul_eq_mul]
  have hcount : ∀ ω, S.N.count ω (Set.Ioc a b) = ENNReal.ofReal (X ω) := fun ω =>
    (ENNReal.ofReal_toReal (count_Ioc_ne_top _ _ _ _)).symm
  rw [lintegral_indicator hA']
  simp_rw [hcount]
  rw [← ofReal_integral_eq_lintegral_ofReal hXi.integrableOn
    (ae_of_all _ fun ω => ENNReal.toReal_nonneg), h1, ENNReal.ofReal_mul measureReal_nonneg,
    ofReal_measureReal (measure_ne_top _ _), mul_comm]

noncomputable def mu1 (S : PalmSetting Ω) : Measure (ℝ × Ω) :=
  Measure.sum fun n : ℤ => S.P.map (fun ω => (S.N.T n ω, ω))

noncomputable def mu2 (S : PalmSetting Ω) : Measure (ℝ × Ω) :=
  ENNReal.ofReal S.lam • ((volume : Measure ℝ).prod S.P)

lemma measurable_pair (S : PalmSetting Ω) (n : ℤ) : Measurable fun ω => (S.N.T n ω, ω) :=
  (S.N.measurable_T n).prodMk measurable_id

lemma lintegral_mu1 (S : PalmSetting Ω) (φ : ℝ × Ω → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ p, φ p ∂(mu1 S) = ∫⁻ ω, ∑' n : ℤ, φ (S.N.T n ω, ω) ∂S.P := by
  rw [mu1, lintegral_sum_measure, lintegral_tsum]
  · congr 1; funext n
    rw [lintegral_map hφ (measurable_pair S n)]
  · intro n; exact (hφ.comp (measurable_pair S n)).aemeasurable

lemma lintegral_mu2 (S : PalmSetting Ω) (φ : ℝ × Ω → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ p, φ p ∂(mu2 S) = ENNReal.ofReal S.lam * ∫⁻ ω, ∫⁻ t, φ (t, ω) ∂volume ∂S.P := by
  have := S.isProb
  rw [mu2, lintegral_smul_measure, lintegral_prod_symm _ hφ.aemeasurable]
  rfl

lemma mu_rect (S : PalmSetting Ω) (H : History Ω) (hhist : H.IsHistoryOf S.N)
    (hint : HasConstantIntensity H S.N S.P S.lam) (a b : ℝ)
    (A : Set Ω) (hA : MeasurableSet[H.F a] A) :
    mu1 S (Set.Ioc a b ×ˢ A) = mu2 S (Set.Ioc a b ×ˢ A) := by
  have := S.isProb
  have hA' : MeasurableSet A := H.le_top a A hA
  rcases le_or_gt b a with hab | hab
  · rw [Set.Ioc_eq_empty (not_lt.2 hab)]; simp
  have hR : MeasurableSet (Set.Ioc a b ×ˢ A) := measurableSet_Ioc.prod hA'
  conv_lhs => rw [← lintegral_indicator_one hR, lintegral_mu1 S _ (measurable_one.indicator hR)]
  rw [mu2, Measure.smul_apply, Measure.prod_prod, Real.volume_Ioc, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul hint.1.le, ← rect_eq S H hhist hint a b hab A hA]
  congr 1; funext ω
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, count_apply _ _ _ measurableSet_Ioc]
    congr 1; funext n
    simp [Set.indicator, Set.mem_prod, hω]
  · rw [Set.indicator_of_notMem hω]
    simp [Set.indicator, Set.mem_prod, hω]

lemma mu_trim_eq (S : PalmSetting Ω) (H : History Ω) (hhist : H.IsHistoryOf S.N)
    (hint : HasConstantIntensity H S.N S.P S.lam) :
    (mu1 S).trim (pred_le H) = (mu2 S).trim (pred_le H) := by
  have := S.isProb
  set C : Set (Set (ℝ × Ω)) :=
    {T | ∃ (a b : ℝ) (A : Set Ω), MeasurableSet[H.F a] A ∧ T = Set.Ioc a b ×ˢ A} with hC
  have hpi : IsPiSystem C := by
    rintro _ ⟨a, b, A, hA, rfl⟩ _ ⟨c, d, B, hB, rfl⟩ _
    refine ⟨max a c, min b d, A ∩ B, ?_, ?_⟩
    · exact MeasurableSet.inter (H.mono a _ (le_max_left a c) A hA)
        (H.mono c _ (le_max_right a c) B hB)
    · rw [Set.prod_inter_prod, Set.Ioc_inter_Ioc]
  have hgen : ∀ (a b : ℝ) (A : Set Ω), MeasurableSet[H.F a] A →
      MeasurableSet[H.predictableSigma] (Set.Ioc a b ×ˢ A) := fun a b A hA =>
    MeasurableSpace.measurableSet_generateFrom ⟨a, b, A, hA, rfl⟩
  symm
  refine Measure.ext_of_generateFrom_of_iUnion C (fun i : ℕ => Set.Ioc (-(i:ℝ)) i ×ˢ Set.univ)
    rfl hpi ?_ ?_ ?_ ?_
  · ext ⟨t, ω⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true, iff_true]
    obtain ⟨i, hi⟩ := exists_nat_gt |t|
    exact ⟨i, by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  · intro i; exact ⟨_, _, _, MeasurableSet.univ, rfl⟩
  · intro i
    rw [trim_measurableSet_eq _ (hgen _ _ _ MeasurableSet.univ), mu2,
      Measure.smul_apply, Measure.prod_prod]
    simp [ENNReal.mul_eq_top]
  · rintro s ⟨a, b, A, hA, rfl⟩
    rw [trim_measurableSet_eq _ (hgen _ _ _ hA),
      trim_measurableSet_eq _ (hgen _ _ _ hA), mu_rect S H hhist hint a b A hA]

theorem intensity_integration (S : PalmSetting Ω) (H : History Ω) (hhist : H.IsHistoryOf S.N)
    (hint : HasConstantIntensity H S.N S.P S.lam) (φ : ℝ × Ω → ℝ≥0∞)
    (hφ : Measurable[H.predictableSigma] φ) :
    ∫⁻ ω, ∑' n : ℤ, φ (S.N.T n ω, ω) ∂S.P
      = ENNReal.ofReal S.lam * ∫⁻ ω, ∫⁻ t, φ (t, ω) ∂volume ∂S.P := by
  have hφ' : Measurable φ := hφ.mono (pred_le H) le_rfl
  rw [← lintegral_mu1 S φ hφ', ← lintegral_mu2 S φ hφ', ← lintegral_trim (pred_le H) hφ,
    mu_trim_eq S H hhist hint, lintegral_trim (pred_le H) hφ]

lemma lintegral_count (N : PointProcess Ω) (ω : Ω) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ t, g t ∂(N.count ω) = ∑' n : ℤ, g (N.T n ω) := by
  simp [PointProcess.count, lintegral_sum_measure, lintegral_dirac' _ hg]

lemma measurable_flow_comp (θ : Flow Ω) {G : Ω → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun p : Ω × ℝ => G (θ p.2 p.1) :=
  hG.comp (θ.measurable_uncurry.comp (measurable_snd.prodMk measurable_fst))

lemma measurable_flow_comp_t (θ : Flow Ω) {G : Ω → ℝ≥0∞} (hG : Measurable G) (ω : Ω) :
    Measurable fun t : ℝ => G (θ t ω) :=
  hG.comp (θ.measurable_uncurry.comp (measurable_id.prodMk measurable_const))

lemma lintegral_flow_inv (θ : Flow Ω) (P : Measure Ω) (hinv : θ.Invariant P)
    {G : Ω → ℝ≥0∞} (hG : Measurable G) (t : ℝ) :
    ∫⁻ ω, G (θ t ω) ∂P = ∫⁻ ω, G ω ∂P := by
  rw [← lintegral_map hG (θ.measurable' t), hinv t]

/-- Tonelli + stationarity. -/
lemma lintegral_timeIntegral (θ : Flow Ω) (P : Measure Ω) [SFinite P] (hinv : θ.Invariant P)
    {G : Ω → ℝ≥0∞} (hG : Measurable G) (T : ℝ) :
    ∫⁻ ω, ∫⁻ s in Set.Ioc (0:ℝ) T, G (θ s ω) ∂volume ∂P = ENNReal.ofReal T * ∫⁻ ω, G ω ∂P := by
  rw [lintegral_lintegral_swap ((measurable_flow_comp θ hG).aemeasurable)]
  simp_rw [lintegral_flow_inv θ P hinv hG]
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]

theorem pasta_part1 {K : Type*} [MeasurableSpace K] (S : PalmSetting Ω) (H : History Ω)
    (hhist : H.IsHistoryOf S.N)
    (Z : ℝ → Ω → K) (hZmeas : ∀ t, Measurable (Z t))
    (hZpred : Measurable[H.predictableSigma] fun p : ℝ × Ω => Z p.1 p.2)
    (hZcomp : IsCompatible S.θ Z)
    (f : K → ℝ) (hfmeas : Measurable f)
    (hint : HasConstantIntensity H S.N S.P S.lam) :
    ∫⁻ ω, ENNReal.ofReal (f (Z 0 ω)) ∂S.P0 = ∫⁻ ω, ENNReal.ofReal (f (Z 0 ω)) ∂S.P := by
  have := S.isProb
  set g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (f (Z 0 ω)) with hgdef
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (hfmeas.comp (hZmeas 0))
  have hZt : ∀ t ω, Z 0 (S.θ t ω) = Z t ω := fun t ω => by
    rw [hZcomp 0 t ω, zero_add]
  set ind : ℝ → ℝ≥0∞ := (Set.Ioc (0:ℝ) 1).indicator (fun _ => 1) with hind
  have hindm : Measurable ind := measurable_const.indicator measurableSet_Ioc
  have hv : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ) => g ω * ind t) :=
    (hg.comp measurable_fst).mul (hindm.comp measurable_snd)
  have hM := mecke_formula S _ hv
  have e1 : ∀ ω, ∫⁻ t, g ω * ind t ∂(volume : Measure ℝ) = g ω := fun ω => by
    rw [lintegral_const_mul _ hindm, hind, lintegral_indicator_const measurableSet_Ioc]
    simp
  simp_rw [e1] at hM
  -- the predictable integrand
  set φ : ℝ × Ω → ℝ≥0∞ := fun p => ind p.1 * ENNReal.ofReal (f (Z p.1 p.2)) with hφdef
  have hφ : Measurable[H.predictableSigma] φ := by
    have h1 : Measurable[H.predictableSigma] fun p : ℝ × Ω => ind p.1 := by
      have : (fun p : ℝ × Ω => ind p.1) =
          (Set.Ioc (0:ℝ) 1 ×ˢ (Set.univ : Set Ω)).indicator (fun _ => 1) := by
        funext p; simp [hind, Set.indicator, Set.mem_prod]
      rw [this]
      exact measurable_const.indicator
        (MeasurableSpace.measurableSet_generateFrom ⟨0, 1, Set.univ, MeasurableSet.univ, rfl⟩)
    exact h1.mul (ENNReal.measurable_ofReal.comp (hfmeas.comp hZpred))
  have e2 : ∀ ω, ∫⁻ t, g (S.θ t ω) * ind t ∂(S.N.count ω) = ∑' n : ℤ, φ (S.N.T n ω, ω) := by
    intro ω
    rw [lintegral_count _ _ (fun t => g (S.θ t ω) * ind t)
      ((measurable_flow_comp_t S.θ hg ω).mul hindm)]
    congr 1; funext n
    simp only [hφdef, hgdef, hZt, mul_comm]
  simp_rw [e2] at hM
  rw [intensity_integration S H hhist hint φ hφ] at hM
  have e3 : ∀ ω, ∫⁻ t, φ (t, ω) ∂(volume : Measure ℝ) = ∫⁻ t in Set.Ioc (0:ℝ) 1, g (S.θ t ω) := by
    intro ω
    rw [← lintegral_indicator measurableSet_Ioc]
    congr 1; funext t
    simp only [hφdef, hind, hgdef, hZt, Set.indicator]
    split_ifs <;> simp
  simp_rw [e3] at hM
  rw [lintegral_timeIntegral S.θ S.P S.invariant hg, ENNReal.ofReal_one, one_mul] at hM
  exact (ENNReal.mul_right_inj (by simpa using S.intensity.1) ENNReal.ofReal_ne_top).1 hM

/-! ### Part 2: time averages in `ℝ≥0∞` -/

lemma measurable_flow_comp_real (θ : Flow Ω) {G : Ω → ℝ} (hG : Measurable G) :
    Measurable fun p : Ω × ℝ => ENNReal.ofReal (G (θ p.2 p.1)) :=
  measurable_flow_comp θ (ENNReal.measurable_ofReal.comp hG)

lemma integrable_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : α → ℝ}
    (hG : AEStronglyMeasurable G μ) (hnn : ∀ x, 0 ≤ G x)
    (h : ∫⁻ x, ENNReal.ofReal (G x) ∂μ < ⊤) : Integrable G μ :=
  ⟨hG, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).2 h⟩

/-- Time averages of an integrable non-negative function, in `ℝ≥0∞`. -/
lemma time_average_fin (P : Measure Ω) [IsProbabilityMeasure P] (θ : Flow Ω)
    (herg : IsErgodicFlow θ P) (G : Ω → ℝ) (hG : Measurable G) (hnn : ∀ ω, 0 ≤ G ω)
    (hGi : Integrable G P) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℝ =>
      (∫⁻ s in Set.Ioc (0:ℝ) T, ENNReal.ofReal (G (θ s ω))) / ENNReal.ofReal T)
      atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (G ω) ∂P)) := by
  have hflow := PalmQueueing.Ergodic.pointwise_flow P θ herg G hGi
  have hfin : ∀ᵐ ω ∂P, ∀ n : ℕ,
      ∫⁻ s in Set.Ioc (0:ℝ) n, ENNReal.ofReal (G (θ s ω)) < ⊤ := by
    rw [ae_all_iff]; intro n
    apply ae_lt_top'
    · exact ((measurable_flow_comp_real θ hG).lintegral_prod_right').aemeasurable
    · rw [lintegral_timeIntegral θ P herg.1 hG.ennreal_ofReal]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGi.lintegral_lt_top.ne
  filter_upwards [hflow, hfin] with ω h1 h2
  rw [← ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hnn)]
  apply (ENNReal.tendsto_ofReal h1).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  obtain ⟨n, hn⟩ := exists_nat_ge T
  have hm : Measurable fun s => G (θ s ω) :=
    hG.comp (θ.measurable_uncurry.comp (measurable_id.prodMk measurable_const))
  have hlt : ∫⁻ s in Set.Ioc (0:ℝ) T, ENNReal.ofReal (G (θ s ω)) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_set (Set.Ioc_subset_Ioc_right hn)) (h2 n)
  have hint : IntegrableOn (fun s => G (θ s ω)) (Set.Ioc (0:ℝ) T) :=
    integrable_of_lintegral hm.aestronglyMeasurable (fun _ => hnn _) hlt
  rw [ENNReal.ofReal_div_of_pos hT, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ => hnn _)]

lemma iSup_ofReal_min (x : ℝ) : ⨆ M : ℕ, ENNReal.ofReal (min x M) = ENNReal.ofReal x := by
  apply le_antisymm
  · exact iSup_le fun M => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  · obtain ⟨M, hM⟩ := exists_nat_ge x
    exact le_iSup_of_le M (by rw [min_eq_left hM])

/-- **Time averages in `ℝ≥0∞`**: for every non-negative measurable `G`, the time average of
`G ∘ θ_s` converges a.s. to `E[G] ∈ [0, ∞]`. -/
theorem time_average (P : Measure Ω) [IsProbabilityMeasure P] (θ : Flow Ω)
    (herg : IsErgodicFlow θ P) (G : Ω → ℝ) (hG : Measurable G) (hnn : ∀ ω, 0 ≤ G ω) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℝ =>
      (∫⁻ s in Set.Ioc (0:ℝ) T, ENNReal.ofReal (G (θ s ω))) / ENNReal.ofReal T)
      atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (G ω) ∂P)) := by
  rcases lt_or_eq_of_le (le_top : ∫⁻ ω, ENNReal.ofReal (G ω) ∂P ≤ ⊤) with hc | hc
  · exact time_average_fin P θ herg G hG hnn
      (integrable_of_lintegral hG.aestronglyMeasurable hnn hc)
  -- infinite mean: truncate
  set GM : ℕ → Ω → ℝ := fun M ω => min (G ω) M with hGM
  have hGMm : ∀ M, Measurable (GM M) := fun M => hG.min measurable_const
  have hGMi : ∀ M, Integrable (GM M) P := fun M =>
    Integrable.of_bound (hGMm M).aestronglyMeasurable M (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hnn ω) (Nat.cast_nonneg M))]
      exact min_le_right _ _)
  have hall : ∀ᵐ ω ∂P, ∀ M : ℕ, Tendsto (fun T : ℝ =>
      (∫⁻ s in Set.Ioc (0:ℝ) T, ENNReal.ofReal (GM M (θ s ω))) / ENNReal.ofReal T)
      atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (GM M ω) ∂P)) := by
    rw [ae_all_iff]; intro M
    exact time_average_fin P θ herg (GM M) (hGMm M)
      (fun ω => le_min (hnn ω) (Nat.cast_nonneg M)) (hGMi M)
  have hsup : ⨆ M : ℕ, ∫⁻ ω, ENNReal.ofReal (GM M ω) ∂P = ⊤ := by
    rw [← lintegral_iSup (fun M => (hGMm M).ennreal_ofReal)]
    · simp_rw [hGM, iSup_ofReal_min]; exact hc
    · intro M M' hMM' ω
      exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hMM'))
  filter_upwards [hall] with ω hω
  rw [hc]
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => (not_top_lt hb).elim⟩
  rw [← hsup] at hb
  obtain ⟨M, hM⟩ := lt_iSup_iff.1 hb
  filter_upwards [(tendsto_order.1 (hω M)).1 b hM] with T hT
  refine lt_of_lt_of_le hT (ENNReal.div_le_div_right (lintegral_mono fun s => ?_) _)
  exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

/-! ### Part 2: event averages through the cycle functional `h_F` -/

/-- `h_F(ω) = F(θ_{T₀} ω) / (T₁ − T₀)`: its time integral over a cycle is `F` at the cycle's start. -/
noncomputable def hF (S : PalmSetting Ω) (F : Ω → ℝ) (ω : Ω) : ℝ :=
  F (S.θ (S.N.T 0 ω) ω) / (S.N.T 1 ω - S.N.T 0 ω)

lemma gap_pos (S : PalmSetting Ω) (ω : Ω) (k : ℤ) : 0 < S.N.T (k + 1) ω - S.N.T k ω :=
  sub_pos.2 (S.N.strictMono ω (lt_add_one k))

lemma hF_nonneg (S : PalmSetting Ω) {F : Ω → ℝ} (hnn : ∀ ω, 0 ≤ F ω) (ω : Ω) :
    0 ≤ hF S F ω :=
  div_nonneg (hnn _) (by simpa using (gap_pos S ω 0).le)

lemma hF_meas (S : PalmSetting Ω) {F : Ω → ℝ} (hF' : Measurable F) : Measurable (hF S F) :=
  (hF'.comp (measurable_shiftT S.θ S.N 0)).div ((S.N.measurable_T 1).sub (S.N.measurable_T 0))

lemma hF_shift (S : PalmSetting Ω) (F : Ω → ℝ) (ω : Ω) (k : ℤ) (t : ℝ)
    (h1 : S.N.T k ω ≤ t) (h2 : t < S.N.T (k + 1) ω) :
    hF S F (S.θ t ω) = F (S.θ (S.N.T k ω) ω) / (S.N.T (k + 1) ω - S.N.T k ω) := by
  have e0 := shift_T S ω t k ⟨h1, h2⟩ 0
  have e1 := shift_T S ω t k ⟨h1, h2⟩ 1
  rw [add_zero] at e0
  unfold hF
  rw [e0, e1, flow_add, sub_add_cancel]
  congr 1; ring

lemma cycle_integral (S : PalmSetting Ω) (F : Ω → ℝ) (hnn : ∀ ω, 0 ≤ F ω) (ω : Ω) (k : ℤ) :
    ∫⁻ s in Set.Ioc (S.N.T k ω) (S.N.T (k + 1) ω), ENNReal.ofReal (hF S F (S.θ s ω))
      = ENNReal.ofReal (F (S.θ (S.N.T k ω) ω)) := by
  rw [← setLIntegral_congr Ico_ae_eq_Ioc]
  rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ =>
    ENNReal.ofReal (F (S.θ (S.N.T k ω) ω) / (S.N.T (k + 1) ω - S.N.T k ω)))]
  · rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (div_nonneg (hnn _)
      (gap_pos S ω k).le), div_mul_cancel₀ _ (gap_pos S ω k).ne']
  · intro s hs
    simp only
    rw [hF_shift S F ω k s hs.1 hs.2]

lemma partial_sum (S : PalmSetting Ω) (F : Ω → ℝ) (hnn : ∀ ω, 0 ≤ F ω) (ω : Ω) (N : ℕ) :
    ∫⁻ s in Set.Ioc (0:ℝ) (S.N.T ((N:ℤ) + 1) ω), ENNReal.ofReal (hF S F (S.θ s ω))
      = (∫⁻ s in Set.Ioc (0:ℝ) (S.N.T 1 ω), ENNReal.ofReal (hF S F (S.θ s ω)))
        + ∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal (F (S.θ (S.N.T (n:ℤ) ω) ω)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hle : 0 ≤ S.N.T ((N:ℤ) + 1) ω := (S.N.lt_one ω).le.trans
      ((S.N.strictMono ω).monotone (by omega))
    rw [show ((N + 1 : ℕ) : ℤ) + 1 = ((N:ℤ) + 1) + 1 by push_cast; ring,
      ← Set.Ioc_union_Ioc_eq_Ioc hle (S.N.strictMono ω (lt_add_one _)).le,
      lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), ih,
      cycle_integral S F hnn ω, Finset.sum_Icc_succ_top (by omega), add_assoc]
    push_cast
    rfl

lemma initial_ne_top (S : PalmSetting Ω) (F : Ω → ℝ) (hnn : ∀ ω, 0 ≤ F ω) (ω : Ω) :
    ∫⁻ s in Set.Ioc (0:ℝ) (S.N.T 1 ω), ENNReal.ofReal (hF S F (S.θ s ω)) ≠ ⊤ := by
  have h := cycle_integral S F hnn ω 0
  rw [zero_add] at h
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_set (Set.Ioc_subset_Ioc_left (S.N.zero_le ω)))
  rw [h]; exact ENNReal.ofReal_ne_top

lemma palm_T0 (S : PalmSetting Ω) : ∀ᵐ ω ∂S.P0, S.N.T 0 ω = 0 := by
  set B : Set Ω := {ω | S.N.T 0 ω ≠ 0} with hB
  have hBm : MeasurableSet B := (S.N.measurable_T 0) (measurableSet_singleton 0).compl
  set ind : ℝ → ℝ≥0∞ := (Set.Ioc (0:ℝ) 1).indicator (fun _ => 1) with hind
  have hindm : Measurable ind := measurable_const.indicator measurableSet_Ioc
  have hv : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ) => B.indicator (fun _ => 1) ω * ind t) :=
    ((measurable_const.indicator hBm).comp measurable_fst).mul (hindm.comp measurable_snd)
  have hM := mecke_formula S _ hv
  have e1 : ∀ ω, ∫⁻ t, B.indicator (fun _ => (1:ℝ≥0∞)) ω * ind t ∂(volume : Measure ℝ)
      = B.indicator (fun _ => 1) ω := fun ω => by
    rw [lintegral_const_mul _ hindm, hind, lintegral_indicator_const measurableSet_Ioc]
    simp
  have e2 : ∀ ω, ∫⁻ t, B.indicator (fun _ => (1:ℝ≥0∞)) (S.θ t ω) * ind t ∂(S.N.count ω) = 0 := by
    intro ω
    rw [lintegral_count _ _ (fun t => B.indicator (fun _ => (1:ℝ≥0∞)) (S.θ t ω) * ind t)
      (((measurable_const.indicator hBm).comp
        (S.θ.measurable_uncurry.comp (measurable_id.prodMk measurable_const))).mul hindm)]
    refine ENNReal.tsum_eq_zero.2 fun n => ?_
    have : S.θ (S.N.T n ω) ω ∉ B := by
      simp only [hB, Set.mem_ofPred_eq, not_not]
      rw [shift_T_at, add_zero, sub_self]
    simp [Set.indicator_of_notMem this]
  simp_rw [e1, e2, lintegral_zero, lintegral_indicator_const hBm, one_mul] at hM
  have hl : ENNReal.ofReal S.lam ≠ 0 := by simpa using S.intensity.1
  have : S.P0 B = 0 := by
    rcases mul_eq_zero.1 hM with h | h
    · exact absurd h hl
    · exact h
  rw [ae_iff]; simpa [hB] using this

lemma expect_hF (S : PalmSetting Ω) (F : Ω → ℝ) (hFm : Measurable F) (hnn : ∀ ω, 0 ≤ F ω) :
    ∫⁻ ω, ENNReal.ofReal (hF S F ω) ∂S.P
      = ENNReal.ofReal S.lam * ∫⁻ ω, ENNReal.ofReal (F ω) ∂S.P0 := by
  rw [PalmQueueing.Palm.inversion_formula S _ (hF_meas S hFm).ennreal_ofReal]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [palm_T0 S] with ω hω
  have h := cycle_integral S F hnn ω 0
  rw [zero_add, hω, flow_zero] at h
  exact h

/-- **Event averages**: `P`-a.s., `(1/N) Σ_{n=1}^N F(θ_{T_n} ω) → E⁰[F]`, given `E⁰[F] = E[F]`. -/
theorem event_average (S : PalmSetting Ω) (herg : IsErgodicFlow S.θ S.P) (F : Ω → ℝ)
    (hFm : Measurable F) (hnn : ∀ ω, 0 ≤ F ω)
    (hpalm : ∫⁻ ω, ENNReal.ofReal (F ω) ∂S.P0 = ∫⁻ ω, ENNReal.ofReal (F ω) ∂S.P) :
    ∀ᵐ ω ∂S.P, Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal (F (S.θ (S.N.T (n : ℤ) ω) ω))) / (N : ℝ≥0∞))
      atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (F ω) ∂S.P)) := by
  have := S.isProb
  have := S.palm.1
  set c := ∫⁻ ω, ENNReal.ofReal (F ω) ∂S.P with hc
  set lam' := ENNReal.ofReal S.lam with hlam'
  have hl0 : lam' ≠ 0 := by simpa [hlam'] using S.intensity.1
  have hltop : lam' ≠ ⊤ := ENNReal.ofReal_ne_top
  have one_nn : ∀ ω : Ω, (0:ℝ) ≤ (fun _ => (1:ℝ)) ω := fun _ => zero_le_one
  have hI := time_average S.P S.θ herg (hF S F) (hF_meas S hFm) (hF_nonneg S hnn)
  rw [expect_hF S F hFm hnn, hpalm] at hI
  have hJ := time_average S.P S.θ herg (hF S fun _ => 1) (hF_meas S measurable_const)
    (hF_nonneg S one_nn)
  rw [expect_hF S _ measurable_const one_nn] at hJ
  simp only [ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one] at hJ
  filter_upwards [hI, hJ] with ω hIω hJω
  set τ : ℕ → ℝ := fun N => S.N.T ((N:ℤ) + 1) ω with hτdef
  have hτpos : ∀ N, 0 < τ N := fun N => (S.N.lt_one ω).trans_le
    ((S.N.strictMono ω).monotone (by omega))
  have hτ0 : ∀ N, ENNReal.ofReal (τ N) ≠ 0 := fun N => by simpa using hτpos N
  have hτtop : ∀ N, ENNReal.ofReal (τ N) ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  have hτ : Tendsto τ atTop atTop :=
    (S.N.tendsto_atTop ω).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  set I0 := ∫⁻ s in Set.Ioc (0:ℝ) (S.N.T 1 ω), ENNReal.ofReal (hF S F (S.θ s ω)) with hI0
  set J0 := ∫⁻ s in Set.Ioc (0:ℝ) (S.N.T 1 ω), ENNReal.ofReal (hF S (fun _ => 1) (S.θ s ω))
    with hJ0
  have hI0top : I0 ≠ ⊤ := initial_ne_top S F hnn ω
  have hJ0top : J0 ≠ ⊤ := initial_ne_top S _ one_nn ω
  set Sm : ℕ → ℝ≥0∞ := fun N =>
    ∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal (F (S.θ (S.N.T (n : ℤ) ω) ω)) with hSm
  have hIN : ∀ N, ∫⁻ s in Set.Ioc (0:ℝ) (τ N), ENNReal.ofReal (hF S F (S.θ s ω)) = I0 + Sm N :=
    fun N => partial_sum S F hnn ω N
  have hJN : ∀ N, ∫⁻ s in Set.Ioc (0:ℝ) (τ N), ENNReal.ofReal (hF S (fun _ => 1) (S.θ s ω))
      = J0 + N := fun N => by
    rw [partial_sum S _ one_nn ω N, ← hJ0]
    simp
  have hI' := hIω.comp hτ
  have hJ' := hJω.comp hτ
  simp only [Function.comp_def] at hI' hJ'
  simp_rw [hIN] at hI'
  simp_rw [hJN] at hJ'
  have hτinv : Tendsto (fun N => (ENNReal.ofReal (τ N))⁻¹) atTop (𝓝 0) := by
    have := tendsto_inv_iff.2 (ENNReal.tendsto_ofReal_atTop.comp hτ)
    simpa using this
  have hJ0' : Tendsto (fun N => J0 / ENNReal.ofReal (τ N)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ENNReal.Tendsto.const_mul hτinv (Or.inr hJ0top)
  have hNτ : Tendsto (fun N : ℕ => (N : ℝ≥0∞) / ENNReal.ofReal (τ N)) atTop (𝓝 lam') := by
    have := ENNReal.Tendsto.sub hJ' hJ0' (Or.inl hltop)
    rw [tsub_zero] at this
    refine this.congr fun N => ?_
    rw [ENNReal.add_div, ENNReal.add_sub_cancel_left (ENNReal.div_ne_top hJ0top (hτ0 N))]
  have hr : Tendsto (fun N : ℕ => ENNReal.ofReal (τ N) / N) atTop (𝓝 lam'⁻¹) := by
    refine (tendsto_inv_iff.2 hNτ).congr fun N => ?_
    rw [ENNReal.inv_div (Or.inl (hτtop N)) (Or.inl (hτ0 N))]
  have hIN' : Tendsto (fun N : ℕ => (I0 + Sm N) / N) atTop (𝓝 c) := by
    have := ENNReal.Tendsto.mul hI' (Or.inr (ENNReal.inv_ne_top.2 hl0)) hr
      (Or.inl (ENNReal.inv_ne_zero.2 hltop))
    rw [mul_comm lam', mul_assoc, ENNReal.mul_inv_cancel hl0 hltop, mul_one] at this
    refine this.congr fun N => ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc _ (ENNReal.ofReal (τ N)),
      ENNReal.inv_mul_cancel (hτ0 N) (hτtop N), one_mul]
  have hI0' : Tendsto (fun N : ℕ => I0 / N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hI0top)
  have := ENNReal.Tendsto.sub hIN' hI0' (Or.inr ENNReal.zero_ne_top)
  rw [tsub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by simp; omega
  rw [ENNReal.add_div, ENNReal.add_sub_cancel_left (ENNReal.div_ne_top hI0top hN0)]

end PastaAux

open MeasureTheory Filter Topology
open scoped ENNReal
open PalmQueueing.Palm

variable {Ω : Type*} [MeasurableSpace Ω]

theorem solution {K : Type*} [MeasurableSpace K] (S : PalmSetting Ω) (H : History Ω)
    (hhist : H.IsHistoryOf S.N)
    (Z : ℝ → Ω → K) (hZmeas : ∀ t, Measurable (Z t))
    (hZpred : Measurable[H.predictableSigma] fun p : ℝ × Ω => Z p.1 p.2)
    (hZcomp : IsCompatible S.θ Z)
    (f : K → ℝ) (hfmeas : Measurable f) (hfnn : ∀ x, 0 ≤ f x)
    (hintensity : HasConstantIntensity H S.N S.P S.lam) :
    (∫⁻ ω, ENNReal.ofReal (f (Z 0 ω)) ∂S.P0 = ∫⁻ ω, ENNReal.ofReal (f (Z 0 ω)) ∂S.P) ∧
    (IsErgodicFlow S.θ S.P →
      ∃ v : ℝ≥0∞,
        (∀ᵐ ω ∂S.P, Tendsto
          (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal (f (Z (S.N.T (n : ℤ) ω) ω))) /
            (N : ℝ≥0∞))
          atTop (𝓝 v)) ∧
        (∀ᵐ ω ∂S.P, Tendsto
          (fun T : ℝ => (∫⁻ s in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (f (Z s ω))) / ENNReal.ofReal T)
          atTop (𝓝 v))) := by
  have := S.isProb
  have h1 := PastaAux.pasta_part1 S H hhist Z hZmeas hZpred hZcomp f hfmeas hintensity
  refine ⟨h1, fun herg => ?_⟩
  have hZt : ∀ t ω, Z 0 (S.θ t ω) = Z t ω := fun t ω => by rw [hZcomp 0 t ω, zero_add]
  have hFm : Measurable fun ω => f (Z 0 ω) := hfmeas.comp (hZmeas 0)
  have hFnn : ∀ ω, 0 ≤ f (Z 0 ω) := fun ω => hfnn _
  refine ⟨∫⁻ ω, ENNReal.ofReal (f (Z 0 ω)) ∂S.P, ?_, ?_⟩
  · have := PastaAux.event_average S herg (fun ω => f (Z 0 ω)) hFm hFnn h1
    simpa only [hZt] using this
  · have := PastaAux.time_average S.P S.θ herg (fun ω => f (Z 0 ω)) hFm hFnn
    simpa only [hZt] using this
