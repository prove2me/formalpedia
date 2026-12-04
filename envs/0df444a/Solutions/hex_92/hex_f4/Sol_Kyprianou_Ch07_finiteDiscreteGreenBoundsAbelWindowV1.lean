-- Prove2me | solution 1 for Kyprianou.Ch07.finiteDiscreteGreenBoundsAbelWindowV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:03:38.724571+00:00
-- url     : https://prove2.me/submissions/8af8f949-6330-41cb-b3ba-74819a929179

import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic
import Theorems.hex_ca.hex_8c.Thm_Kyprianou_Ch07_cosineIntegralOfTentWindowV1
import Theorems.hex_17.hex_3d.Thm_Kyprianou_Ch07_measureIidFinitePrefixAndTranslateGreenV1
import Theorems.hex_69.hex_7c.Thm_Kyprianou_Ch07_tentWeightedAbelResolventFromFiniteSumsV1
import Theorems.hex_f4.hex_d0.Thm_Kyprianou_Ch07_tentSpectralTermEqualsWalkTestV1
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (hf : ∃ a : ℝ, 0 < a ∧
      (∑' n : ℕ, (Measure.pi (fun _ : Fin (n+1) => M)) {z | |∑ i, z i| < a}) < ⊤)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∃ C : ENNReal, C < ⊤ ∧
      ∀ r : ℝ, 1/2 ≤ r → r < 1 →
        (∫⁻ θ in Ioo (-δ) δ, ENNReal.ofReal (((1-(r:ℂ)*charFun M θ)⁻¹).re)) ≤ C := by
  have summableTwoSidedIntervalEnvelopeV1 (f : ℝ → ℝ)
      (a D C : ℝ) (ha : 0 < a) (hD : 0 ≤ D) (hC : 0 ≤ C)
      (hbounded : ∀ x, f x ≤ D) (hdecay : ∀ x, x ≠ 0 → f x ≤ C/x^2) :
      ∃ (b : ℕ → ℝ≥0∞), (∑' n, b n) < ⊤ ∧
        ∀ x : ℝ, ENNReal.ofReal (f x) ≤
          ∑' n : ℕ,
            ((if |x - a*((n:ℝ)+1/2)| < a then b n else 0) +
             (if |x + a*((n:ℝ)+1/2)| < a then b n else 0)) := by
    let K := max D (4*C/a^2)
    have hK : 0 ≤ K := hD.trans (le_max_left _ _)
    let g (n : ℕ) := K/((n:ℝ)+1)^2
    have hg0 (n : ℕ) : 0 ≤ g n := by positivity
    let b (n : ℕ) := ENNReal.ofReal (g n)
    have hsum : Summable g := by
      have h0 : Summable (fun n : ℕ => 1/((n:ℝ)^2)) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      have h1 := h0.comp_injective (show Function.Injective (fun k : ℕ => k+1) from
        fun x y hxy => Nat.add_right_cancel hxy)
      simpa only [g, Function.comp_apply, Nat.cast_add, Nat.cast_one, div_eq_mul_inv,one_mul] using h1.mul_left K
    refine ⟨b, ?_, ?_⟩
    · rw [show (∑' n, b n) = ENNReal.ofReal (∑' n, g n) from
        (ENNReal.ofReal_tsum_of_nonneg hg0 hsum).symm]
      exact ENNReal.ofReal_lt_top
    intro x
    let n := ⌊|x|/a⌋₊
    have hx0 : 0 ≤ |x|/a := div_nonneg (abs_nonneg _) ha.le
    have hn : (n:ℝ) ≤ |x|/a := Nat.floor_le hx0
    have hn' : |x|/a < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have hLo : a*(n:ℝ) ≤ |x| := by
      rw [mul_comm]
      exact (le_div_iff₀ ha).mp hn
    have hHi : |x| < a*((n:ℝ)+1) := by
      rw [mul_comm]
      exact (div_lt_iff₀ ha).mp hn'
    have hcover : |(|x|)-a*((n:ℝ)+1/2)| < a := by
      apply abs_lt.mpr
      constructor <;> nlinarith
    have hu : f x ≤ g n := by
      by_cases hn0 : n = 0
      · simpa [g,hn0,K] using (hbounded x).trans (le_max_left D (4*C/a^2))
      have hnle : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn0)
      have ha0 : 0 < a*(n:ℝ) := mul_pos ha (by linarith)
      have hxne : x ≠ 0 := by
        intro hx
        simp only [hx,abs_zero] at hLo
        exact (not_lt_of_ge hLo) ha0
      have hh : a*((n:ℝ)+1) ≤ 2*|x| := by nlinarith [mul_le_mul_of_nonneg_left hnle ha.le]
      have hSq : a^2*((n:ℝ)+1)^2 ≤ 4*x^2 := by
        have he := pow_le_pow_left₀ (show 0 ≤ a*((n:ℝ)+1) by positivity) hh 2
        simpa only [mul_pow,sq_abs,show (2:ℝ)^2 = 4 by norm_num] using he
      calc
        _ ≤ C/x^2 := hdecay x hxne
        _ ≤ (4*C/a^2)/((n:ℝ)+1)^2 := by
          rw [div_div]
          apply (div_le_div_iff₀ (sq_pos_of_ne_zero hxne) (by positivity)).mpr
          nlinarith [mul_le_mul_of_nonneg_left hSq hC]
        _ ≤ g n := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    apply (ENNReal.ofReal_le_ofReal hu).trans
    apply le_trans _ (ENNReal.le_tsum n)
    change b n ≤ (if |x-a*((n:ℝ)+1/2)| < a then b n else 0) +
      (if |x+a*((n:ℝ)+1/2)| < a then b n else 0)
    by_cases h : 0 ≤ x
    · rw [if_pos (by rwa [abs_of_nonneg h] at hcover)]
      exact le_self_add
    · have hh : |x+a*((n:ℝ)+1/2)| < a := by
        rw [abs_of_neg (lt_of_not_ge h)] at hcover
        rw [← abs_neg (x+a*((n:ℝ)+1/2)), neg_add]
        simpa only [sub_eq_add_neg] using hcover
      rw [if_pos hh]
      exact le_add_self
  classical
  obtain ⟨a,ha,haG⟩ := hf
  let P (n : ℕ) := Measure.pi (fun _ : Fin n => M)
  let s (n : ℕ) (z : Fin n → ℝ) := ∑ i, z i
  let G := ∑' n : ℕ, P n {z | |s n z| < a}
  have hs (n : ℕ) : Measurable (s n) := by dsimp [s]; fun_prop
  have hG : G < ⊤ := by
    let f (n : ℕ) := P n {z | |s n z| < a}
    have ht := Summable.sum_add_tsum_nat_add' (f := f) (k := 1) ENNReal.summable
    have hG' : G = f 0 + ∑' n, f (n+1) := by
      change (∑' n, f n) = _
      simpa only [Finset.sum_range_one, Nat.add_comm 1] using ht.symm
    have h0 : f 0 ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    rw [hG']
    exact ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt h0 ENNReal.one_lt_top,haG⟩
  let f (x : ℝ) := ∫ θ in Icc (-η) η, (η-|θ|)*Real.cos (θ*x)
  have hrep (x : ℝ) :
      f x = if x=0 then η^2 else 2*(1-Real.cos (η*x))/x^2 :=
    Kyprianou.Ch07.cosineIntegralOfTentWindowV1 η x hη.le
  have hnonneg (x : ℝ) : 0 ≤ f x := by
    rw [hrep]; split_ifs
    · positivity
    · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))) (sq_nonneg _)
  have hbounded (x : ℝ) : f x ≤ η^2 := by
    rw [hrep]; split_ifs with hx
    · rfl
    · apply (div_le_iff₀ (sq_pos_of_ne_zero hx)).mpr
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := η*x)]
  have hdecay (x : ℝ) (hx : x ≠ 0) : f x ≤ 4/x^2 := by
    rw [hrep,if_neg hx]
    exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (η*x)]) (sq_nonneg x)
  have hfm : Measurable f := by
    have he : f = fun x : ℝ => if x=0 then η^2 else 2*(1-Real.cos (η*x))/x^2 := funext hrep
    rw [he]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  obtain ⟨b,hb,henv⟩ := summableTwoSidedIntervalEnvelopeV1 f (a/2) (η^2) 4
    (by positivity) (sq_nonneg _) (by norm_num) hbounded hdecay
  let c (j : ℕ) := a/2*((j:ℝ)+1/2)
  let D := 2 * (∑' j, b j) * G
  have hD : D < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hb) hG
  have hU (u : ℝ) : (∑' n, P n {z | |s n z-u| < a/2}) ≤ G :=
    Kyprianou.Ch07.measureIidFinitePrefixAndTranslateGreenV1 M a ha u
  have hset (n j : ℕ) (u : ℝ) :
      (∫⁻ z, if |s n z-u| < a/2 then b j else 0 ∂P n) =
        b j * P n {z | |s n z-u| < a/2} := by
    let A : Set (Fin n → ℝ) := {z | |s n z-u| < a/2}
    have hA : MeasurableSet A := measurableSet_lt (continuous_abs.measurable.comp ((hs n).sub_const u)) measurable_const
    change (∫⁻ z, A.indicator (fun _ => b j) z ∂P n) = _
    rw [lintegral_indicator hA,lintegral_const,Measure.restrict_apply_univ]
  let F (n j : ℕ) := b j * P n {z | |s n z-c j| < a/2} +
    b j * P n {z | |s n z-(-c j)| < a/2}
  have hEval (n : ℕ) :
      (∫⁻ z, ENNReal.ofReal (f (s n z)) ∂P n) ≤ ∑' j, F n j := by
    let T (u : ℝ) (j : ℕ) (z : Fin n → ℝ) :=
      if |s n z - u| < a/2 then b j else 0
    have hmT (u : ℝ) (j : ℕ) : Measurable (T u j) :=
      Measurable.ite (measurableSet_lt (continuous_abs.measurable.comp ((hs n).sub_const u)) measurable_const)
        measurable_const measurable_const
    have henv' (z : Fin n → ℝ) : ENNReal.ofReal (f (s n z)) ≤
        ∑' j, (T (c j) j z + T (-c j) j z) := by
      simpa only [T,c,sub_neg_eq_add] using henv (s n z)
    calc
      _ ≤ ∫⁻ z, ∑' j, (T (c j) j z + T (-c j) j z) ∂P n := lintegral_mono henv'
      _ = ∑' j, (∫⁻ z, T (c j) j z + T (-c j) j z ∂P n) :=
        lintegral_tsum (fun j => ((hmT _ _).add (hmT _ _)).aemeasurable)
      _ = _ := by
        congr 1; funext j
        rw [lintegral_add_left (hmT _ _)]
        exact congrArg₂ (·+·) (hset n j (c j)) (hset n j (-c j))
  have hIntegrals : (∑' n, ∫⁻ z, ENNReal.ofReal (f (s n z)) ∂P n) ≤ D := by
    calc
      _ ≤ ∑' n, (∑' j, F n j) := ENNReal.tsum_le_tsum hEval
      _ = ∑' j, (∑' n, F n j) := ENNReal.tsum_comm
      _ ≤ ∑' j, (b j * G + b j * G) := by
        apply ENNReal.tsum_le_tsum
        intro j; dsimp only [F]
        rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]
        exact add_le_add (mul_le_mul_of_nonneg_left (hU (c j)) (by positivity)) (mul_le_mul_of_nonneg_left (hU (-c j)) (by positivity))
      _ = D := by
        simp only [ENNReal.tsum_add,ENNReal.tsum_mul_right,D,two_mul,add_mul]
  refine ⟨η/2,by positivity,by linarith,ENNReal.ofReal (D.toReal/(η/2)),ENNReal.ofReal_lt_top,?_⟩
  intro r hr0 hr
  have hr0' : 0 ≤ r := by linarith
  let R (θ : ℝ) := ((1-(r:ℂ)*charFun M θ)⁻¹).re
  let W (θ : ℝ) := η-|θ|
  have hRe (θ : ℝ) : 1-r ≤ (1-(r:ℂ)*charFun M θ).re := by
    simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hh := mul_le_mul_of_nonneg_left ((Complex.re_le_norm (charFun M θ)).trans (norm_charFun_le_one θ)) hr0'
    linarith
  have hR0 (θ : ℝ) : 0 ≤ R θ := by
    dsimp [R]; rw [Complex.inv_re]
    exact div_nonneg ((sub_nonneg.mpr hr.le).trans (hRe θ)) (Complex.normSq_nonneg _)
  have hRc : Continuous R := by
    apply Complex.continuous_re.comp
    apply (continuous_const.sub (continuous_const.mul continuous_charFun)).inv₀
    intro θ h; have h' := hRe θ
    change (1:ℂ)-(r:ℂ)*charFun M θ = 0 at h
    rw [h,Complex.zero_re] at h'; linarith
  have hAbel := Kyprianou.Ch07.tentWeightedAbelResolventFromFiniteSumsV1 M η r hη hr0' hr
  have hFinite (N : ℕ) : ∑ n ∈ Finset.range N, r^n *
      ∫ θ in Icc (-η) η, W θ*(charFun M θ^n).re ≤ D.toReal := by
    have hfi (n : ℕ) : Integrable (fun z => f (s n z)) (P n) :=
      (integrable_const (μ := P n) (η^2)).mono' (hfm.comp (hs n)).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hnonneg _)]; exact hbounded _)
    have hTest (n : ℕ) :
        (∫ θ in Icc (-η) η, W θ*(charFun M θ^n).re) = ∫ z, f (s n z) ∂P n :=
      Kyprianou.Ch07.tentSpectralTermEqualsWalkTestV1 M n η hη
    simp_rw [hTest]
    have hsN : 0 ≤ ∑ n ∈ Finset.range N, r^n * ∫ z, f (s n z) ∂P n := by
      exact Finset.sum_nonneg fun n _ => mul_nonneg (pow_nonneg hr0' _) (integral_nonneg fun _ => hnonneg _)
    rw [← ENNReal.toReal_ofReal hsN]
    apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hD.ne).mpr
    rw [ENNReal.ofReal_sum_of_nonneg]
    · calc
        _ ≤ ∑ n ∈ Finset.range N, ∫⁻ z, ENNReal.ofReal (f (s n z)) ∂P n := by
          apply Finset.sum_le_sum
          intro n hn
          apply le_trans _ (ofReal_integral_eq_lintegral_ofReal (hfi n) (Eventually.of_forall fun _ => hnonneg _)).le
          exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (integral_nonneg fun _ => hnonneg _)
            (pow_le_one₀ hr0' hr.le))
        _ ≤ _ := (ENNReal.sum_le_tsum _).trans hIntegrals
    · exact fun n _ => mul_nonneg (pow_nonneg hr0' _) (integral_nonneg fun _ => hnonneg _)
  have hInt : (∫ θ in Icc (-η) η, W θ * R θ) ≤ D.toReal :=
    le_of_tendsto hAbel (Eventually.of_forall hFinite)
  let S := Ioo (-(η/2)) (η/2)
  have hS : S ⊆ Icc (-η) η := by intro θ hθ; constructor <;> dsimp [S] at hθ <;> linarith [hθ.1,hθ.2]
  have hiR : IntegrableOn R S volume := (hRc.continuousOn.integrableOn_compact isCompact_Icc).mono_set hS
  have hiWR : IntegrableOn (fun θ => W θ * R θ) (Icc (-η) η) volume :=
    ((continuous_const.sub continuous_abs).mul hRc).continuousOn.integrableOn_compact isCompact_Icc
  have hscale : (η/2) * (∫ θ in S, R θ) ≤ D.toReal := by
    calc
      _ = ∫ θ in S, (η/2)*R θ := (integral_const_mul _ _).symm
      _ ≤ ∫ θ in S, W θ*R θ := by
        apply setIntegral_mono_on (hiR.const_mul _) (hiWR.mono_set hS) measurableSet_Ioo
        intro θ hθ
        exact mul_le_mul_of_nonneg_right (by dsimp [W]; linarith [abs_lt.mpr hθ]) (hR0 θ)
      _ ≤ ∫ θ in Icc (-η) η, W θ*R θ := by
        apply setIntegral_mono_set hiWR _ hS.eventuallyLE
        exact (ae_restrict_mem measurableSet_Icc).mono (fun θ hθ => mul_nonneg
          (sub_nonneg.mpr (abs_le.mpr hθ)) (hR0 θ))
      _ ≤ D.toReal := hInt
  have hfbound : (∫ θ in S, R θ) ≤ D.toReal/(η/2) :=
    (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  rw [← ofReal_integral_eq_lintegral_ofReal hiR (Eventually.of_forall hR0)]
  exact ENNReal.ofReal_le_ofReal hfbound
