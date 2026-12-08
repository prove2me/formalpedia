-- Prove2me | solution 1 for MetricMinTest.theorem_B_2
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T13:14:09.513321+00:00
-- url     : https://prove2.me/submissions/6d06697d-9f96-42c0-b65e-1acf9a03924a

import Definitions.hex_dc.hex_a7.Def_MetricMinTest_IsPseudometric
import Definitions.hex_25.hex_30.Def_MetricMinTest_sharedTester
import Definitions.hex_89.hex_fc.Def_MetricMinTest_Tester_IsValid
import Definitions.hex_9d.hex_36.Def_MetricMinTest_Bstar
import Definitions.hex_bc.hex_1c.Def_MetricMinTest_infoWorkload
import Definitions.hex_44.hex_7d.Def_MetricMinTest_twoRound
import Definitions.hex_d2.hex_c6.Def_MetricMinTest_IsRCover
import Definitions.hex_c3.hex_72.Def_MetricMinTest_RoundTester_IsValid
import Definitions.hex_16.hex_21.Def_MetricMinTest_Instance_mean
import Definitions.hex_14.hex_99.Def_MetricMinTest_Tester_stopTime
import Definitions.hex_4a.hex_d0.Def_MetricMinTest_Tester_Accepts
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.Order.Compact
set_option autoImplicit false

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem indep_lintegral_mul {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ENNReal} (hx : Measurable X) (hy : Measurable Y)
    (h : IndepFun X Y μ) :
    (∫⁻ ω, X ω * Y ω ∂μ)=(∫⁻ ω, X ω ∂μ)*(∫⁻ ω, Y ω ∂μ) := by
  let m := hx.prodMk hy
  rw [←lintegral_map (f:=fun p : ENNReal×ENNReal => p.1*p.2) (measurable_fst.mul measurable_snd) m,
    h.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable]
  letI : IsProbabilityMeasure (μ.map X) := ⟨by rw [Measure.map_apply hx MeasurableSet.univ]; simp⟩
  letI : IsProbabilityMeasure (μ.map Y) := ⟨by rw [Measure.map_apply hy MeasurableSet.univ]; simp⟩
  have E := lintegral_prod_mul (μ:=μ.map X) (ν:=μ.map Y) (f:=id) (g:=id)
    aemeasurable_id aemeasurable_id
  simp only [id_eq] at E
  rw [E]
  exact congrArg₂ (·*·) (lintegral_map (f:=id) measurable_id hx)
    (lintegral_map (f:=id) measurable_id hy)

noncomputable def stoppedProduct {Ω : Type} (B : ENNReal) (x : ℕ → Ω → ENNReal) :
    ℕ → Ω → ENNReal
  | 0 => fun _ => 1
  | n+1 => fun ω =>
      let y := stoppedProduct B x n ω
      if B ≤ y then y else y*x n ω

theorem stoppedProduct_measurable {Ω : Type} [MeasurableSpace Ω] (B : ENNReal)
    {x : ℕ → Ω → ENNReal} (hx : ∀ n, Measurable (x n)) (n : ℕ) :
    Measurable (stoppedProduct B x n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact ih.ite (measurableSet_le measurable_const ih) (ih.mul (hx n))

theorem stoppedProduct_raw_if_below {Ω : Type} (B : ENNReal) (x : ℕ → Ω → ENNReal)
    (ω : Ω) (n : ℕ) (h : stoppedProduct B x n ω < B) :
    stoppedProduct B x n ω = ∏ t ∈ Finset.range n, x t ω := by
  induction n with
  | zero => simp [stoppedProduct]
  | succ n ih =>
    by_cases H : B≤ stoppedProduct B x n ω
    · have R : stoppedProduct B x (n+1) ω = stoppedProduct B x n ω := by simp [stoppedProduct,H]
      exact ((not_lt_of_ge H) (R ▸ h)).elim
    · change (if B≤ stoppedProduct B x n ω then stoppedProduct B x n ω
          else stoppedProduct B x n ω*x n ω) = _
      rw [if_neg H,ih (lt_of_not_ge H),Finset.prod_range_succ]

theorem stoppedProduct_stays_above {Ω : Type} (B : ENNReal) (x : ℕ → Ω → ENNReal)
    (ω : Ω) {s n : ℕ} (hs : s≤ n) (h : B≤ stoppedProduct B x s ω) :
    B≤ stoppedProduct B x n ω := by
  induction n, hs using Nat.le_induction with
  | base => exact h
  | succ n hn ih => simpa [stoppedProduct,ih] using ih

theorem stoppedProduct_has_crossed {Ω : Type} (B : ENNReal) (x : ℕ → Ω → ENNReal)
    (ω : Ω) {s n : ℕ} (hs : s≤ n) (h : B≤ ∏ t ∈ Finset.range s, x t ω) :
    B≤ stoppedProduct B x n ω := by
  apply stoppedProduct_stays_above B x ω hs
  by_contra! R
  rw [stoppedProduct_raw_if_below B x ω s R] at R
  exact not_lt_of_ge h R

theorem stoppedProduct_lintegral_le_one {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (B : ENNReal) {x : ℕ → Ω → ENNReal} (hx : ∀ n, Measurable (x n))
    (hm : ∀ n, (∫⁻ ω, x n ω ∂μ) ≤ 1) (hi : ∀ n, IndepFun (stoppedProduct B x n) (x n) μ)
    (n : ℕ) : (∫⁻ ω, stoppedProduct B x n ω ∂μ)≤ 1 := by
  classical
  induction n with
  | zero => simp [stoppedProduct]
  | succ n ih =>
    let Y := stoppedProduct B x n
    let upper (y : ENNReal) := if B≤ y then y else 0
    let lower (y : ENNReal) := if B≤ y then 0 else y
    have Up : Measurable upper := measurable_id.ite measurableSet_Ici measurable_const
    have Lo : Measurable lower := measurable_const.ite measurableSet_Ici measurable_id
    have YM : Measurable Y := stoppedProduct_measurable B hx n
    have UA : Measurable (fun ω => upper (Y ω)) := Up.comp YM
    have LA : Measurable (fun ω => lower (Y ω)) := Lo.comp YM
    have H (ω : Ω) : stoppedProduct B x (n+1) ω = upper (Y ω)+lower (Y ω)*x n ω := by
      change (if B≤ Y ω then Y ω else Y ω*x n ω) = _
      by_cases Z : B≤ Y ω <;> simp [upper,lower,Z]
    have K (ω : Ω) : upper (Y ω)+lower (Y ω)=Y ω := by
      by_cases Z : B≤ Y ω <;> simp [upper,lower,Z]
    have I : IndepFun (fun ω => lower (Y ω)) (x n) μ :=
      (hi n).comp Lo measurable_id
    simp_rw [H]
    rw [lintegral_add_left UA,indep_lintegral_mul LA (hx n) I]
    calc
      _ ≤ (∫⁻ ω, upper (Y ω) ∂μ)+(∫⁻ ω, lower (Y ω) ∂μ)*1 :=
        add_le_add_right (mul_le_mul_right (hm n) _) _
      _ = (∫⁻ ω, Y ω ∂μ) := by rw [mul_one,←lintegral_add_left UA]; simp_rw [K]
      _ ≤ 1 := ih

theorem finite_product_crossing {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (B : ENNReal) (hB0 : B≠0) (hBt : B≠∞)
    {x : ℕ → Ω → ENNReal} (hx : ∀ n, Measurable (x n))
    (hm : ∀ n, (∫⁻ ω, x n ω ∂μ)≤ 1) (hi : ∀ n, IndepFun (stoppedProduct B x n) (x n) μ) (N : ℕ) :
    μ {ω | ∃ t ≤ N, B ≤ ∏ s ∈ Finset.range t, x s ω} ≤ 1/B := by
  refine (measure_mono (t:={ω | B≤ stoppedProduct B x N ω}) ?_).trans ?_
  · intro ω h
    obtain ⟨t,ht,hc⟩ := h
    exact stoppedProduct_has_crossed B x ω ht hc
  · have H := meas_ge_le_lintegral_div (μ:=μ) (stoppedProduct_measurable B hx N).aemeasurable hB0 hBt
    refine H.trans ?_
    simpa only [div_eq_mul_inv] using mul_le_mul_left (stoppedProduct_lintegral_le_one B hx hm hi N) B⁻¹

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem metric_distance_nonneg {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d) (i j : ι) :
    0 ≤ d i j := by
  have H := hd.2.2 i j i
  rw [hd.1 i,hd.2.1 j i] at H
  linarith

theorem workload_lower_upper {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) {γ r : ℝ} (hr : r < γ) {Z : Finset ι} (hZ : Z.Nonempty)
    {w : ι → ℝ} (hw0 : ∀ j, 0 ≤ w j)
    (hwZ : ∀ z ∈ Z, 1 ≤ ∑ j, w j * (max (γ-r-d z j) 0)^2)
    (hwopt : ∑ j, w j = regionWorkload d γ Z r) :
    ((γ-r)^2)⁻¹ ≤ regionWorkload d γ Z r ∧
    regionWorkload d γ Z r ≤ (Z.card:ℝ)*((γ-r)^2)⁻¹ := by
  classical
  let η := γ-r
  have ηp : 0 < η := sub_pos.mpr hr
  have η2 : 0 < η^2 := by positivity
  obtain ⟨z,hz⟩ := hZ
  have Y : 1 ≤ (∑ j, w j)*η^2 := calc
    1 ≤ ∑ j, w j * (max (η-d z j) 0)^2 := hwZ z hz
    _ ≤ ∑ j, w j * η^2 := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith [metric_distance_nonneg hd z j]) ηp.le) 2)
        (hw0 j)
    _ = _ := (Finset.sum_mul ..).symm
  have lower : (η^2)⁻¹ ≤ regionWorkload d γ Z r := by
    rw [←hwopt,←one_div]
    exact (div_le_iff₀ η2).2 Y
  let u : ι → ℝ := fun j => if j ∈ Z then (η^2)⁻¹ else 0
  have u0 (j : ι) : 0 ≤ u j := by unfold u; split <;> positivity
  have uZ (x : ι) (hx : x ∈ Z) : 1 ≤ ∑ j, u j * (max (γ-r-d x j) 0)^2 := by
    have H := Finset.single_le_sum (f := fun j => u j * (max (γ-r-d x j) 0)^2)
      (fun j (_ : j ∈ Finset.univ) => mul_nonneg (u0 j) (sq_nonneg _)) (Finset.mem_univ x)
    change u x * (max (η-d x x) 0)^2 ≤ _ at H
    simpa [u,hx,hd.1 x,max_eq_left ηp.le,η2.ne'] using H
  have uS : (∑ j, u j) = (Z.card:ℝ)*(η^2)⁻¹ := by
    simp [u, ←Finset.sum_filter, nsmul_eq_mul]
  refine ⟨lower,?_⟩
  unfold regionWorkload
  refine csInf_le ⟨0,?_⟩ ⟨u,u0,uS,uZ⟩
  rintro q ⟨v,h0,rfl,_⟩
  exact Finset.sum_nonneg fun j _ => h0 j

theorem drawLaw_probability {ι : Type} [Fintype ι] [MeasurableSpace ι] (w : ι → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j, w j) : IsProbabilityMeasure (drawLaw w) := by
  classical
  refine ⟨?_⟩
  unfold drawLaw
  let W := ∑ j, w j
  rw [Measure.finsetSum_apply _ _ _]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (hw0 j) hW.le)]
  simp_rw [div_eq_mul_inv,←Finset.sum_mul]
  rw [mul_inv_cancel₀ hW.ne', ENNReal.ofReal_one]

def screenCount {ι : Type} [DecidableEq ι] (T : ℕ) (I : ℕ → ι) (j : ι) : ℕ :=
  ((Finset.range T).filter (fun s => I s = j)).card

theorem screenCount_step {ι : Type} [DecidableEq ι] (T : ℕ) (I : ℕ → ι) (j : ι) :
    screenCount (T+1) I j = screenCount T I j + if I T = j then 1 else 0 := by
  unfold screenCount
  rw [Finset.range_add_one,Finset.filter_insert]
  by_cases h : I T = j <;> simp [h, Finset.notMem_range_self]

theorem screenCount_mono {ι : Type} [DecidableEq ι] (I : ℕ → ι) (j : ι) {s T : ℕ}
    (h : s ≤ T) : screenCount s I j ≤ screenCount T I j :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem screenIndex_lt {ι : Type} [DecidableEq ι] (I : ℕ → ι) {s T : ℕ}
    (h : s < T) : screenCount s I (I s) < screenCount T I (I s) := by
  have H := screenCount_mono I (I s) (show s+1 ≤ T by omega)
  rw [screenCount_step,if_pos rfl] at H
  omega

theorem screen_stat_congr {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ r : ℝ)
    (z : ι) (I : ℕ → ι) (ω ω' : ι → ℕ → ℝ) (T : ℕ)
    (h : ∀ j t, t < screenCount T I j → ω j t = ω' j t) :
    screenStat d γ r z I ω T = screenStat d γ r z I ω' T := by
  unfold screenStat
  apply Finset.sum_congr rfl
  intro s hs
  have H : screenObs I ω s = screenObs I ω' s :=
    h (I s) (screenCount s I (I s)) (screenIndex_lt I (Finset.mem_range.mp hs))
  rw [H]

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem stream_slot_measurable {ι : Type} (i : ι × ℕ) :
    Measurable (fun ω : ι → ℕ → ℝ => ω i.1 i.2) :=
  (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)

theorem stream_slot_map {ι : Type} (P : Instance ι) (i : ι × ℕ) :
    (streamLaw P).map (fun ω : ι → ℕ → ℝ => ω i.1 i.2) = P.law i.1 := by
  change (streamLaw P).map (((fun v : ℕ → ℝ => v i.2)) ∘ (fun ω : ι → ℕ → ℝ => ω i.1)) = _
  rw [← Measure.map_map (measurable_pi_apply i.2) (measurable_pi_apply i.1)]
  unfold streamLaw
  rw [Measure.infinitePi_map_eval,Measure.infinitePi_map_eval]

theorem stream_slot_indep {ι : Type} (P : Instance ι) :
    iIndepFun (fun (i : ι × ℕ) (ω : ι → ℕ → ℝ) => ω i.1 i.2) (streamLaw P) :=
  iIndepFun_uncurry_infinitePi' (fun i (_ : ℕ) => P.law i)
    (X := fun _ _ x => x) (fun _ _ => measurable_id)

def roundOneSlot {ι : Type} [DecidableEq ι] (I : ℕ → ι) (s : ℕ) : ι × ℕ :=
  (I s, screenCount s I (I s))

theorem roundOneSlot_injective {ι : Type} [DecidableEq ι] (I : ℕ → ι) :
    Function.Injective (roundOneSlot I) := by
  intro s t H
  have E := congrArg Prod.fst H
  have C := congrArg Prod.snd H
  change I s = I t at E
  change screenCount s I (I s) = screenCount t I (I t) at C
  rcases lt_trichotomy s t with Hst|He|Hts
  · have Q := screenIndex_lt I Hst
    rw [E] at C Q
    omega
  · exact He
  · have Q := screenIndex_lt I Hts
    rw [← E] at C Q
    omega

theorem roundOneSlot_separated {ι : Type} [DecidableEq ι] (I : ℕ → ι)
    {s T : ℕ} (hs : s < T) {j : ι} {t : ℕ} (ht : screenCount T I j ≤ t) :
    roundOneSlot I s ≠ (j,t) := by
  intro H
  have E := congrArg Prod.fst H
  have C := congrArg Prod.snd H
  change I s = j at E
  change screenCount s I (I s) = t at C
  have Q := screenIndex_lt I hs
  rw [C,E] at Q
  exact (not_lt_of_ge ht) Q

theorem stream_slots_integral_prod {ι α : Type} [Fintype α] (P : Instance ι)
    (i : α → ι × ℕ) (hi : Function.Injective i) (f : α → ℝ → ℝ)
    (hf : ∀ j, Measurable (f j)) :
    (∫ ω, ∏ j, f j (ω (i j).1 (i j).2) ∂streamLaw P) =
      ∏ j, ∫ x, f j x ∂P.law (i j).1 := by
  have X := (stream_slot_indep P).precomp hi
  have E := X.integral_fun_prod_comp (f := f)
    (fun j => (stream_slot_measurable (i j)).aemeasurable)
    (fun j => (hf j).aestronglyMeasurable)
  rw [E]
  apply Finset.prod_congr rfl
  intro j _
  rw [← integral_map (stream_slot_measurable (i j)).aemeasurable (hf j).aestronglyMeasurable,
    stream_slot_map]

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false
namespace MetricMinTest

noncomputable def score (a c x : ℝ) : ℝ := a*(x-c)-a^2/2

theorem law_ae_unit {ι : Type} (P : Instance ι) (j : ι) :
    ∀ᵐ x ∂P.law j, x ∈ Icc (-1:ℝ) 1 :=
  ae_iff.mpr (P.support j)

theorem score_law_centered {ι : Type} (P : Instance ι) (j : ι) (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t*(x-P.mean j))) (P.law j) ∧
    (∫ x, Real.exp (t*(x-P.mean j)) ∂P.law j) ≤ Real.exp (t^2/2) := by
  have H := hasSubgaussianMGF_of_mem_Icc (X := fun x : ℝ => x)
    aemeasurable_id (law_ae_unit P j)
  have HI := H.integrable_exp_mul t
  have HB := H.mgf_le t
  have C : (‖(1:ℝ) - (-1)‖₊ / 2)^2 = (1:ℝ≥0) := by norm_num
  rw [C] at HB
  simpa [Instance.mean,mgf] using And.intro HI HB

theorem score_law_exp_upper {ι : Type} (P : Instance ι) (j : ι) (a c s : ℝ) :
    Integrable (fun x : ℝ => Real.exp (s*score a c x)) (P.law j) ∧
    (∫ x, Real.exp (s*score a c x) ∂P.law j) ≤
      Real.exp (s*(a*(P.mean j-c)-a^2/2)+(s*a)^2/2) := by
  have H := score_law_centered P j (s*a)
  let C := s*(a*(P.mean j-c)-a^2/2)
  have E (x : ℝ) : Real.exp (s*score a c x) =
      Real.exp C * Real.exp ((s*a)*(x-P.mean j)) := by
    rw [←Real.exp_add]
    congr 1
    unfold score C
    ring
  simp_rw [E]
  refine ⟨H.1.const_mul _,?_⟩
  rw [integral_const_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_left H.2 (Real.exp_pos _).le

theorem score_law_null {ι : Type} (P : Instance ι) (j : ι) {a c : ℝ}
    (ha : 0 ≤ a) (hc : P.mean j ≤ c) :
    (∫ x, Real.exp (score a c x) ∂P.law j) ≤ 1 := by
  have H := (score_law_exp_upper P j a c 1).2
  simp only [one_mul] at H
  exact H.trans (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hc)]))

theorem score_law_positive {ι : Type} (P : Instance ι) (j : ι) {a c : ℝ}
    (ha : 0 ≤ a) (hc : c+a ≤ P.mean j) :
    (∫ x, Real.exp (-(score a c x)/2) ∂P.law j) ≤ Real.exp (-a^2/8) := by
  have H := (score_law_exp_upper P j a c (-1/2)).2
  have E (x : ℝ) : -score a c x/2 = (-1/2)*score a c x := by ring
  simp_rw [E]
  apply H.trans
  apply Real.exp_le_exp.mpr
  have R : 0 ≤ a * (P.mean j-c-a) := mul_nonneg ha (by linarith)
  nlinarith only [R]

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

noncomputable def screenWeight {ι : Type} (d : ι → ι → ℝ) (γ r : ℝ) (z j : ι) : ℝ :=
  max (γ-r-d z j) 0

theorem cover_violator {ι : Type} (d : ι → ι → ℝ) {r : ℝ} {Z : Finset ι}
    (hZ : IsRCover d Z r) {P : Instance ι} (hP : InClass d P) (hV : IsViolating P) :
    ∃ z ∈ Z, P.mean z < r := by
  obtain ⟨i,hi⟩ := hV
  obtain ⟨z,hz,hd⟩ := hZ.2 i
  have E := (neg_le_of_abs_le (hP i z))
  exact ⟨z,hz,by linarith⟩

theorem screen_null_center {ι : Type} (d : ι → ι → ℝ) {r : ℝ} {P : Instance ι}
    (hp : InClass d P) {z : ι} (hz : P.mean z ≤ r) (j : ι) :
    P.mean j ≤ r+d z j := by
  have E := neg_le_of_abs_le (hp z j)
  linarith

theorem exp_neg_eighth_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    Real.exp (-u/8) ≤ 1-u/16 := by
  have P : 0 < 1+u/8 := by positivity
  calc
    Real.exp (-u/8) = (Real.exp (u/8))⁻¹ := by rw [←Real.exp_neg]; congr 1; ring
    _ ≤ (1+u/8)⁻¹ := inv_anti₀ P (by simpa [add_comm] using Real.add_one_le_exp (u/8))
    _ ≤ 1-u/16 := by
      rw [←one_div]
      apply (div_le_iff₀ P).2
      nlinarith only [mul_nonneg h0 (show 0 ≤ 8-u by linarith)]

theorem screen_weight_sq_le {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ r : ℝ} (hγ : γ ≤ 1/4) (hr : 0 ≤ r) (z j : ι) : (screenWeight d γ r z j)^2 ≤ 1 := by
  unfold screenWeight
  have H := metric_distance_nonneg hd z j
  have R : max (γ-r-d z j) 0 ≤ 1 := max_le (by linarith) zero_le_one
  simpa using pow_le_pow_left₀ (le_max_right (γ-r-d z j) 0) R 2

theorem screen_row_null {ι : Type} (d : ι → ι → ℝ) (γ r : ℝ) {P : Instance ι}
    (hp : InClass d P) {z : ι} (hz : P.mean z ≤ r) (j : ι) :
    (∫ x, Real.exp (score (screenWeight d γ r z j) (r+d z j) x) ∂P.law j) ≤ 1 := by
  exact score_law_null P j (le_max_right _ _) (screen_null_center d hp hz j)

theorem screen_row_positive {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ r : ℝ} (hγ : γ ≤ 1/4) (hr : 0 ≤ r) {P : Instance ι} (hp : IsPositive d γ P)
    (z j : ι) :
    (∫ x, Real.exp (-score (screenWeight d γ r z j) (r+d z j) x/2) ∂P.law j) ≤
      1-(screenWeight d γ r z j)^2/16 := by
  by_cases H : γ-r-d z j ≤ 0
  · simp [screenWeight,max_eq_right H,score]
  · have H0 : 0 ≤ γ-r-d z j := le_of_lt (lt_of_not_ge H)
    have HS : r+d z j+screenWeight d γ r z j ≤ P.mean j := by
      rw [screenWeight,max_eq_left H0]
      linarith [hp.2 j]
    exact (score_law_positive P j (le_max_right _ _) HS).trans
      (exp_neg_eighth_le (sq_nonneg _) (screen_weight_sq_le hd hγ hr z j))

theorem weighted_average_screen_row {ι : Type} [Fintype ι] (w a x : ι → ℝ)
    (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j) (hX : ∀ j, x j ≤ 1-(a j)^2/16)
    (ha : 1 ≤ ∑ j,w j*(a j)^2) :
    (∑ j,(w j/(∑ i,w i))*x j) ≤ Real.exp (-(16*(∑ i,w i))⁻¹) := by
  let W := ∑ i,w i
  have W0 : 0 < W := hW
  have E (j : ι) :
      (w j/W)*(1-(a j)^2/16) = w j/W-(w j*(a j)^2)/(W*16) := by ring
  change (∑ j, (w j/W)*x j) ≤ Real.exp (-(16*W)⁻¹)
  calc
    _ ≤ ∑ j, (w j/W)*(1-(a j)^2/16) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hX j) (div_nonneg (h0 _) W0.le)
    _ = 1-(∑ j,w j*(a j)^2)/(W*16) := by
      simp_rw [E,Finset.sum_sub_distrib,←Finset.sum_div]
      change W/W-(∑ j,w j*a j^2)/(W*16) = _
      rw [div_self W0.ne']
    _ ≤ 1-(16*W)⁻¹ := by
      simp only [←one_div]
      rw [mul_comm 16 W]
      gcongr
    _ ≤ _ := by simpa [add_comm,sub_eq_add_neg] using Real.add_one_le_exp (-(16*W)⁻¹)

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

def drawTrace {ι : Type} [DecidableEq ι] (I : ℕ → ι) (ω : ι → ℕ → ℝ) (n : ℕ) :
    List (ι × ℝ) := (List.range n).map fun s => (I s,screenObs I ω s)

@[simp] theorem drawTrace_length {ι : Type} [DecidableEq ι] (I : ℕ → ι) (ω : ι → ℕ → ℝ) (n : ℕ) :
    (drawTrace I ω n).length=n := by simp [drawTrace]

theorem drawTrace_succ {ι : Type} [DecidableEq ι] (I : ℕ → ι) (ω : ι → ℕ → ℝ) (n : ℕ) :
    drawTrace I ω (n+1)=drawTrace I ω n++[(I n,screenObs I ω n)] := by
  simp [drawTrace,List.range_succ]

theorem drawTrace_count {ι : Type} [DecidableEq ι] (I : ℕ → ι) (ω : ι → ℕ → ℝ) (n : ℕ) (j : ι) :
    (drawTrace I ω n).countP (fun p => decide (p.1=j))=screenCount n I j := by
  induction n with
  | zero => simp [drawTrace,screenCount]
  | succ n ih =>
    rw [drawTrace_succ,List.countP_append,ih,screenCount_step]
    by_cases H : I n=j <;> simp [H]

theorem drawTrace_take {ι : Type} [DecidableEq ι] (I : ℕ → ι) (ω : ι → ℕ → ℝ) (n t : ℕ)
    (ht : t ≤ n) : (drawTrace I ω n).take t=drawTrace I ω t := by
  unfold drawTrace
  rw [←List.map_take,List.take_range,min_eq_left ht]

theorem drawTrace_stat {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ : ℝ) (z : ι) (I : ℕ → ι)
    (ω : ι → ℕ → ℝ) (n : ℕ) :
    ((drawTrace I ω n).map (fun p => score (screenWeight d γ 0 z p.1) (d z p.1) p.2)).sum =
      screenStat d γ 0 z I ω n := by
  induction n with
  | zero => simp [drawTrace,screenStat]
  | succ n ih =>
    rw [drawTrace_succ,List.map_append,List.sum_append,ih]
    simp [screenStat,score,screenWeight,Finset.sum_range_succ] <;> ring

def sharedMarked {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ L : ℝ) (I : ℕ → ι) (ω : ι → ℕ → ℝ)
    (n : ℕ) : Prop := ∀ j, ∃ t ≤ n, L ≤ screenStat d γ 0 j I ω t

theorem sharedMarked_mono {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ L : ℝ)
    (I : ℕ → ι) (ω : ι → ℕ → ℝ) :
    Monotone (sharedMarked d γ L I ω) := by
  intro n m hnm H j
  obtain ⟨t,ht,hs⟩ := H j
  exact ⟨t,ht.trans hnm,hs⟩

noncomputable def sharedHorizon {ι : Type} [Fintype ι] (δ : ℝ) (w : ι → ℝ) : ℕ :=
  ⌈16 * (∑ j, w j) * (Real.log ((Fintype.card ι : ℝ) / δ) + 1/2*Real.log (1/δ))⌉₊

def sharedStopPred {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ) (γ δ : ℝ) (w : ι → ℝ)
    (I : ℕ → ι) (ω : ι → ℕ → ℝ) (n : ℕ) : Prop :=
  sharedMarked d γ (Real.log (1/δ)) I ω n ∨ sharedHorizon δ w≤ n

theorem shared_trace_marked {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ L : ℝ)
    (I : ℕ → ι) (ω : ι → ℕ → ℝ) (n : ℕ) :
    (∀ i, ∃ t ≤ (drawTrace I ω n).length, L ≤
      (((drawTrace I ω n).take t).map (fun p => max (γ - d i p.1) 0*(p.2-d i p.1)
        -(max (γ-d i p.1) 0)^2/2)).sum) ↔ sharedMarked d γ L I ω n := by
  simp only [drawTrace_length,sharedMarked]
  refine forall_congr' fun j => exists_congr fun t => and_congr_right fun ht => ?_
  rw [drawTrace_take I ω n t ht, ←drawTrace_stat d γ j I ω t]
  simp [score,screenWeight]

theorem shared_next_trace {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (w : ι → ℝ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) (n : ℕ) :
    (sharedTester d γ δ w).next I (drawTrace I ω n) =
      open Classical in (if sharedStopPred d γ δ w I ω n then none else some (I n)) := by
  classical
  let P := (∀ i, ∃ t ≤ (drawTrace I ω n).length, Real.log (1/δ) ≤
    (((drawTrace I ω n).take t).map (fun p => max (γ-d i p.1) 0*(p.2-d i p.1)
      -(max (γ-d i p.1) 0)^2/2)).sum)
  let Q := P ∨ sharedHorizon δ w≤ n
  have E : Q ↔ sharedStopPred d γ δ w I ω n := or_congr_left (shared_trace_marked d γ _ I ω n)
  simp only [sharedTester, drawTrace_length]
  apply ite_cond_congr
  apply propext
  simpa only [Q,P,sharedHorizon,drawTrace_length] using E

theorem shared_accept_trace {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (w : ι → ℝ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) (n : ℕ) :
    (sharedTester d γ δ w).accept I (drawTrace I ω n)=true ↔
      sharedMarked d γ (Real.log (1/δ)) I ω n := by
  classical
  simpa only [sharedTester,decide_eq_true_eq] using shared_trace_marked d γ (Real.log (1/δ)) I ω n

theorem shared_stop_exists {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ) (γ δ : ℝ)
    (w : ι → ℝ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) :
    ∃ n, sharedStopPred d γ δ w I ω n := ⟨sharedHorizon δ w,Or.inr le_rfl⟩

noncomputable def sharedFirst {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ) (γ δ : ℝ)
    (w : ι → ℝ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) : ℕ := by
  classical
  exact Nat.find (shared_stop_exists d γ δ w I ω)

theorem sharedFirst_spec {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ) (γ δ : ℝ)
    (w : ι → ℝ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) :
    sharedStopPred d γ δ w I ω (sharedFirst d γ δ w I ω) := by
  classical
  exact Nat.find_spec (shared_stop_exists d γ δ w I ω)

theorem sharedFirst_min {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ) (γ δ : ℝ)
    (w : ι → ℝ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) {n : ℕ} (h : sharedStopPred d γ δ w I ω n) :
    sharedFirst d γ δ w I ω ≤ n := by
  classical
  exact Nat.find_min' (shared_stop_exists d γ δ w I ω) h

theorem shared_hist_trace {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (w : ι → ℝ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) (n : ℕ) :
    (sharedTester d γ δ w).hist I ω n=drawTrace I ω (min n (sharedFirst d γ δ w I ω)) := by
  classical
  let s := sharedFirst d γ δ w I ω
  induction n with
  | zero => simp [Tester.hist,drawTrace]
  | succ n ih =>
    change (sharedTester d γ δ w).hist I ω (n+1)=drawTrace I ω (min (n+1) s)
    change (sharedTester d γ δ w).hist I ω n=drawTrace I ω (min n s) at ih
    let T := sharedTester d γ δ w
    have step : T.hist I ω (n+1) =
        match T.next I (T.hist I ω n) with
        | none => T.hist I ω n
        | some j => T.hist I ω n ++ [(j,ω j ((T.hist I ω n).countP (fun p => decide (p.1=j))))] := by
      exact Tester.hist.eq_def T I ω (n+1)
    change T.hist I ω (n+1)=_
    rw [step]
    change T.hist I ω n=drawTrace I ω (min n s) at ih
    rw [ih]
    dsimp only [T]
    by_cases h : s≤ n
    · have h' : s≤ n+1 := h.trans (Nat.le_succ n)
      rw [min_eq_right h,min_eq_right h',shared_next_trace,if_pos (sharedFirst_spec _ _ _ _ _ _)]
    · have hs : n < s := lt_of_not_ge h
      have h' : n+1≤ s := Nat.succ_le_of_lt hs
      have H : ¬sharedStopPred d γ δ w I ω n := fun hP =>
        (not_le_of_gt hs) (sharedFirst_min d γ δ w I ω hP)
      rw [min_eq_left hs.le,min_eq_left h',shared_next_trace,if_neg H,drawTrace_succ]
      simp only [drawTrace_count,screenObs,screenCount]

theorem shared_stopTime_eq {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (w : ι → ℝ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) :
    (sharedTester d γ δ w).stopTime I ω = (sharedFirst d γ δ w I ω : ℕ∞) := by
  classical
  let s := sharedFirst d γ δ w I ω
  unfold Tester.stopTime
  apply le_antisymm
  · have h : (sharedTester d γ δ w).next I ((sharedTester d γ δ w).hist I ω s)=none := by
      rw [shared_hist_trace, min_self, shared_next_trace, if_pos (sharedFirst_spec _ _ _ _ _ _)]
    exact (iInf_le _ s).trans (iInf_le _ h)
  · refine le_iInf fun n => le_iInf fun hn => ?_
    have H : s≤ n := by
      by_contra! R
      have noq : ¬sharedStopPred d γ δ w I ω n :=
        fun x => (not_le_of_gt R) (sharedFirst_min d γ δ w I ω x)
      rw [shared_hist_trace,min_eq_left R.le,shared_next_trace,if_neg noq] at hn
      cases hn
    exact_mod_cast H

theorem shared_accepts_iff {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (w : ι → ℝ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) :
    (sharedTester d γ δ w).Accepts I ω ↔
      sharedMarked d γ (Real.log (1/δ)) I ω (sharedHorizon δ w) := by
  classical
  let s := sharedFirst d γ δ w I ω
  let N := sharedHorizon δ w
  have S : s≤ N := sharedFirst_min d γ δ w I ω (Or.inr le_rfl)
  constructor
  · rintro ⟨n,hs,ha⟩
    rw [shared_hist_trace,shared_accept_trace] at ha
    exact sharedMarked_mono d γ _ I ω ((min_le_right n s).trans S) ha
  · intro hn
    refine ⟨s,?_,?_⟩
    · rw [shared_hist_trace,min_self,shared_next_trace,if_pos (sharedFirst_spec _ _ _ _ _ _)]
    · rw [shared_hist_trace,min_self,shared_accept_trace]
      rcases sharedFirst_spec d γ δ w I ω with hs | he
      · exact hs
      · exact (le_antisymm S he).symm ▸ hn

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

noncomputable def screenCandidates {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ)
    (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) : Finset ι := by
  classical
  exact Z.filter fun z => screenStat d γ r z I ω T < L

noncomputable def screenSecond (η L : ℝ) (M : ℕ) : ℕ :=
  ⌈32*(η^2)⁻¹*(L+Real.log (M:ℝ))⌉₊

def screenCap (K : Option ℕ) (M : ℕ) : Prop :=
  match K with | none => True | some n => M ≤ n

noncomputable def screenTester {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (w : ι → ℝ)
    (K : Option ℕ) : RoundTester ι 2 := by
  classical
  exact {
    Ξ := ℕ → ι
    μξ := Measure.infinitePi fun _ : ℕ => drawLaw w
    counts := fun s I ω j =>
      let S := screenCandidates d γ r L Z T I ω
      if s = 0 then screenCount T I j else if screenCap K S.card ∧ j ∈ S
      then screenSecond (γ-r) L S.card else 0
    accept := fun I ω =>
      let S := screenCandidates d γ r L Z T I ω
      decide (screenCap K S.card ∧ ∀ z ∈ S, L ≤ oneStreamStat (γ-r) r
        (fun t => ω z (screenCount T I z + t)) (screenSecond (γ-r) L S.card)) }

theorem screenCandidates_congr {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ)
    (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (I : ℕ → ι) (ω ω' : ι → ℕ → ℝ)
    (h : ∀ j t, t < screenCount T I j → ω j t = ω' j t) :
    screenCandidates d γ r L Z T I ω = screenCandidates d γ r L Z T I ω' := by
  classical
  ext j
  simp only [screenCandidates,Finset.mem_filter]
  rw [screen_stat_congr d γ r j I ω ω' T h]

theorem screenTester_counts_first {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (w : ι → ℝ)
    (K : Option ℕ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) (j : ι) :
    (screenTester d γ r L Z T w K).counts 0 I ω j = screenCount T I j := by
  simp [screenTester]

theorem screenTester_counts_second {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (w : ι → ℝ)
    (K : Option ℕ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) (j : ι) :
    (screenTester d γ r L Z T w K).counts 1 I ω j =
      let S := screenCandidates d γ r L Z T I ω
      open Classical in
      if screenCap K S.card ∧ j ∈ S then screenSecond (γ-r) L S.card else 0 := by
  simp [screenTester]

theorem screenTester_prefix_second {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (w : ι → ℝ)
    (K : Option ℕ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) (j : ι) :
    (screenTester d γ r L Z T w K).prefixCount 1 I ω j = screenCount T I j := by
  have E : Finset.univ.filter (fun s : Fin 2 => s < 1) = {0} := by decide
  simp only [RoundTester.prefixCount,E,Finset.sum_singleton,screenTester_counts_first]

theorem screenTester_total {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (w : ι → ℝ)
    (K : Option ℕ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) (j : ι) :
    (screenTester d γ r L Z T w K).totalCount I ω j =
      screenCount T I j + (screenTester d γ r L Z T w K).counts 1 I ω j := by
  simp only [RoundTester.totalCount,Fin.sum_univ_two,screenTester_counts_first]

theorem screenTester_adapted {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (w : ι → ℝ) (K : Option ℕ) :
    (screenTester d γ r L Z T w K).IsAdapted := by
  classical
  constructor
  · intro s I ω ω' h
    change (ℕ → ι) at I
    have hs : s = 0 ∨ s = 1 := by omega
    rcases hs with rfl|rfl
    · funext j
      simp only [screenTester_counts_first]
    · funext j
      have HE : screenCandidates d γ r L Z T I ω = screenCandidates d γ r L Z T I ω' := by
        apply screenCandidates_congr
        simpa only [screenTester_prefix_second] using h
      simp only [screenTester_counts_second,HE]
  · intro I ω ω' h
    change (ℕ → ι) at I
    let S := screenCandidates d γ r L Z T I ω
    have H0 (j : ι) (t : ℕ) (ht : t < screenCount T I j) : ω j t = ω' j t := by
      apply h
      rw [screenTester_total]
      omega
    have HE : S = screenCandidates d γ r L Z T I ω' := screenCandidates_congr d γ r L Z T I ω ω' H0
    have step (z : ι) (hz : z ∈ S) (hc : screenCap K S.card) :
        oneStreamStat (γ-r) r (fun t => ω z (screenCount T I z+t)) (screenSecond (γ-r) L S.card) =
        oneStreamStat (γ-r) r (fun t => ω' z (screenCount T I z+t)) (screenSecond (γ-r) L S.card) := by
      unfold oneStreamStat
      congr 2
      apply Finset.sum_congr rfl
      intro i hi
      have H : ω z (screenCount T I z+i) = ω' z (screenCount T I z+i) := by
        apply h
        rw [screenTester_total,screenTester_counts_second]
        change screenCount T I z+i < screenCount T I z+
          (if screenCap K S.card ∧ z ∈ S then screenSecond (γ-r) L S.card else 0)
        rw [if_pos ⟨hc,hz⟩]
        exact Nat.add_lt_add_left (Finset.mem_range.mp hi) _
      simpa only [H]
    have P :
        (screenCap K S.card ∧ ∀ z ∈ S, L ≤ oneStreamStat (γ-r) r
          (fun t => ω z (screenCount T I z + t)) (screenSecond (γ-r) L S.card)) ↔
        (screenCap K S.card ∧ ∀ z ∈ S, L ≤ oneStreamStat (γ-r) r
          (fun t => ω' z (screenCount T I z + t)) (screenSecond (γ-r) L S.card)) := by
      constructor
      · rintro ⟨hc,hp⟩
        exact ⟨hc,fun z hz => (step z hz hc) ▸ (hp z hz)⟩
      · rintro ⟨hc,hp⟩
        exact ⟨hc,fun z hz => (step z hz hc).symm ▸ (hp z hz)⟩
    simp only [screenTester,←HE]
    exact Bool.decide_congr P

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem measurable_lookup {α β κ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [Countable κ] (idx : α → κ) (f : κ → α → β)
    (hi : ∀ i, MeasurableSet {x | idx x = i}) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => f (idx x) x) := by
  intro s hs
  have E : (fun x => f (idx x) x) ⁻¹' s = ⋃ i, {x | idx x = i} ∩ (f i ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    exact ⟨fun h => ⟨idx x,rfl,h⟩,fun ⟨i,he,h⟩ => he.symm ▸ h⟩
  rw [E]
  exact MeasurableSet.iUnion fun i => (hi i).inter (hf i hs)

theorem measurable_screenCount {ι : Type} [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (j : ι) (T : ℕ) : Measurable (fun I : ℕ → ι => screenCount T I j) := by
  induction T with
  | zero => simp [screenCount]
  | succ T ih =>
      simp_rw [screenCount_step]
      apply ih.add
      have h : Measurable (fun I : ℕ → ι => I T) := measurable_pi_apply T
      have E : MeasurableSet {I : ℕ → ι | I T = j} := h (measurableSet_singleton j)
      exact measurable_const.ite E measurable_const

abbrev ScreenSpace (ι : Type) := (ℕ → ι) × (ι → ℕ → ℝ)

theorem measurable_stack_at {ι : Type} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (j : ScreenSpace ι → ι) (t : ι → ScreenSpace ι → ℕ)
    (hj : Measurable j) (ht : ∀ i, Measurable (t i)) :
    Measurable (fun p : ScreenSpace ι => p.2 (j p) (t (j p) p)) := by
  apply measurable_lookup j (fun i p => p.2 i (t i p))
    (fun i => hj (measurableSet_singleton i))
  intro i
  apply measurable_lookup (t i) (fun n p => p.2 i n) (fun n => ht i (measurableSet_singleton n))
  intro n
  have hi : Measurable (fun ω : ι → ℕ → ℝ => ω i) := measurable_pi_apply i
  have hn : Measurable (fun u : ℕ → ℝ => u n) := measurable_pi_apply n
  exact (hn.comp hi).comp measurable_snd

theorem measurable_screenObs {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (s : ℕ) :
    Measurable (fun p : ScreenSpace ι => screenObs p.1 p.2 s) :=
  measurable_stack_at (fun p => p.1 s) (fun i p => screenCount s p.1 i)
    ((measurable_pi_apply s).comp measurable_fst)
    (fun i => (measurable_screenCount i s).comp measurable_fst)

theorem measurable_screenStat {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r : ℝ) (z : ι) (T : ℕ) :
    Measurable (fun p : ScreenSpace ι => screenStat d γ r z p.1 p.2 T) := by
  unfold screenStat
  apply Finset.measurable_fun_sum
  intro s _
  have D : Measurable (fun p : ScreenSpace ι => d z (p.1 s)) :=
    (measurable_of_countable (d z)).comp ((measurable_pi_apply s).comp measurable_fst)
  have O := measurable_screenObs (ι:=ι) s
  fun_prop

theorem measurableSet_screenCandidates_fiber {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (S : Finset ι) :
    MeasurableSet {p : ScreenSpace ι | screenCandidates d γ r L Z T p.1 p.2=S} := by
  classical
  let V (j : ι) : Set (ScreenSpace ι) := {p | j ∈ Z ∧ screenStat d γ r j p.1 p.2 T < L}
  have VM (j : ι) : MeasurableSet (V j) := by
    by_cases H : j ∈ Z
    · simpa [V,H] using measurableSet_lt (measurable_screenStat d γ r j T) measurable_const
    · simp [V,H]
  let F (j : ι) : Set (ScreenSpace ι) := if j ∈ S then V j else (V j)ᶜ
  have E : {p : ScreenSpace ι | screenCandidates d γ r L Z T p.1 p.2=S} = ⋂ j, F j := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_iInter,Finset.ext_iff,screenCandidates,Finset.mem_filter]
    refine forall_congr' fun j => ?_
    by_cases H : j ∈ S <;> simp [F,V,H]
  rw [E]
  exact MeasurableSet.iInter fun j => by
    unfold F
    split
    · exact VM j
    · exact (VM j).compl

theorem measurable_second_stat {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (η r : ℝ) (j : ι) (T n : ℕ) :
    Measurable (fun p : ScreenSpace ι =>
      oneStreamStat η r (fun t => p.2 j (screenCount T p.1 j+t)) n) := by
  unfold oneStreamStat
  apply Measurable.sub _ measurable_const
  apply Measurable.const_mul _
  apply Finset.measurable_fun_sum
  intro t _
  apply Measurable.sub _ measurable_const
  let f (p : ScreenSpace ι) := screenCount T p.1 j + t
  exact measurable_lookup f (fun k (p : ScreenSpace ι) => p.2 j k)
    (fun k => (((measurable_screenCount j T).comp measurable_fst).add_const t) (measurableSet_singleton k))
    (fun k => by
      have hj : Measurable (fun ω : ι → ℕ → ℝ => ω j) := measurable_pi_apply j
      have hk : Measurable (fun u : ℕ → ℝ => u k) := measurable_pi_apply k
      exact (hk.comp hj).comp measurable_snd)

theorem measurableSet_screen_accept_fixed {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (η r L : ℝ) (T : ℕ) (K : Option ℕ) (S : Finset ι) :
    MeasurableSet {p : ScreenSpace ι | screenCap K S.card ∧ ∀ z ∈ S,
      L ≤ oneStreamStat η r (fun t => p.2 z (screenCount T p.1 z+t)) (screenSecond η L S.card)} := by
  by_cases H : screenCap K S.card
  · simp only [H,true_and]
    let F (z : ι) : Set (ScreenSpace ι) := {p | L ≤ oneStreamStat η r
      (fun t => p.2 z (screenCount T p.1 z+t)) (screenSecond η L S.card)}
    have E : {p : ScreenSpace ι | ∀ z ∈ S, L ≤ oneStreamStat η r
        (fun t => p.2 z (screenCount T p.1 z+t)) (screenSecond η L S.card)} =
        ⋂ z : ι, ⋂ _hz : z ∈ S, F z := by ext p; simp [F]
    rw [E]
    exact MeasurableSet.iInter (fun z => MeasurableSet.iInter fun _hz : z ∈ S =>
      measurableSet_le measurable_const (measurable_second_stat η r z T (screenSecond η L S.card)))
  · simp [H]

theorem measurableSet_screenTester_accept {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ)
    (w : ι → ℝ) (K : Option ℕ) :
    MeasurableSet {p : (screenTester d γ r L Z T w K).Ξ × (ι → ℕ → ℝ) |
      (screenTester d γ r L Z T w K).accept p.1 p.2 = true} := by
  classical
  change MeasurableSet {p : ScreenSpace ι | _}
  let idx (p : ScreenSpace ι) := screenCandidates d γ r L Z T p.1 p.2
  let A (S : Finset ι) : Set (ScreenSpace ι) := {p | screenCap K S.card ∧ ∀ z ∈ S,
      L ≤ oneStreamStat (γ-r) r (fun t => p.2 z (screenCount T p.1 z+t)) (screenSecond (γ-r) L S.card)}
  have E : {p : ScreenSpace ι | (screenTester d γ r L Z T w K).accept p.1 p.2 = true} =
      ⋃ S : Finset ι, {p | idx p = S} ∩ A S := by
    ext p
    simp only [Set.mem_setOf_eq,screenTester,decide_eq_true_eq,Set.mem_iUnion,Set.mem_inter_iff]
    change p ∈ A (idx p) ↔ ∃ S, idx p = S ∧ p ∈ A S
    exact ⟨fun h => ⟨idx p,rfl,h⟩,fun ⟨S,h,e⟩ => h.symm ▸ e⟩
  rw [E]
  exact MeasurableSet.iUnion fun S =>
    (measurableSet_screenCandidates_fiber d γ r L Z T S).inter (measurableSet_screen_accept_fixed _ _ _ _ _ _)

theorem measurable_screenTester_cost {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ)
    (w : ι → ℝ) (K : Option ℕ) :
    Measurable (fun p : (screenTester d γ r L Z T w K).Ξ × (ι → ℕ → ℝ) =>
      ((screenTester d γ r L Z T w K).cost p.1 p.2 : ENNReal)) := by
  classical
  change Measurable (fun p : ScreenSpace ι => ((screenTester d γ r L Z T w K).cost p.1 p.2 : ENNReal))
  refine (measurable_of_countable (fun n : ℕ => (n : ENNReal))).comp ?_
  simp only [RoundTester.cost,screenTester_total]
  refine Finset.measurable_fun_sum _ fun j _ => ((measurable_screenCount j T).comp measurable_fst).add ?_
  simp only [screenTester_counts_second]
  let idx (p : ScreenSpace ι) := screenCandidates d γ r L Z T p.1 p.2
  exact measurable_lookup idx
    (fun S _ => if screenCap K S.card ∧ j ∈ S then screenSecond (γ-r) L S.card else 0)
    (fun S => measurableSet_screenCandidates_fiber d γ r L Z T S) fun _ => measurable_const


end MetricMinTest

end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem stream_slot_ae_unit {ι : Type} (P : Instance ι) (i : ι × ℕ) :
    ∀ᵐ ω ∂streamLaw P, ω i.1 i.2 ∈ Icc (-1:ℝ) 1 := by
  rw [ae_iff]
  change streamLaw P ((fun ω => ω i.1 i.2) ⁻¹' (Icc (-1:ℝ) 1)ᶜ) = 0
  rw [← Measure.map_apply (stream_slot_measurable i) measurableSet_Icc.compl,stream_slot_map]
  exact P.support i.1

theorem stream_all_ae_unit {ι : Type} [Fintype ι] (P : Instance ι) :
    ∀ᵐ ω ∂streamLaw P, ∀ j n, ω j n ∈ Icc (-1:ℝ) 1 :=
  ae_all_iff.2 fun j => ae_all_iff.2 fun n => stream_slot_ae_unit P (j,n)

theorem score_bound_on_unit (a c x v : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    v*score a c x ≤ |v| * (|a| * (1+|c|)+a^2/2) := by
  have B : |x| ≤ 1 := abs_le.mpr hx
  calc
    v*score a c x ≤ |v*score a c x| := le_abs_self _
    _ = _ := abs_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        |score a c x| ≤ |a*(x-c)|+|a^2/2| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a^2/2)]
          gcongr
          exact (abs_sub _ _).trans (by linarith)

theorem measurable_screenMgf_integrand {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r : ℝ) (z : ι) (T : ℕ) (v : ℝ) :
    Measurable (fun p : ScreenSpace ι => Real.exp (v*screenStat d γ r z p.1 p.2 T)) :=
  Real.measurable_exp.comp ((measurable_screenStat d γ r z T).const_mul v)

theorem screenMgf_integrable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r : ℝ) (z : ι) (T : ℕ) (v : ℝ)
    {μ : Measure (ℕ → ι)} [IsProbabilityMeasure μ] (P : Instance ι) :
    Integrable (fun p : ScreenSpace ι => Real.exp (v*screenStat d γ r z p.1 p.2 T)) (μ.prod (streamLaw P)) := by
  let a := screenWeight d γ r z
  let c (j : ι) := r+d z j
  let M := ∑ j : ι, |v| * (|a j| * (1+|c j|)+(a j)^2/2)
  have K : ∀ᵐ p : ScreenSpace ι ∂μ.prod (streamLaw P), ∀ j n, p.2 j n ∈ Icc (-1:ℝ) 1 := by
    apply (Measure.ae_prod_iff_ae_ae ?_).2
    · exact ae_of_all _ fun _ => stream_all_ae_unit P
    · have E : {p : ScreenSpace ι | ∀ j n, p.2 j n ∈ Icc (-1:ℝ) 1} =
          ⋂ j : ι, ⋂ n : ℕ, (fun p : ScreenSpace ι => p.2 j n) ⁻¹' Icc (-1:ℝ) 1 := by
        ext p
        simp
      rw [E]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun n =>
        ((stream_slot_measurable (j,n)).comp measurable_snd) measurableSet_Icc
  apply Integrable.of_mem_Icc (0:ℝ) (Real.exp (T*M))
    (measurable_screenMgf_integrand d γ r z T v).aemeasurable
  filter_upwards [K] with p hp
  refine ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr ?_⟩
  have H (s : ℕ) : v*score (a (p.1 s)) (c (p.1 s)) (screenObs p.1 p.2 s) ≤ M := by
    apply (score_bound_on_unit _ _ _ _ (hp (p.1 s) _)).trans
    exact Finset.single_le_sum (f := fun j => |v| * (|a j| * (1+|c j|)+(a j)^2/2))
      (fun j (_ : j ∈ Finset.univ) => by positivity) (Finset.mem_univ _)
  have E : screenStat d γ r z p.1 p.2 T =
      ∑ s ∈ Finset.range T, score (a (p.1 s)) (c (p.1 s)) (screenObs p.1 p.2 s) := by
    unfold screenStat
    apply Finset.sum_congr rfl
    intro s _
    simp [a,c,score,screenWeight,sub_sub]
  rw [E,Finset.mul_sum]
  calc
    _ ≤ ∑ _s ∈ Finset.range T, M := Finset.sum_le_sum fun s _ => H s
    _ = _ := by simp [nsmul_eq_mul]

theorem drawLaw_integral {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (w f : ι → ℝ) (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j) :
    (∫ j, f j ∂drawLaw w) = ∑ j, (w j/(∑ i,w i))*f j := by
  unfold drawLaw
  rw [integral_finsetSum_measure]
  · simp [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (div_nonneg (h0 _) hW.le)]
  · intro j _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem screen_seed_mgf {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ r v : ℝ)
    (z : ι) (T : ℕ) (I : ℕ → ι) (P : Instance ι) :
    (∫ ω, Real.exp (v*screenStat d γ r z I ω T) ∂streamLaw P) =
      ∏ s : Fin T, ∫ x, Real.exp (v*score (screenWeight d γ r z (I s))
        (r+d z (I s)) x) ∂P.law (I s) := by
  let g (s : Fin T) (x : ℝ) := Real.exp
    (v*score (screenWeight d γ r z (I s)) (r+d z (I s)) x)
  have E (ω : ι → ℕ → ℝ) :
      Real.exp (v*screenStat d γ r z I ω T) = ∏ s : Fin T, g s (screenObs I ω s) := by
    unfold screenStat g
    rw [Finset.mul_sum,←Fin.sum_univ_eq_sum_range,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro s _
    simp [score,screenWeight,sub_sub]
  simp_rw [E]
  apply stream_slots_integral_prod P (fun s : Fin T => roundOneSlot I s)
  · exact (roundOneSlot_injective I).comp Fin.val_injective
  · intro s
    unfold g score
    fun_prop

theorem draws_integral_prod {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {μ : Measure ι} [IsProbabilityMeasure μ] (f : ι → ℝ) (T : ℕ) :
    (∫ I : ℕ → ι, (∏ s : Fin T, f (I s)) ∂Measure.infinitePi (fun _ : ℕ => μ)) =
      (∫ x, f x ∂μ)^T := by
  let D := Measure.infinitePi (fun _ : ℕ => μ)
  have H := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ x => x)
    (fun _ => measurable_id)
  have J := (H.precomp (Fin.val_injective (n:=T))).integral_fun_prod_comp
    (f := fun _ => f) (fun s => (measurable_pi_apply (s:ℕ)).aemeasurable)
    (fun _ => (measurable_of_countable f).aestronglyMeasurable)
  rw [J]
  have E (s : Fin T) : (∫ I : ℕ → ι, f (I s) ∂D) = ∫ x, f x ∂μ := by
    rw [← integral_map (measurable_pi_apply (s:ℕ)).aemeasurable (measurable_of_countable f).aestronglyMeasurable]
    rw [Measure.infinitePi_map_eval]
  change (∏ s : Fin T, ∫ I : ℕ → ι, f (I s) ∂D) = _
  simp_rw [E]
  simp

theorem screen_joint_mgf {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r v : ℝ) (z : ι) (T : ℕ)
    (w : ι → ℝ) (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j) (P : Instance ι) :
    (∫ p : ScreenSpace ι, Real.exp (v*screenStat d γ r z p.1 p.2 T)
        ∂(Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P)) =
      (∑ j,(w j/(∑ i,w i))*(∫ x, Real.exp (v*score (screenWeight d γ r z j)
        (r+d z j) x) ∂P.law j))^T := by
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w h0 hW
  rw [integral_prod _ (screenMgf_integrable d γ r z T v P)]
  simp_rw [screen_seed_mgf]
  let f (j : ι) := ∫ x, Real.exp (v*score (screenWeight d γ r z j) (r+d z j) x) ∂P.law j
  change (∫ I : ℕ → ι, ∏ s : Fin T, f (I s) ∂Measure.infinitePi (fun _ : ℕ => drawLaw w)) =
    (∑ j,(w j/(∑ i,w i))*f j)^T
  rw [draws_integral_prod f T,drawLaw_integral w f h0 hW]

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

noncomputable def screeningLaw {ι : Type} [Fintype ι] [MeasurableSpace ι] (w : ι → ℝ)
    (P : Instance ι) : Measure (ScreenSpace ι) :=
  (Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P)

theorem screeningLaw_probability {ι : Type} [Fintype ι] [MeasurableSpace ι] (w : ι → ℝ)
    (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j) (P : Instance ι) :
    IsProbabilityMeasure (screeningLaw w P) := by
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w h0 hW
  unfold screeningLaw
  infer_instance

theorem screening_null_tail {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r L : ℝ) (z : ι) (T : ℕ)
    (w : ι → ℝ) (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j)
    (P : Instance ι) (hp : InClass d P) (hz : P.mean z ≤ r) :
    (screeningLaw w P) {p | L ≤ screenStat d γ r z p.1 p.2 T} ≤ ENNReal.ofReal (Real.exp (-L)) := by
  let μ := screeningLaw w P
  letI : IsProbabilityMeasure μ := screeningLaw_probability w h0 hW P
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w h0 hW
  let X (p : ScreenSpace ι) := screenStat d γ r z p.1 p.2 T
  have E : (∑ j,(w j/(∑ i,w i))*(∫ x, Real.exp (score (screenWeight d γ r z j)
      (r+d z j) x) ∂P.law j)) ≤ 1 := by
    calc
      _ ≤ ∑ j,w j/(∑ i,w i) := Finset.sum_le_sum fun j _ => by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (screen_row_null d γ r hp hz j)
          (div_nonneg (h0 j) hW.le)
      _ = 1 := by rw [←Finset.sum_div,div_self hW.ne']
  have F : 0 ≤ ∑ j,(w j/(∑ i,w i))*(∫ x, Real.exp (score (screenWeight d γ r z j)
      (r+d z j) x) ∂P.law j) := by
    exact Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg (h0 j) hW.le)
      (integral_nonneg fun _ => (Real.exp_pos _).le)
  have C : mgf X μ 1 ≤ 1 := by
    change (∫ p : ScreenSpace ι, Real.exp (1*screenStat d γ r z p.1 p.2 T)
        ∂(Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P)) ≤ 1
    rw [screen_joint_mgf d γ r 1 z T w h0 hW P]
    simp only [one_mul]
    simpa using pow_le_pow_left₀ F E T
  have I : Integrable (fun p => Real.exp (1*X p)) μ := screenMgf_integrable d γ r z T 1 P
  have H := measure_ge_le_exp_mul_mgf (X:=X) L (by norm_num : (0:ℝ) ≤ 1) I
  have Q : μ.real {p | L ≤ X p} ≤ Real.exp (-L) := calc
    _ ≤ Real.exp (-1*L)*mgf X μ 1 := H
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left C (Real.exp_pos (-1*L)).le
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
    using ENNReal.ofReal_le_ofReal Q

theorem screening_positive_tail {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ r : ℝ} (hγ : γ ≤ 1/4) (hr : 0 ≤ r) (L : ℝ) (z : ι) (T : ℕ)
    (w : ι → ℝ) (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j)
    (hZ : 1 ≤ ∑ j,w j*(screenWeight d γ r z j)^2)
    (P : Instance ι) (hp : IsPositive d γ P) :
    (screeningLaw w P) {p | screenStat d γ r z p.1 p.2 T < L} ≤
      ENNReal.ofReal (Real.exp (L/2-(T:ℝ)/(16*(∑ j,w j)))) := by
  let μ := screeningLaw w P
  let W := ∑ j,w j
  letI : IsProbabilityMeasure μ := screeningLaw_probability w h0 hW P
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w h0 hW
  let X (p : ScreenSpace ι) := screenStat d γ r z p.1 p.2 T
  let f (j : ι) := ∫ x, Real.exp ((-1/2)*score (screenWeight d γ r z j) (r+d z j) x) ∂P.law j
  have fB (j : ι) : f j ≤ 1-(screenWeight d γ r z j)^2/16 := by
    have H := screen_row_positive hd hγ hr hp z j
    have E (x : ℝ) : -score (screenWeight d γ r z j) (r+d z j) x/2 =
        (-1/2)*score (screenWeight d γ r z j) (r+d z j) x := by ring
    simp_rw [E] at H
    exact H
  have av := weighted_average_screen_row w (screenWeight d γ r z) f h0 hW fB hZ
  have av0 : 0 ≤ ∑ j,(w j/W)*f j := Finset.sum_nonneg fun j _ =>
    mul_nonneg (div_nonneg (h0 j) hW.le) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have MG : mgf X μ (-1/2) ≤ Real.exp (-(T:ℝ)/(16*W)) := by
    change (∫ p : ScreenSpace ι, Real.exp ((-1/2)*screenStat d γ r z p.1 p.2 T)
        ∂(Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P)) ≤ _
    rw [screen_joint_mgf d γ r (-1/2) z T w h0 hW P]
    calc
      _ ≤ (Real.exp (-(16*W)⁻¹))^T := pow_le_pow_left₀ av0 av T
      _ = _ := by rw [←Real.exp_nat_mul]; congr 1; simp [div_eq_mul_inv]
  have I : Integrable (fun p => Real.exp ((-1/2)*X p)) μ := screenMgf_integrable d γ r z T (-1/2) P
  have H := measure_le_le_exp_mul_mgf (X:=X) L (by norm_num : (-1/2:ℝ) ≤ 0) I
  have Q : μ.real {p | X p < L} ≤ Real.exp (L/2-(T:ℝ)/(16*W)) := calc
    _ ≤ μ.real {p | X p ≤ L} := by
      refine measureReal_mono ?_ (measure_ne_top μ _)
      intro p h
      change X p ≤ L
      exact le_of_lt (show X p < L from h)
    _ ≤ Real.exp (-(-1/2)*L)*mgf X μ (-1/2) := H
    _ ≤ Real.exp (-(-1/2)*L)*Real.exp (-(T:ℝ)/(16*W)) :=
      mul_le_mul_of_nonneg_left MG (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; ring_nf
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
    using ENNReal.ofReal_le_ofReal Q

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem one_stream_score_sum {ι : Type} (j : ι) (η r : ℝ) (start n : ℕ) (ω : ι → ℕ → ℝ) :
    oneStreamStat η r (fun t => ω j (start+t)) n =
      ∑ t : Fin n, score η r (ω j (start+t)) := by
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => score η r (ω j (start+t))) n]
  unfold oneStreamStat score
  conv_rhs => rw [Finset.sum_sub_distrib,←Finset.mul_sum]
  simp [nsmul_eq_mul]
  ring

theorem one_stream_stack_measurable {ι : Type} (j : ι) (η r : ℝ) (start n : ℕ) :
    Measurable (fun ω : ι → ℕ → ℝ => oneStreamStat η r (fun t => ω j (start+t)) n) := by
  simp_rw [one_stream_score_sum]
  apply Finset.measurable_fun_sum
  intro t _
  have M := stream_slot_measurable (j,start+(t:ℕ))
  unfold score
  fun_prop

theorem one_stream_mgf_integrable {ι : Type} (P : Instance ι) (j : ι) (η r v : ℝ) (start n : ℕ) :
    Integrable (fun ω : ι → ℕ → ℝ => Real.exp (v*oneStreamStat η r (fun t => ω j (start+t)) n))
      (streamLaw P) := by
  let C := |v| * (|η| * (1+|r|)+η^2/2)
  have H : ∀ᵐ ω : ι → ℕ → ℝ ∂streamLaw P, ∀ t : Fin n, ω j (start+t) ∈ Icc (-1:ℝ) 1 :=
    ae_all_iff.2 fun t => stream_slot_ae_unit P (j,start+t)
  apply Integrable.of_mem_Icc (0:ℝ) (Real.exp (n*C))
    (Real.measurable_exp.comp ((one_stream_stack_measurable j η r start n).const_mul v)).aemeasurable
  filter_upwards [H] with ω ho
  refine ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr ?_⟩
  change v*oneStreamStat η r (fun t => ω j (start+t)) n ≤ (n:ℝ)*C
  rw [one_stream_score_sum,Finset.mul_sum]
  calc
    _ ≤ ∑ t : Fin n,C := Finset.sum_le_sum fun t _ => score_bound_on_unit _ _ _ _ (ho t)
    _ = _ := by simp [nsmul_eq_mul]

theorem one_stream_mgf {ι : Type} (P : Instance ι) (j : ι) (η r v : ℝ) (start n : ℕ) :
    (∫ ω : ι → ℕ → ℝ, Real.exp (v*oneStreamStat η r (fun t => ω j (start+t)) n)
      ∂streamLaw P) = (∫ x, Real.exp (v*score η r x) ∂P.law j)^n := by
  simp_rw [one_stream_score_sum,Finset.mul_sum,Real.exp_sum]
  let slot (t : Fin n) : ι × ℕ := (j,start+t)
  have inj : Function.Injective slot := by
    intro a b h
    apply Fin.ext
    have H := congrArg Prod.snd h
    change start+a.val = start+b.val at H
    omega
  have E := stream_slots_integral_prod P slot inj (fun _ x => Real.exp (v*score η r x))
    (fun _ => by unfold score; fun_prop)
  change (∫ ω, ∏ t : Fin n, Real.exp (v*score η r (ω (slot t).1 (slot t).2)) ∂streamLaw P) = _
  rw [E]
  simp [slot]

theorem one_stream_null_tail {ι : Type} (P : Instance ι) (j : ι) {η r : ℝ} (L : ℝ)
    (hη : 0 ≤ η) (hm : P.mean j ≤ r) (start n : ℕ) :
    streamLaw P {ω | L ≤ oneStreamStat η r (fun t => ω j (start+t)) n} ≤
      ENNReal.ofReal (Real.exp (-L)) := by
  let X (ω : ι → ℕ → ℝ) := oneStreamStat η r (fun t => ω j (start+t)) n
  have H := measure_ge_le_exp_mul_mgf (X:=X) L (by norm_num : (0:ℝ) ≤ 1)
    (one_stream_mgf_integrable P j η r 1 start n)
  have C : mgf X (streamLaw P) 1 ≤ 1 := by
    unfold mgf X
    rw [one_stream_mgf]
    simp only [one_mul]
    simpa using pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) (score_law_null P j hη hm) n
  have Q : (streamLaw P).real {ω | L ≤ X ω} ≤ Real.exp (-L) := calc
    _ ≤ Real.exp (-1*L)*mgf X (streamLaw P) 1 := H
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left C (Real.exp_pos (-1*L)).le
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top (streamLaw P) _)]
    using ENNReal.ofReal_le_ofReal Q

theorem one_stream_positive_tail {ι : Type} (P : Instance ι) (j : ι) {η r : ℝ} (L : ℝ)
    (hη : 0 ≤ η) (hm : r+η ≤ P.mean j) (start n : ℕ) :
    streamLaw P {ω | oneStreamStat η r (fun t => ω j (start+t)) n < L} ≤
      ENNReal.ofReal (Real.exp (L/2-(n:ℝ)*η^2/8)) := by
  let X (ω : ι → ℕ → ℝ) := oneStreamStat η r (fun t => ω j (start+t)) n
  have H := measure_le_le_exp_mul_mgf (X:=X) L (by norm_num : (-1/2:ℝ) ≤ 0)
    (one_stream_mgf_integrable P j η r (-1/2) start n)
  have C : mgf X (streamLaw P) (-1/2) ≤ Real.exp (-(n:ℝ)*η^2/8) := by
    unfold mgf X
    rw [one_stream_mgf]
    have E (x : ℝ) : -score η r x/2 = (-1/2)*score η r x := by ring
    have R := score_law_positive P j hη hm
    simp_rw [E] at R
    apply (pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) R n).trans_eq
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  have Q : (streamLaw P).real {ω | X ω < L} ≤ Real.exp (L/2-(n:ℝ)*η^2/8) := calc
    _ ≤ (streamLaw P).real {ω | X ω ≤ L} := by
      refine measureReal_mono ?_ (measure_ne_top (streamLaw P) _)
      intro p h
      change X p ≤ L
      exact le_of_lt (show X p < L from h)
    _ ≤ Real.exp (-(-1/2)*L)*mgf X (streamLaw P) (-1/2) := H
    _ ≤ Real.exp (-(-1/2)*L)*Real.exp (-(n:ℝ)*η^2/8) :=
      mul_le_mul_of_nonneg_left C (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; ring_nf
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top (streamLaw P) _)]
    using ENNReal.ofReal_le_ofReal Q

theorem screenSecond_positive_budget {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L)
    {M : ℕ} (hM : 0 < M) :
    L/2-(screenSecond η L M:ℝ)*η^2/8 ≤ -L-Real.log (M:ℝ) := by
  have p : 0 < η^2 := by positivity
  have E : 32*(η^2)⁻¹*(L+Real.log (M:ℝ)) ≤ (screenSecond η L M:ℝ) := Nat.le_ceil _
  have F := mul_le_mul_of_nonneg_right E p.le
  have J : 32*(η^2)⁻¹*(L+Real.log (M:ℝ))*η^2 = 32*(L+Real.log (M:ℝ)) := by
    field_simp [p.ne']
  rw [J] at F
  have K : 0 ≤ Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  linarith

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem screening_fresh_independence {ι : Type} [DecidableEq ι] (P : Instance ι)
    (I : ℕ → ι) (T : ℕ) (z : ι) (n : ℕ) :
    IndepFun (fun ω : ι → ℕ → ℝ => fun s : Fin T => screenObs I ω s)
      (fun ω : ι → ℕ → ℝ => fun t : Fin n => ω z (screenCount T I z+t)) (streamLaw P) := by
  classical
  let f (s : Fin T) := roundOneSlot I s
  let g (t : Fin n) : ι × ℕ := (z,screenCount T I z+t)
  let A := Finset.univ.image f
  let B := Finset.univ.image g
  have H : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu hb
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨t,_,Q⟩ := Finset.mem_image.mp hb
    exact roundOneSlot_separated I s.isLt (show screenCount T I z ≤ screenCount T I z+t by omega)
      Q.symm
  have F := (stream_slot_indep P).indepFun_finset A B H stream_slot_measurable
  let a (x : A → ℝ) (s : Fin T) := x ⟨f s, Finset.mem_image_of_mem f (Finset.mem_univ s)⟩
  let b (x : B → ℝ) (t : Fin n) := x ⟨g t, Finset.mem_image_of_mem g (Finset.mem_univ t)⟩
  have ma : Measurable a := measurable_pi_lambda _ fun s => measurable_pi_apply _
  have mb : Measurable b := measurable_pi_lambda _ fun t => measurable_pi_apply _
  exact F.comp ma mb

noncomputable def screeningVectorStat {ι : Type} (d : ι → ι → ℝ) (γ r : ℝ)
    (z : ι) (I : ℕ → ι) {T : ℕ} (x : Fin T → ℝ) : ℝ :=
  ∑ s : Fin T, score (screenWeight d γ r z (I s)) (r+d z (I s)) (x s)

theorem screeningVectorStat_eq {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ r : ℝ)
    (z : ι) (I : ℕ → ι) (T : ℕ) (ω : ι → ℕ → ℝ) :
    screeningVectorStat d γ r z I (fun s : Fin T => screenObs I ω s) = screenStat d γ r z I ω T := by
  unfold screeningVectorStat screenStat
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => score (screenWeight d γ r z (I t)) (r+d z (I t)) (screenObs I ω t)) T]
  apply Finset.sum_congr rfl
  intro s _
  simp [score,screenWeight,sub_sub]

theorem screeningVectorStat_measurable {ι : Type} (d : ι → ι → ℝ) (γ r : ℝ)
    (z : ι) (I : ℕ → ι) (T : ℕ) :
    Measurable (screeningVectorStat d γ r z I (T:=T)) := by
  unfold screeningVectorStat
  apply Finset.measurable_fun_sum
  intro s _
  have h : Measurable (fun x : Fin T → ℝ => x s) := measurable_pi_apply s
  unfold score
  fun_prop

theorem measurableSet_filter_eq {ι α : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (Z S : Finset ι) (q : ι → α → Prop) [∀ x : α, DecidablePred (fun j => q j x)]
    (hm : ∀ j, MeasurableSet {x | q j x}) :
    MeasurableSet {x | Z.filter (fun j => q j x) = S} := by
  classical
  let V (j : ι) : Set α := if j ∈ Z then {x | q j x} else ∅
  have VM (j : ι) : MeasurableSet (V j) := by
    unfold V
    split
    · exact hm j
    · exact MeasurableSet.empty
  let F (j : ι) : Set α := if j ∈ S then V j else (V j)ᶜ
  have E : {x | Z.filter (fun j => q j x)=S} = ⋂ j, F j := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Finset.ext_iff,Finset.mem_filter]
    refine forall_congr' fun j => ?_
    by_cases H : j ∈ S <;> by_cases J : j ∈ Z <;> simp [F,V,H,J]
  rw [E]
  exact MeasurableSet.iInter fun j => by
    unfold F
    split
    · exact VM j
    · exact (VM j).compl

theorem candidates_second_factor {ι : Type} [Fintype ι] [DecidableEq ι] (P : Instance ι)
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z S : Finset ι) (T : ℕ) (I : ℕ → ι)
    (z : ι) (n : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    streamLaw P ({ω | screenCandidates d γ r L Z T I ω=S} ∩
      {ω | oneStreamStat (γ-r) r (fun t => ω z (screenCount T I z+t)) n ∈ A}) =
      streamLaw P {ω | screenCandidates d γ r L Z T I ω=S} *
      streamLaw P {ω | oneStreamStat (γ-r) r (fun t => ω z (screenCount T I z+t)) n ∈ A} := by
  classical
  let f (ω : ι → ℕ → ℝ) (s : Fin T) := screenObs I ω s
  let g (ω : ι → ℕ → ℝ) (t : Fin n) := ω z (screenCount T I z+t)
  let V : Set (Fin T → ℝ) :=
    {x | Z.filter (fun j => screeningVectorStat d γ r j I x < L)=S}
  let y (x : Fin n → ℝ) := ∑ t : Fin n, score (γ-r) r (x t)
  have my : Measurable y := by
    apply Finset.measurable_fun_sum
    intro t _
    have E : Measurable (fun x : Fin n → ℝ => x t) := measurable_pi_apply t
    unfold score
    fun_prop
  have hV : MeasurableSet V := measurableSet_filter_eq Z S _ (fun j =>
    measurableSet_lt (screeningVectorStat_measurable d γ r j I T) measurable_const)
  have F : {ω | screenCandidates d γ r L Z T I ω=S} = f ⁻¹' V := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,V,f,screenCandidates,screeningVectorStat_eq]
  have G : {ω | oneStreamStat (γ-r) r (fun t => ω z (screenCount T I z+t)) n ∈ A} =
      g ⁻¹' (y ⁻¹' A) := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,g,y,one_stream_score_sum]
  rw [F,G]
  exact (screening_fresh_independence P I T z n).measure_inter_preimage_eq_mul V (y ⁻¹' A) hV (my hA)

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

noncomputable def stoppedVector (B : ENNReal) : (n : ℕ) → (Fin n → ENNReal) → ENNReal
  | 0 => fun _ => 1
  | n+1 => fun x =>
    let y := stoppedVector B n (fun i => x i.castSucc)
    if B≤ y then y else y*x (Fin.last n)

theorem stoppedVector_measurable (B : ENNReal) (n : ℕ) : Measurable (stoppedVector B n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let F (x : Fin (n+1) → ENNReal) (i : Fin n) := x i.castSucc
    have H : Measurable F := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    exact (ih.comp H).ite (measurableSet_le measurable_const (ih.comp H))
      ((ih.comp H).mul (measurable_pi_apply (Fin.last n)))

theorem stoppedProduct_as_vector {Ω : Type} (B : ENNReal) (x : ℕ → Ω → ENNReal) (ω : Ω)
    (n : ℕ) : stoppedProduct B x n ω=stoppedVector B n (fun t => x t ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stoppedProduct,stoppedVector,Fin.val_castSucc,Fin.val_last,←ih]

noncomputable def screenPulse {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ : ℝ)
    (z : ι) (I : ℕ → ι) (s : ℕ) (ω : ι → ℕ → ℝ) : ENNReal :=
  ENNReal.ofReal (Real.exp (score (screenWeight d γ 0 z (I s)) (d z (I s)) (screenObs I ω s)))

theorem screenPulse_measurable {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ : ℝ)
    (z : ι) (I : ℕ → ι) (s : ℕ) : Measurable (screenPulse d γ z I s) := by
  have H := stream_slot_measurable (roundOneSlot I s)
  change Measurable (fun ω : ι → ℕ → ℝ => ω (I s) (screenCount s I (I s))) at H
  unfold screenPulse score screenObs
  change Measurable (fun ω : ι → ℕ → ℝ => ENNReal.ofReal
    (Real.exp (screenWeight d γ 0 z (I s)*(ω (I s) (screenCount s I (I s))-d z (I s))
      -(screenWeight d γ 0 z (I s))^2/2)))
  fun_prop

theorem screenPulse_product {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ : ℝ)
    (z : ι) (I : ℕ → ι) (ω : ι → ℕ → ℝ) (n : ℕ) :
    (∏ t ∈ Finset.range n, screenPulse d γ z I t ω) =
      ENNReal.ofReal (Real.exp (screenStat d γ 0 z I ω n)) := by
  induction n with
  | zero => simp [screenStat]
  | succ n ih =>
    rw [Finset.prod_range_succ,ih,screenPulse,←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
    simp [score,screenWeight,screenStat,Finset.sum_range_succ] <;> ring_nf

theorem screenPulse_null_mean {ι : Type} [DecidableEq ι] {d : ι → ι → ℝ} (γ : ℝ)
    {z : ι} (I : ℕ → ι) (s : ℕ) (P : Instance ι) (hp : InClass d P) (hz : P.mean z ≤ 0) :
    (∫⁻ ω, screenPulse d γ z I s ω ∂streamLaw P) ≤ 1 := by
  let j := I s
  let a := screenWeight d γ 0 z j
  let c := d z j
  let f (x : ℝ) := Real.exp (score a c x)
  let Y (ω : ι → ℕ → ℝ) := ω j (screenCount s I j)
  have fM : Measurable f := by unfold f score; fun_prop
  have YM : Measurable Y := stream_slot_measurable (j,screenCount s I j)
  have FI : Integrable f (P.law j) := by
    simpa only [one_mul,f] using (score_law_exp_upper P j a c 1).1
  have FL : (∫ x, f x ∂P.law j) ≤ 1 := by
    apply score_law_null P j (le_max_right _ _)
    simpa [c] using screen_null_center d hp hz j
  change (∫⁻ ω, ENNReal.ofReal (f (Y ω)) ∂streamLaw P) ≤ 1
  rw [←lintegral_map fM.ennreal_ofReal YM]
  have DY : (streamLaw P).map Y=P.law j := stream_slot_map P (j,screenCount s I j)
  rw [DY,←ofReal_integral_eq_lintegral_ofReal FI (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal FL

theorem stopped_screenPulse_indep {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ : ℝ)
    (z : ι) (I : ℕ → ι) (P : Instance ι) (B : ENNReal) (n : ℕ) :
    IndepFun (stoppedProduct B (screenPulse d γ z I) n) (screenPulse d γ z I n) (streamLaw P) := by
  let f (t : ℕ) (x : ℝ) := ENNReal.ofReal (Real.exp (score (screenWeight d γ 0 z (I t)) (d z (I t)) x))
  let a (x : Fin n → ℝ) := stoppedVector B n (fun t => f t (x t))
  let b (x : Fin 1 → ℝ) := f n (x 0)
  have fM (t : ℕ) : Measurable (f t) := by unfold f score; fun_prop
  have aM : Measurable a := (stoppedVector_measurable B n).comp
      (measurable_pi_lambda _ fun t => (fM t).comp (measurable_pi_apply t))
  have bM : Measurable b := (fM n).comp (measurable_pi_apply 0)
  have H := (screening_fresh_independence P I n (I n) 1).comp aM bM
  convert H using 1
  · funext ω
    rw [stoppedProduct_as_vector]
    rfl
  · funext ω
    change f n (screenObs I ω n) = f n (ω (I n) (screenCount n I (I n)+0))
    rw [add_zero]
    rfl

theorem shared_fixed_seed_null_crossing {ι : Type} [DecidableEq ι] {d : ι → ι → ℝ} (γ L : ℝ)
    {z : ι} (I : ℕ → ι) (N : ℕ) (P : Instance ι) (hp : InClass d P) (hz : P.mean z ≤ 0) :
    streamLaw P {ω | ∃ t ≤ N, L≤ screenStat d γ 0 z I ω t} ≤ ENNReal.ofReal (Real.exp (-L)) := by
  let B := ENNReal.ofReal (Real.exp L)
  have hB : 0 < B := ENNReal.ofReal_pos.mpr (Real.exp_pos L)
  have E := finite_product_crossing (μ:=streamLaw P) B hB.ne' ENNReal.ofReal_ne_top
    (screenPulse_measurable d γ z I) (fun n => screenPulse_null_mean γ I n P hp hz)
    (stopped_screenPulse_indep d γ z I P B) N
  refine (measure_mono (t:={ω | ∃ t≤ N,B≤ ∏ j ∈ Finset.range t,screenPulse d γ z I j ω}) ?_).trans ?_
  · intro ω h
    obtain ⟨t,ht,hs⟩ := h
    refine ⟨t,ht,?_⟩
    rw [screenPulse_product]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hs)
  · refine E.trans_eq ?_
    unfold B
    rw [←ENNReal.ofReal_one,←ENNReal.ofReal_div_of_pos (Real.exp_pos L),one_div,Real.exp_neg]

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem weighted_total_pos {ι : Type} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (a : ι → ι → ℝ) (h0 : ∀ j, 0 ≤ w j)
    (h : ∀ i, 1 ≤ ∑ j,w j*a i j) : 0 < ∑ j,w j := by
  classical
  by_contra! R
  let i : ι := Classical.choice inferInstance
  have E (j : ι) : w j=0 := by
    have H := Finset.single_le_sum (f:=w) (fun k _ => h0 k) (Finset.mem_univ j)
    exact le_antisymm (H.trans R) (h0 j)
  have F := h i
  norm_num [E] at F

theorem compact_cover_minimum {ι : Type} [Fintype ι] (a : ι → ι → ℝ)
    (w0 : ι → ℝ) (h0 : ∀ j, 0≤ w0 j) (hf : ∀ i, 1≤ ∑ j,w0 j*a i j) :
    ∃ w : ι → ℝ, (∀ j, 0≤ w j) ∧ (∀ i, 1≤ ∑ j,w j*a i j) ∧
      ∑ j,w j = sInf {y : ℝ | ∃ u : ι → ℝ, (∀ j, 0≤ u j) ∧ (∑ j,u j)=y ∧
        ∀ i, 1≤ ∑ j,u j*a i j} := by
  classical
  let X := ι → ℝ
  let cost (w : X) := ∑ j,w j
  let feasible (w : X) : Prop := (∀ j, 0≤ w j) ∧ ∀ i, 1≤ ∑ j,w j*a i j
  let F : Set X := {w | feasible w}
  let K : Set X := Icc (fun _ => 0) (fun _ => cost w0) ∩ F
  have B (w : X) (hw : ∀ j, 0≤ w j) (j : ι) : w j ≤ cost w :=
    Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ j)
  have K0 : w0 ∈ K := ⟨⟨h0,B w0 h0⟩,h0,hf⟩
  have closedF : IsClosed F := by
    have E : F = (⋂ j : ι, {w : X | 0 ≤ w j}) ∩ (⋂ i : ι, {w : X | 1 ≤ ∑ j,w j*a i j}) := by
      ext w
      simp [F,feasible]
    rw [E]
    refine (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_iInter fun i => isClosed_le continuous_const ?_)
    exact continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const
  have compactK : IsCompact K := isCompact_Icc.inter_right closedF
  have C : Continuous cost := continuous_finset_sum _ fun j _ => continuous_apply j
  obtain ⟨v,hv,hmin⟩ := compactK.exists_isMinOn ⟨w0,K0⟩ C.continuousOn
  have v0 : ∀ j, 0≤ v j := hv.2.1
  have vf : ∀ i, 1≤ ∑ j,v j*a i j := hv.2.2
  have LB (w : X) (hw : feasible w) : cost v ≤ cost w := by
    by_cases H : cost w ≤ cost w0
    · exact hmin ⟨⟨hw.1,fun j => (B w hw.1 j).trans H⟩,hw⟩
    · exact (hmin K0).trans (le_of_not_ge H)
  let A : Set ℝ := {y | ∃ u : X, (∀ j, 0≤ u j) ∧ cost u=y ∧ ∀ i, 1≤ ∑ j,u j*a i j}
  have vA : cost v ∈ A := ⟨v,v0,rfl,vf⟩
  have bdd : BddBelow A := ⟨cost v, by
    rintro y ⟨u,hu,rfl,hfu⟩
    exact LB u ⟨hu,hfu⟩⟩
  refine ⟨v,v0,vf,?_⟩
  change cost v = sInf A
  exact le_antisymm (le_csInf ⟨_,vA⟩ (by rintro _ ⟨u,hu,rfl,hfu⟩; exact LB u ⟨hu,hfu⟩)) (csInf_le bdd vA)

theorem infoWorkload_attained {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ w : ι → ℝ, (∀ j, 0≤ w j) ∧ (∀ i, 1≤ ∑ j,w j*(max (γ-d i j) 0)^2) ∧
      ∑ j,w j = infoWorkload d γ := by
  classical
  let a (i j : ι) := (max (γ-d i j) 0)^2
  let w (_ : ι) := (γ^2)⁻¹
  have wp (j : ι) : 0≤ w j := by unfold w; positivity
  have E (i : ι) : w i*a i i=1 := by
    unfold w a
    rw [hd.1 i, sub_zero, max_eq_left hγ.le,inv_mul_cancel₀ (pow_ne_zero _ hγ.ne')]
  have F (i : ι) : 1≤ ∑ j,w j*a i j := by
    rw [←E i]
    exact Finset.single_le_sum (f:=fun j => w j*a i j)
      (fun j (_ : j∈Finset.univ) => mul_nonneg (wp j) (by unfold a; positivity))
      (Finset.mem_univ i)
  exact compact_cover_minimum a w wp F

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem measure_le_partition {α κ : Type} [MeasurableSpace α] [Countable κ]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → κ) (hm : ∀ k, MeasurableSet {x | f x=k})
    (E : Set α) (b : ENNReal)
    (h : ∀ k, μ (E ∩ {x | f x=k}) ≤ μ {x | f x=k} * b) : μ E ≤ b := by
  let V (k : κ) : Set α := {x | f x=k}
  have U : (⋃ k, V k) = univ := by ext x; simp [V]
  have P : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro i j he
    exact Set.disjoint_left.mpr fun x (hi : f x=i) (hj : f x=j) => he (hi.symm.trans hj)
  have EU : E = ⋃ k, E ∩ V k := by ext x; simp [V]
  calc
    μ E = μ (⋃ k, E ∩ V k) := congrArg (fun s => μ s) EU
    _ ≤ ∑' k, μ (E ∩ V k) := measure_iUnion_le _
    _ ≤ ∑' k, μ (V k)*b := ENNReal.tsum_le_tsum h
    _ = _ := by
      rw [ENNReal.tsum_mul_right,← measure_iUnion P hm,U,measure_univ,one_mul]

theorem cases_with_candidate_fiber {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ)
    (A : Finset ι → Set (ScreenSpace ι)) (ha : ∀ S, MeasurableSet (A S)) :
    MeasurableSet {p : ScreenSpace ι | p ∈ A (screenCandidates d γ r L Z T p.1 p.2)} := by
  have E : {p : ScreenSpace ι | p ∈ A (screenCandidates d γ r L Z T p.1 p.2)} =
      ⋃ S : Finset ι, {p : ScreenSpace ι | screenCandidates d γ r L Z T p.1 p.2=S} ∩ A S := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,eq,h⟩ => eq.symm ▸ h⟩
  rw [E]
  exact MeasurableSet.iUnion fun S =>
    (measurableSet_screenCandidates_fiber d γ r L Z T S).inter (ha S)

theorem section_bound_to_prod {ι : Type} [Fintype ι] [MeasurableSpace ι]
    (w : ι → ℝ) (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j) (P : Instance ι)
    {E : Set (ScreenSpace ι)} (hE : MeasurableSet E) (b : ENNReal)
    (h : ∀ I : ℕ → ι, streamLaw P {ω | (I,ω) ∈ E} ≤ b) :
    screeningLaw w P E ≤ b := by
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w h0 hW
  unfold screeningLaw
  rw [Measure.prod_apply hE]
  calc
    _ ≤ ∫⁻ _ : ℕ → ι,b ∂Measure.infinitePi (fun _ : ℕ => drawLaw w) := lintegral_mono h
    _ = _ := by simp

theorem second_selected_positive {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) {γ r L : ℝ}
    (hη : r < γ) (hL : 0 ≤ L) (Z : Finset ι) (T : ℕ) (w : ι → ℝ)
    (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j) (P : Instance ι) (hp : IsPositive d γ P) :
    screeningLaw w P {p | let S := screenCandidates d γ r L Z T p.1 p.2
      ∃ z ∈ S, oneStreamStat (γ-r) r (fun t => p.2 z (screenCount T p.1 z+t))
        (screenSecond (γ-r) L S.card) < L} ≤ ENNReal.ofReal (Real.exp (-L)) := by
  classical
  let A (S : Finset ι) : Set (ScreenSpace ι) := {p | ∃ z ∈ S,
    oneStreamStat (γ-r) r (fun t => p.2 z (screenCount T p.1 z+t)) (screenSecond (γ-r) L S.card) < L}
  have AM (S : Finset ι) : MeasurableSet (A S) := by
    have E : A S = ⋃ z : ι, ⋃ _hz : z ∈ S,
        {p : ScreenSpace ι | oneStreamStat (γ-r) r (fun t => p.2 z (screenCount T p.1 z+t))
          (screenSecond (γ-r) L S.card) < L} := by ext p; simp [A]
    rw [E]
    exact MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun _ : z ∈ S =>
      measurableSet_lt (measurable_second_stat _ _ z T _) measurable_const
  apply section_bound_to_prod w h0 hW P (cases_with_candidate_fiber d γ r L Z T A AM)
  intro I
  let f := screenCandidates d γ r L Z T I
  let E : Set (ι → ℕ → ℝ) := {ω | (I,ω) ∈ A (f ω)}
  change streamLaw P E ≤ _
  have fib (S : Finset ι) : MeasurableSet {ω | f ω=S} :=
    (measurable_const.prodMk measurable_id) (measurableSet_screenCandidates_fiber d γ r L Z T S)
  apply measure_le_partition (streamLaw P) f fib
  intro S
  let n := screenSecond (γ-r) L S.card
  let B (z : ι) : Set (ι → ℕ → ℝ) :=
    {ω | oneStreamStat (γ-r) r (fun t => ω z (screenCount T I z+t)) n < L}
  let C : Set (ι → ℕ → ℝ) := {ω | f ω=S}
  have sub : E ∩ C ⊆ ⋃ z ∈ S, C ∩ B z := by
    intro ω h
    have he : f ω=S := h.2
    have ht : ∃ z ∈ f ω, oneStreamStat (γ-r) r (fun t => ω z (screenCount T I z+t))
          (screenSecond (γ-r) L (f ω).card) < L := h.1
    rw [he] at ht
    obtain ⟨z,hz,hb⟩ := ht
    exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hz,h.2,hb⟩⟩
  refine (measure_mono sub).trans ?_
  by_cases hS : S.Nonempty
  · have Hpos : 0 < S.card := Finset.card_pos.mpr hS
    have HposR : 0 < (S.card:ℝ) := by exact_mod_cast Hpos
    have tail (z : ι) : streamLaw P (B z) ≤ ENNReal.ofReal (Real.exp (-L)/(S.card:ℝ)) := by
      apply (one_stream_positive_tail P z L (sub_nonneg.mpr hη.le) (by linarith [hp.2 z])
        (screenCount T I z) n).trans
      apply ENNReal.ofReal_le_ofReal
      apply (Real.exp_le_exp.mpr (screenSecond_positive_budget (sub_pos.mpr hη) hL Hpos)).trans_eq
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_neg (Real.log (S.card:ℝ)),Real.exp_log HposR,div_eq_mul_inv]
    calc
      _ ≤ ∑ z ∈ S, streamLaw P (C ∩ B z) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ S, streamLaw P C * ENNReal.ofReal (Real.exp (-L)/(S.card:ℝ)) :=
        Finset.sum_le_sum fun z _ => by
          have F := candidates_second_factor P d γ r L Z S T I z n (Iio L) measurableSet_Iio
          change streamLaw P (C ∩ B z) = streamLaw P C * streamLaw P (B z) at F
          rw [F]
          exact mul_le_mul_right (tail z) _
      _ = streamLaw P C * ENNReal.ofReal (Real.exp (-L)) := by
        rw [Finset.sum_const,nsmul_eq_mul,←mul_left_comm,←ENNReal.ofReal_natCast,
          ←ENNReal.ofReal_mul HposR.le]
        congr 2
        field_simp [HposR.ne']
  · have E : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [E]

theorem second_selected_null {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) {γ r L : ℝ} (hη : r ≤ γ)
    (Z : Finset ι) (T : ℕ) (w : ι → ℝ) (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j)
    (P : Instance ι) (z : ι) (hz : P.mean z ≤ r) :
    screeningLaw w P {p | let S := screenCandidates d γ r L Z T p.1 p.2
      z ∈ S ∧ L ≤ oneStreamStat (γ-r) r (fun t => p.2 z (screenCount T p.1 z+t))
          (screenSecond (γ-r) L S.card)} ≤ ENNReal.ofReal (Real.exp (-L)) := by
  classical
  let A (S : Finset ι) : Set (ScreenSpace ι) := {p | z ∈ S ∧ L ≤
    oneStreamStat (γ-r) r (fun t => p.2 z (screenCount T p.1 z+t)) (screenSecond (γ-r) L S.card)}
  have AM (S : Finset ι) : MeasurableSet (A S) := by
    by_cases H : z ∈ S
    · simpa [A,H] using measurableSet_le measurable_const
        (measurable_second_stat (γ-r) r z T (screenSecond (γ-r) L S.card))
    · simp [A,H]
  apply section_bound_to_prod w h0 hW P (cases_with_candidate_fiber d γ r L Z T A AM)
  intro I
  let f := screenCandidates d γ r L Z T I
  let E : Set (ι → ℕ → ℝ) := {ω | (I,ω) ∈ A (f ω)}
  change streamLaw P E ≤ _
  have fib (S : Finset ι) : MeasurableSet {ω | f ω=S} :=
    (measurable_const.prodMk measurable_id) (measurableSet_screenCandidates_fiber d γ r L Z T S)
  apply measure_le_partition (streamLaw P) f fib
  intro S
  let n := screenSecond (γ-r) L S.card
  let B : Set (ι → ℕ → ℝ) :=
    {ω | oneStreamStat (γ-r) r (fun t => ω z (screenCount T I z+t)) n ∈ Ici L}
  let C : Set (ι → ℕ → ℝ) := {ω | f ω=S}
  have sub : E ∩ C ⊆ C ∩ B := by
    intro ω h
    have he : f ω=S := h.2
    have ht : z ∈ f ω ∧ L ≤ oneStreamStat (γ-r) r (fun t => ω z (screenCount T I z+t))
          (screenSecond (γ-r) L (f ω).card) := h.1
    rw [he] at ht
    exact ⟨h.2,ht.2⟩
  refine (measure_mono sub).trans ?_
  change streamLaw P ({ω | screenCandidates d γ r L Z T I ω=S} ∩ B) ≤ _
  rw [candidates_second_factor P d γ r L Z S T I z n (Ici L) measurableSet_Ici]
  exact mul_le_mul_right (one_stream_null_tail P z L (sub_nonneg.mpr hη) hz (screenCount T I z) n) _

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem measurableSet_crossed_center {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ L : ℝ) (j : ι) (n : ℕ) :
    MeasurableSet {p : ScreenSpace ι | ∃ t ≤ n, L≤ screenStat d γ 0 j p.1 p.2 t} := by
  have E : {p : ScreenSpace ι | ∃ t ≤ n, L≤ screenStat d γ 0 j p.1 p.2 t} =
      ⋃ t : ℕ, ⋃ _ : t≤ n, {p : ScreenSpace ι | L≤ screenStat d γ 0 j p.1 p.2 t} := by
    ext p
    simp
  rw [E]
  exact MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ : t≤ n =>
    measurableSet_le measurable_const (measurable_screenStat d γ 0 j t)

theorem measurableSet_sharedMarked {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ L : ℝ) (n : ℕ) :
    MeasurableSet {p : ScreenSpace ι | sharedMarked d γ L p.1 p.2 n} := by
  have E : {p : ScreenSpace ι | sharedMarked d γ L p.1 p.2 n} =
      ⋂ j : ι, {p : ScreenSpace ι | ∃ t ≤ n, L≤ screenStat d γ 0 j p.1 p.2 t} := by
    ext p
    simp [sharedMarked]
  rw [E]
  exact MeasurableSet.iInter fun j => measurableSet_crossed_center d γ L j n

theorem measurableSet_sharedStopPred {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (w : ι → ℝ) (n : ℕ) :
    MeasurableSet {p : ScreenSpace ι | sharedStopPred d γ δ w p.1 p.2 n} := by
  by_cases H : sharedHorizon δ w≤ n
  · simp [sharedStopPred,H]
  · simpa only [sharedStopPred,H,or_false] using measurableSet_sharedMarked d γ (Real.log (1/δ)) n

theorem measurable_sharedFirst {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ δ : ℝ) (w : ι → ℝ) :
    Measurable (fun p : ScreenSpace ι => sharedFirst d γ δ w p.1 p.2) := by
  apply measurable_to_countable'
  intro n
  let A (t : ℕ) : Set (ScreenSpace ι) := {p | sharedStopPred d γ δ w p.1 p.2 t}
  have E : (fun p : ScreenSpace ι => sharedFirst d γ δ w p.1 p.2) ⁻¹' {n} =
      A n ∩ (⋂ t : ℕ, ⋂ _ : t < n, (A t)ᶜ) := by
    ext p
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff]
    change sharedFirst d γ δ w p.1 p.2=n ↔
      sharedStopPred d γ δ w p.1 p.2 n ∧ ∀ t < n, ¬sharedStopPred d γ δ w p.1 p.2 t
    constructor
    · intro h
      refine ⟨h ▸ sharedFirst_spec d γ δ w p.1 p.2,?_⟩
      intro t ht H
      have K := sharedFirst_min d γ δ w p.1 p.2 H
      omega
    · rintro ⟨hn,h⟩
      have lo := sharedFirst_min d γ δ w p.1 p.2 hn
      refine le_antisymm lo ?_
      by_contra! R
      exact h _ R (sharedFirst_spec d γ δ w p.1 p.2)
  rw [E]
  exact (measurableSet_sharedStopPred d γ δ w n).inter (MeasurableSet.iInter fun t =>
    MeasurableSet.iInter fun _ : t < n => (measurableSet_sharedStopPred d γ δ w t).compl)

theorem shared_stop_le_horizon {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (w : ι → ℝ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) :
    (sharedTester d γ δ w).stopTime I ω ≤ (sharedHorizon δ w:ℕ∞) := by
  rw [shared_stopTime_eq]
  exact_mod_cast sharedFirst_min d γ δ w I ω (n:=sharedHorizon δ w) (Or.inr le_rfl)

theorem shared_marked_negative {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ L : ℝ) (N : ℕ) (w : ι → ℝ)
    (h0 : ∀ j, 0≤ w j) (hW : 0<∑ j,w j) (P : Instance ι) (hp : InClass d P) (hv : IsViolating P) :
    screeningLaw w P {p | sharedMarked d γ L p.1 p.2 N} ≤ ENNReal.ofReal (Real.exp (-L)) := by
  obtain ⟨z,hz⟩ := hv
  apply section_bound_to_prod w h0 hW P (measurableSet_sharedMarked d γ L N)
  intro I
  refine (measure_mono (t:={ω | ∃ t≤ N,L≤ screenStat d γ 0 z I ω t}) ?_).trans
    (shared_fixed_seed_null_crossing γ L I N P hp hz.le)
  intro ω h
  exact h z

theorem shared_marked_positive {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {d : ι → ι → ℝ} (hd : IsPseudometric d) {γ δ : ℝ}
    (hγ : γ≤ 1/4) (hδ : 0 < δ) (w : ι → ℝ) (h0 : ∀ j, 0≤ w j) (hW : 0<∑ j,w j)
    (hF : ∀ z, 1≤ ∑ j,w j*(screenWeight d γ 0 z j)^2)
    (P : Instance ι) (hp : IsPositive d γ P) :
    ENNReal.ofReal (1-δ) ≤ screeningLaw w P
      {p | sharedMarked d γ (Real.log (1/δ)) p.1 p.2 (sharedHorizon δ w)} := by
  classical
  let L := Real.log (1/δ)
  let N := sharedHorizon δ w
  let W := ∑ j,w j
  let K := (Fintype.card ι:ℝ)
  let μ := screeningLaw w P
  letI : IsProbabilityMeasure μ := screeningLaw_probability w h0 hW P
  let A : Set (ScreenSpace ι) := {p | sharedMarked d γ L p.1 p.2 N}
  let D (z : ι) : Set (ScreenSpace ι) := {p | screenStat d γ 0 z p.1 p.2 N < L}
  have AM : MeasurableSet A := measurableSet_sharedMarked d γ L N
  have Kp : 0 < K := by unfold K; exact_mod_cast (show 0 < Fintype.card ι from Fintype.card_pos)
  have NN : 16*W*(Real.log (K/δ)+1/2*L) ≤ (N:ℝ) := Nat.le_ceil _
  have E : L/2-(N:ℝ)/(16*W) ≤ -Real.log (K/δ) := by
    have H : Real.log (K/δ)+L/2 ≤ (N:ℝ)/(16*W) :=
      (le_div_iff₀ (by dsimp [W]; positivity)).2 (by linarith only [NN])
    linarith
  have Pexp : Real.exp (-Real.log (K/δ))=δ/K := by
    rw [Real.exp_neg,Real.exp_log (div_pos Kp hδ)]
    field_simp [Kp.ne',hδ.ne']
  have sub : Aᶜ ⊆ ⋃ z ∈ (Finset.univ : Finset ι),D z := by
    intro p h
    by_contra! HF
    apply h
    show sharedMarked d γ L p.1 p.2 N
    intro z
    refine ⟨N,le_rfl,?_⟩
    exact le_of_not_gt fun Hlt => HF (mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨Finset.mem_univ _,Hlt⟩⟩)
  have tail (z : ι) : μ (D z) ≤ ENNReal.ofReal (δ/K) := calc
    _ ≤ ENNReal.ofReal (Real.exp (L/2-(N:ℝ)/(16*W))) :=
      screening_positive_tail hd hγ le_rfl L z N w h0 hW (hF z) P hp
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr E).trans_eq Pexp)
  have hR : μ Aᶜ ≤ ENNReal.ofReal δ := calc
    _ ≤ μ (⋃ z ∈ (Finset.univ : Finset ι),D z) := measure_mono sub
    _ ≤ ∑ z : ι, μ (D z) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _z : ι, ENNReal.ofReal (δ/K) := Finset.sum_le_sum fun z _ => tail z
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,←ENNReal.ofReal_natCast,
        ←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      change ENNReal.ofReal (K*(δ/K)) = _
      congr 1
      field_simp [Kp.ne']
  have RR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hR
  rw [ENNReal.toReal_ofReal hδ.le] at RR
  change μ.real Aᶜ ≤ δ at RR
  rw [measureReal_compl AM] at RR
  have R0 : 1-δ ≤ μ.real A := by
    have H : μ.real univ=1 := by simp
    linarith
  change ENNReal.ofReal (1-δ) ≤ μ A
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
    using ENNReal.ofReal_le_ofReal R0

theorem sharedTester_valid {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {d : ι → ι → ℝ} (hd : IsPseudometric d) {γ δ : ℝ}
    (hγ : γ≤ 1/4) (hδ : 0 < δ) (w : ι → ℝ) (h0 : ∀ j, 0≤ w j)
    (hF : ∀ z, 1≤ ∑ j,w j*(screenWeight d γ 0 z j)^2) :
    (sharedTester d γ δ w).IsValid d γ δ := by
  let T := sharedTester d γ δ w
  let N := sharedHorizon δ w
  let L := Real.log (1/δ)
  let acc : Set (ScreenSpace ι) := {p | sharedMarked d γ L p.1 p.2 N}
  have hW : 0<∑ j,w j := weighted_total_pos w (fun z j => (screenWeight d γ 0 z j)^2) h0 hF
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w h0 hW
  have P0 : IsProbabilityMeasure T.μξ := by
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => drawLaw w))
    infer_instance
  have AM : MeasurableSet acc := measurableSet_sharedMarked d γ L N
  have E : {p : T.Ξ × (ι → ℕ → ℝ) | T.Accepts p.1 p.2} = acc := by
    ext p
    exact shared_accepts_iff d γ δ w p.1 p.2
  have TM : Measurable (fun p : T.Ξ × (ι → ℕ → ℝ) => (T.stopTime p.1 p.2:ENNReal)) := by
    change Measurable (fun p : ScreenSpace ι => ((sharedTester d γ δ w).stopTime p.1 p.2:ENNReal))
    simp_rw [shared_stopTime_eq]
    exact (measurable_of_countable (fun n : ℕ => ((n:ℕ∞):ENNReal))).comp (measurable_sharedFirst d γ δ w)
  refine ⟨P0,by rw [E]; exact AM,TM,?_⟩
  intro P hp
  rw [E]
  refine ⟨?_,?_,?_⟩
  · have V : {p : T.Ξ × (ι → ℕ → ℝ) | T.stopTime p.1 p.2=⊤} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      change ScreenSpace ι at p
      change (sharedTester d γ δ w).stopTime p.1 p.2≠⊤
      rw [shared_stopTime_eq]
      simp
    rw [V,measure_empty]
  · intro hn
    have EL : Real.exp (-L)=δ := by
      unfold L
      rw [Real.exp_neg,Real.exp_log (one_div_pos.mpr hδ)]
      simp [one_div]
    exact ((shared_marked_negative d γ L N w h0 hW P hp hn).trans_eq (congrArg ENNReal.ofReal EL))
  · intro H
    exact shared_marked_positive hd hγ hδ w h0 hW hF P H

end MetricMinTest
end

section
open MeasureTheory Set MetricMinTest
open scoped ENNReal BigOperators
set_option autoImplicit false
theorem solution {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ δ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 4)) (w : ι → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw : ∀ i, 1 ≤ ∑ j, w j * (max (γ - d i j) 0) ^ 2) :
    (sharedTester d γ δ w).IsValid d γ δ ∧
    (∀ ξ ω, (sharedTester d γ δ w).stopTime ξ ω ≤
      (⌈16 * (∑ j, w j) *
        (Real.log ((Fintype.card ι : ℝ) / δ) + 1 / 2 * Real.log (1 / δ))⌉₊ : ℕ∞)) ∧
    Bstar d γ δ ≤
      ((⌈24 * infoWorkload d γ * Real.log ((Fintype.card ι : ℝ) / δ)⌉₊ : ℕ) : ENNReal) := by
  let K := (Fintype.card ι:ℝ)
  let H := infoWorkload d γ
  let L := Real.log (K/δ)
  let B := ⌈24*H*L⌉₊
  have E (u : ι → ℝ) (hu : ∀ i, 1 ≤ ∑ j,u j*(max (γ-d i j) 0)^2) :
      ∀ i, 1 ≤ ∑ j,u j*(screenWeight d γ 0 i j)^2 := by
    simpa [screenWeight] using hu
  refine ⟨sharedTester_valid hd hγ.2 hδ.1 w hw0 (E w hw),?_,?_⟩
  · intro I ω
    exact shared_stop_le_horizon d γ δ w I ω
  · obtain ⟨v,hv0,hv,hvM⟩ := infoWorkload_attained d hd hγ.1
    have V : (sharedTester d γ δ v).IsValid d γ δ := sharedTester_valid hd hγ.2 hδ.1 v hv0 (E v hv)
    have hK : 1 ≤ K := by unfold K; exact_mod_cast (show 0 < Fintype.card ι from Fintype.card_pos)
    have Ls : Real.log (1/δ) ≤ L := Real.log_le_log (one_div_pos.mpr hδ.1)
      (div_le_div_of_nonneg_right hK hδ.1.le)
    have H0 : 0 ≤ H := by
      change 0 ≤ infoWorkload d γ
      rw [←hvM]
      exact Finset.sum_nonneg fun j _ => hv0 j
    have C : sharedHorizon δ v ≤ B := by
      unfold sharedHorizon B
      rw [hvM]
      change ⌈(16*H)*(L+1/2*Real.log (1/δ))⌉₊ ≤ ⌈24*H*L⌉₊
      apply Nat.ceil_mono
      have W := mul_le_mul_of_nonneg_left Ls H0
      linarith only [W]
    have HB (I : (sharedTester d γ δ v).Ξ) (ω : ι → ℕ → ℝ) :
        (sharedTester d γ δ v).stopTime I ω ≤ (B:ℕ∞) :=
      (shared_stop_le_horizon d γ δ v I ω).trans (by exact_mod_cast C)
    change Bstar d γ δ ≤ (B:ENNReal)
    unfold Bstar
    exact (iInf_le _ B).trans (iInf_le _ ⟨sharedTester d γ δ v,V,HB⟩)
end
