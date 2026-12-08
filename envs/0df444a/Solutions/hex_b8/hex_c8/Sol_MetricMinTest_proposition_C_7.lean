-- Prove2me | solution 1 for MetricMinTest.proposition_C_7
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T12:46:46.593147+00:00
-- url     : https://prove2.me/submissions/0c1b4dcb-71c8-4de4-a485-049a092e024d

import Definitions.hex_dc.hex_a7.Def_MetricMinTest_IsPseudometric
import Definitions.hex_d2.hex_c6.Def_MetricMinTest_IsRCover
import Definitions.hex_44.hex_7d.Def_MetricMinTest_twoRound
import Definitions.hex_c3.hex_72.Def_MetricMinTest_RoundTester_IsValid
import Definitions.hex_42.hex_69.Def_MetricMinTest_Bround
import Definitions.hex_5d.hex_47.Def_MetricMinTest_regionWorkload
import Definitions.hex_11.hex_a6.Def_MetricMinTest_regionRatio
import Definitions.hex_16.hex_21.Def_MetricMinTest_Instance_mean
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
set_option autoImplicit false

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
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem sum_screenCount {ι : Type} [Fintype ι] [DecidableEq ι] (I : ℕ → ι) (T : ℕ) :
    (∑ j,screenCount T I j)=T := by
  induction T with
  | zero => simp [screenCount]
  | succ T ih => simp [screenCount_step,Finset.sum_add_distrib,ih]

theorem screenTester_cost_eq {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (w : ι → ℝ) (K : Option ℕ)
    (I : ℕ → ι) (ω : ι → ℕ → ℝ) :
    (screenTester d γ r L Z T w K).cost I ω =
      let S := screenCandidates d γ r L Z T I ω
      open Classical in (T + if screenCap K S.card then S.card*screenSecond (γ-r) L S.card else 0) := by
  classical
  simp only [RoundTester.cost,screenTester_total,screenTester_counts_second,
    Finset.sum_add_distrib,sum_screenCount]
  let S := screenCandidates d γ r L Z T I ω
  by_cases H : screenCap K S.card <;> simp [H,S,nsmul_eq_mul]

theorem screen_card_le {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ r L : ℝ)
    (Z : Finset ι) (T : ℕ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) :
    (screenCandidates d γ r L Z T I ω).card ≤ Z.card := Finset.card_le_card (Finset.filter_subset _ _)

theorem screening_card_lintegral {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ)
    (μ : Measure (ScreenSpace ι)) :
    (∫⁻ p, ((screenCandidates d γ r L Z T p.1 p.2).card : ENNReal) ∂μ) =
      ∑ z ∈ Z, μ {p | screenStat d γ r z p.1 p.2 T < L} := by
  classical
  let A (z : ι) : Set (ScreenSpace ι) := {p | screenStat d γ r z p.1 p.2 T < L}
  have AM (z : ι) : MeasurableSet (A z) :=
    measurableSet_lt (measurable_screenStat d γ r z T) measurable_const
  have E (p : ScreenSpace ι) : ((screenCandidates d γ r L Z T p.1 p.2).card : ENNReal) =
      ∑ z ∈ Z, (A z).indicator (fun _ => (1:ENNReal)) p := by
    unfold screenCandidates
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases H : p ∈ A z
    · have R : screenStat d γ r z p.1 p.2 T < L := H
      simp [Set.indicator_of_mem H,R]
    · have R : ¬screenStat d γ r z p.1 p.2 T < L := H
      simp [Set.indicator_of_notMem H,R]
  simp_rw [E]
  rw [lintegral_finsetSum]
  · simp [AM,lintegral_indicator,A]
  · intro j _
    exact measurable_const.indicator (AM j)

theorem twoRound_eq_uncapped {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) :
    let L := Real.log (2/δ)
    let T := ⌈(8*L+16*Real.log (regionRatio d γ Z r)+16*Real.log (1+Real.log (Z.card:ℝ)))*
      regionWorkload d γ Z r⌉₊
    twoRound d γ δ Z r w = screenTester d γ r L Z T w none := by
  classical
  dsimp only
  simp only [twoRound,screenTester,screenCap,screenCandidates,screenSecond,screenCount,true_and]
  congr <;> try rfl
  all_goals first | apply Subsingleton.elim | (funext; congr)

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem screening_gap_scale {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ι → ℝ}
    (hd : IsPseudometric d) {γ r : ℝ} (hγ : γ ≤ 1/4) (hr : r ∈ Ico 0 γ)
    {Z : Finset ι} (hZ : IsRCover d Z r) {w : ι → ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hwZ : ∀ z ∈ Z, 1 ≤ ∑ j,w j*(max (γ-r-d z j) 0)^2)
    (hwopt : ∑ j,w j = regionWorkload d γ Z r) :
    0 < γ-r ∧ (γ-r)^2 ≤ 1/16 ∧ 16 ≤ regionWorkload d γ Z r ∧
      1 ≤ regionRatio d γ Z r := by
  let η := γ-r
  let H := regionWorkload d γ Z r
  have E := workload_lower_upper d hd hr.2 hZ.1 hw0 hwZ hwopt
  have ep : 0 < η := sub_pos.mpr hr.2
  have es : η^2 ≤ 1/16 := by
    have H1 : η ≤ 1/4 := by dsimp [η]; linarith [hr.1]
    nlinarith only [mul_nonneg ep.le (sub_nonneg.mpr H1),H1]
  have H16 : 16 ≤ H := by
    refine le_trans ?_ E.1
    calc
      (16:ℝ) = (1/16)⁻¹ := by norm_num
      _ ≤ (η^2)⁻¹ := inv_anti₀ (by positivity) es
  refine ⟨ep,es,H16,?_⟩
  apply (le_div_iff₀ (show 0<H by linarith)).mpr
  simpa [H,η,regionRatio] using E.2

theorem screening_log_scales {δ : ℝ} (hδ : δ ∈ Ioc (0:ℝ) (1/4)) :
    1 ≤ Real.log (1/δ) ∧ 1 ≤ Real.log (2/δ) ∧
    Real.log (2/δ) ≤ (3/2)*Real.log (1/δ) ∧
    Real.exp (-Real.log (2/δ)) = δ/2 := by
  have h2 : (1/2:ℝ) ≤ Real.log 2 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at H
    norm_num at H ⊢
    linarith
  have h4 : 2*Real.log 2 ≤ Real.log (1/δ) := by
    rw [←show Real.log (4:ℝ)=2*Real.log 2 by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num]
    apply Real.log_le_log (by norm_num)
    exact (le_div_iff₀ hδ.1).2 (by linarith [hδ.2])
  have E : Real.log (2/δ) = Real.log 2+Real.log (1/δ) := by
    rw [show (2:ℝ)/δ=2*(1/δ) by ring,Real.log_mul (by norm_num) (one_div_ne_zero hδ.1.ne')]
  refine ⟨by linarith, by linarith, by linarith,?_⟩
  rw [Real.exp_neg,Real.exp_log (div_pos (by norm_num) hδ.1)]
  field_simp [hδ.1.ne']

theorem screenSecond_uniform {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L)
    {M Q : ℕ} (hM : 0 < M) (hQ : M ≤ Q) :
    (screenSecond η L M:ℝ) ≤ 32*(η^2)⁻¹*(L+Real.log (Q:ℝ))+1 := by
  have hp : (0:ℝ)<M := by exact_mod_cast hM
  have hl : 0 ≤ Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hc : 0 ≤ 32*(η^2)⁻¹*(L+Real.log (M:ℝ)) := by positivity
  have E := (Nat.ceil_lt_add_one hc).le
  have R : Real.log (M:ℝ) ≤ Real.log (Q:ℝ) := Real.log_le_log hp (by exact_mod_cast hQ)
  refine E.trans ?_
  gcongr

theorem second_scale_control {η H L s : ℝ} (hη : 0 < η) (hH : 0 ≤ H) (hL : 1 ≤ L)
    (hs : 0 ≤ s) :
    (32*(η^2)⁻¹*(L+s)+1)*(H*η^2/(1+s)) ≤ (32*L+η^2)*H := by
  have D : 0 < 1+s := by positivity
  have p : η^2 ≠ 0 := by positivity
  rw [←mul_div_assoc]
  apply (div_le_iff₀ D).mpr
  have E : (32*(η^2)⁻¹*(L+s)+1)*(H*η^2) = (32*(L+s)+η^2)*H := by
    field_simp [p]
    <;> ring
  rw [E, mul_right_comm (32*L+η^2) H (1+s)]
  apply mul_le_mul_of_nonneg_right _ hH
  nlinarith only [mul_nonneg hs (sub_nonneg.mpr hL),mul_nonneg hs (sq_nonneg η)]

theorem second_cost_rounding {H η : ℝ} (hH : 16 ≤ H) (hη : η^2 ≤ 1/16) :
    1 + H*η^2 ≤ H := by
  have E := mul_le_mul_of_nonneg_left hη (show 0≤ H by linarith)
  linarith

theorem screening_launch_tail {L ρ lam x H : ℝ} (hH : 0 < H) :
    let T := ⌈(8*L+16*ρ+16*lam+16*x)*H⌉₊
    L/2-(T:ℝ)/(16*H) ≤ -(ρ+lam+x) := by
  intro T
  have E : (8*L+16*ρ+16*lam+16*x)*H ≤ (T:ℝ) := Nat.le_ceil _
  have J : L/2+(ρ+lam+x) ≤ (T:ℝ)/(16*H) := (le_div_iff₀ (by positivity)).mpr (by nlinarith only [E])
  linarith

theorem screening_launch_cost {η L ρ lam x H s : ℝ}
    (hη : 0<η) (he : η^2≤ 1/16) (hH : 16≤ H) (hL : 1≤ L)
    (hρ : 0≤ ρ) (hlam : 0≤ lam) (hx : 0≤ x) (hs : 0≤ s) :
    let T := ⌈(8*L+16*ρ+16*lam+16*x)*H⌉₊
    let B := 32*(η^2)⁻¹*(L+s)+1
    let q := H*η^2/(1+s)
    (T:ℝ)+B*q ≤ (40*L+16*ρ+16*lam+16*x+1)*H := by
  intro T B q
  have H0 : 0≤ H := by linarith
  have L0 : 0≤ L := by linarith
  have U : (T:ℝ) ≤ (8*L+16*ρ+16*lam+16*x)*H+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have V : B*q ≤ (32*L+η^2)*H := second_scale_control hη H0 hL hs
  have J := second_cost_rounding hH he
  nlinarith only [U,V,J]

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
    oneStreamStat (γ-r) r (fun t => p.2 z (screenCount T p.1 z+t)) (screenSecond (γ-r) L S.card)<L}
  have AM (S : Finset ι) : MeasurableSet (A S) := by
    have E : A S = ⋃ z : ι, ⋃ _hz : z ∈ S,
        {p : ScreenSpace ι | oneStreamStat (γ-r) r (fun t => p.2 z (screenCount T p.1 z+t))
          (screenSecond (γ-r) L S.card)<L} := by ext p; simp [A]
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
    {ω | oneStreamStat (γ-r) r (fun t => ω z (screenCount T I z+t)) n<L}
  let C : Set (ι → ℕ → ℝ) := {ω | f ω=S}
  have sub : E ∩ C ⊆ ⋃ z ∈ S, C ∩ B z := by
    intro ω h
    have he : f ω=S := h.2
    have ht : ∃ z ∈ f ω, oneStreamStat (γ-r) r (fun t => ω z (screenCount T I z+t))
          (screenSecond (γ-r) L (f ω).card)<L := h.1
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

theorem screenTester_valid_of_cap {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) {γ r L δ : ℝ} (hη : r < γ)
    (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hE : Real.exp (-L)=δ/2) (Z : Finset ι)
    (hZ : IsRCover d Z r) (T : ℕ) (w : ι → ℝ) (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j)
    (K : Option ℕ)
    (hcap : ∀ P : Instance ι, IsPositive d γ P →
      screeningLaw w P {p | ¬screenCap K (screenCandidates d γ r L Z T p.1 p.2).card} ≤ ENNReal.ofReal (δ/2)) :
    (screenTester d γ r L Z T w K).IsValid d γ δ := by
  classical
  let A := screenTester d γ r L Z T w K
  have P0 : IsProbabilityMeasure A.μξ := by
    letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w h0 hW
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => drawLaw w))
    infer_instance
  let acc : Set (ScreenSpace ι) := {p | A.accept p.1 p.2 = true}
  have accM : MeasurableSet acc := measurableSet_screenTester_accept d γ r L Z T w K
  refine ⟨P0,screenTester_adapted d γ r L Z T w K,accM,
    measurable_screenTester_cost d γ r L Z T w K,?_⟩
  intro P hp
  let μ := screeningLaw w P
  letI : IsProbabilityMeasure μ := screeningLaw_probability w h0 hW P
  have Hsum : ENNReal.ofReal (δ/2)+ENNReal.ofReal (δ/2)=ENNReal.ofReal δ := by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  constructor
  · intro hn
    obtain ⟨z,hz,hN⟩ := cover_violator d hZ hp hn
    let B : Set (ScreenSpace ι) := {p | L ≤ screenStat d γ r z p.1 p.2 T}
    let C : Set (ScreenSpace ι) := {p | let S := screenCandidates d γ r L Z T p.1 p.2
      z ∈ S ∧ L ≤ oneStreamStat (γ-r) r (fun t => p.2 z (screenCount T p.1 z+t))
          (screenSecond (γ-r) L S.card)}
    have hb : μ B ≤ ENNReal.ofReal (δ/2) := by
      simpa only [hE] using screening_null_tail d γ r L z T w h0 hW P hp hN.le
    have hc : μ C ≤ ENNReal.ofReal (δ/2) := by
      simpa only [hE] using second_selected_null d (L:=L) hη.le Z T w h0 hW P z hN.le
    have sub : acc ⊆ B ∪ C := by
      intro p h
      let S := screenCandidates d γ r L Z T p.1 p.2
      have hh : screenCap K S.card ∧ ∀ x ∈ S, L ≤ oneStreamStat (γ-r) r
          (fun t => p.2 x (screenCount T p.1 x+t)) (screenSecond (γ-r) L S.card) := by
        simpa only [acc,A,Set.mem_ofPred_eq,screenTester,decide_eq_true_eq] using h
      by_cases H : z ∈ S
      · exact Or.inr ⟨H,hh.2 z H⟩
      · exact Or.inl (le_of_not_gt (fun hl => H (by simpa [S,screenCandidates,hz] using hl)))
    change μ acc ≤ _
    exact (measure_mono sub).trans ((measure_union_le B C).trans ((add_le_add hb hc).trans_eq Hsum))
  · intro ht
    let B : Set (ScreenSpace ι) := {p | ¬screenCap K (screenCandidates d γ r L Z T p.1 p.2).card}
    let C : Set (ScreenSpace ι) := {p | let S := screenCandidates d γ r L Z T p.1 p.2
      ∃ z ∈ S, oneStreamStat (γ-r) r (fun t => p.2 z (screenCount T p.1 z+t))
        (screenSecond (γ-r) L S.card)<L}
    have hb : μ B ≤ ENNReal.ofReal (δ/2) := hcap P ht
    have hc : μ C ≤ ENNReal.ofReal (δ/2) := by
      simpa only [hE] using second_selected_positive d hη hL Z T w h0 hW P ht
    have sub : accᶜ ⊆ B ∪ C := by
      intro p h
      by_contra H
      have hB : p ∉ B := fun hB => H (Or.inl hB)
      have hC : p ∉ C := fun hC => H (Or.inr hC)
      let S := screenCandidates d γ r L Z T p.1 p.2
      have hc0 : screenCap K S.card := not_not.mp hB
      have Hforall (z : ι) (hz : z ∈ S) : L ≤ oneStreamStat (γ-r) r
          (fun t => p.2 z (screenCount T p.1 z+t)) (screenSecond (γ-r) L S.card) :=
        le_of_not_gt fun Hlt => hC ⟨z,hz,Hlt⟩
      apply h
      show A.accept p.1 p.2 = true
      simpa only [A,screenTester,decide_eq_true_eq] using And.intro hc0 Hforall
    have R : μ accᶜ ≤ ENNReal.ofReal δ :=
      (measure_mono sub).trans ((measure_union_le B C).trans ((add_le_add hb hc).trans_eq Hsum))
    have Rr := ENNReal.toReal_mono ENNReal.ofReal_ne_top R
    rw [ENNReal.toReal_ofReal hδ] at Rr
    change μ.real accᶜ ≤ δ at Rr
    rw [measureReal_compl accM] at Rr
    have rr : 1-δ ≤ μ.real acc := by
      have E : μ.real univ = 1 := by simp
      linarith
    change ENNReal.ofReal (1-δ) ≤ μ acc
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
      using ENNReal.ofReal_le_ofReal rr

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem screening_card_measurable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) :
    Measurable (fun p : ScreenSpace ι => ((screenCandidates d γ r L Z T p.1 p.2).card : ENNReal)) :=
  measurable_lookup (fun p : ScreenSpace ι => screenCandidates d γ r L Z T p.1 p.2)
    (fun S _ => (S.card:ENNReal))
    (measurableSet_screenCandidates_fiber d γ r L Z T) (fun _ => measurable_const)

theorem expected_candidates_bound {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {d : ι → ι → ℝ} (hd : IsPseudometric d) {γ r L x : ℝ}
    (hγ : γ ≤ 1/4) (hr : r ∈ Ico 0 γ) {Z : Finset ι} (hZ : Z.Nonempty) (T : ℕ)
    (w : ι → ℝ) (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j)
    (hw : ∑ j,w j = regionWorkload d γ Z r)
    (hf : ∀ z ∈ Z, 1 ≤ ∑ j,w j*(screenWeight d γ r z j)^2)
    (hT : L/2-(T:ℝ)/(16*regionWorkload d γ Z r) ≤
      -(Real.log (regionRatio d γ Z r)+Real.log (1+Real.log (Z.card:ℝ))+x))
    (P : Instance ι) (hp : IsPositive d γ P) :
    (∫⁻ p, ((screenCandidates d γ r L Z T p.1 p.2).card:ENNReal) ∂screeningLaw w P) ≤
      ENNReal.ofReal (regionWorkload d γ Z r*(γ-r)^2/(1+Real.log (Z.card:ℝ))*Real.exp (-x)) := by
  let H := regionWorkload d γ Z r
  let D := 1+Real.log (Z.card:ℝ)
  let R := regionRatio d γ Z r
  have H0 : 0 < H := by simpa only [H,←hw] using hW
  have ep : 0 < γ-r := sub_pos.mpr hr.2
  have zp : (0:ℝ) < Z.card := by exact_mod_cast Finset.card_pos.mpr hZ
  have dp : 0 < D := by
    unfold D
    have := Real.log_nonneg (show (1:ℝ) ≤ Z.card by exact_mod_cast Finset.card_pos.mpr hZ)
    linarith
  have rp : 0 < R := by unfold R regionRatio; positivity
  have EQ : (Z.card:ℝ)*Real.exp (-(Real.log R+Real.log D+x)) =
      H*(γ-r)^2/D*Real.exp (-x) := by
    rw [neg_add,neg_add,Real.exp_add,Real.exp_add,Real.exp_neg (Real.log R),Real.exp_neg (Real.log D),
      Real.exp_log rp,Real.exp_log dp]
    unfold R regionRatio H
    field_simp [H0.ne',ep.ne',zp.ne',dp.ne'] <;> ring
  rw [screening_card_lintegral]
  calc
    _ ≤ ∑ _z ∈ Z, ENNReal.ofReal (Real.exp (-(Real.log R+Real.log D+x))) :=
      Finset.sum_le_sum fun z hz => (screening_positive_tail hd hγ hr.1 L z T w h0 hW (hf z hz) P hp).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by simpa only [hw] using hT)))
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _),EQ]

theorem screenCap_markov {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ)
    (μ : Measure (ScreenSpace ι)) {q e : ℝ} (hq : 0<q) (he : 0≤ e)
    (h : (∫⁻ p, ((screenCandidates d γ r L Z T p.1 p.2).card:ENNReal) ∂μ) ≤ ENNReal.ofReal (q*e)) :
    μ {p | ¬screenCap (some ⌊q⌋₊) (screenCandidates d γ r L Z T p.1 p.2).card} ≤ ENNReal.ofReal e := by
  let f (p : ScreenSpace ι) := ((screenCandidates d γ r L Z T p.1 p.2).card:ENNReal)
  have incl : {p : ScreenSpace ι | ¬screenCap (some ⌊q⌋₊) (screenCandidates d γ r L Z T p.1 p.2).card}
        ⊆ {p | ENNReal.ofReal q ≤ f p} := by
    intro p hp
    have E : ⌊q⌋₊ < (screenCandidates d γ r L Z T p.1 p.2).card := Nat.lt_of_not_ge hp
    have R : q < ((screenCandidates d γ r L Z T p.1 p.2).card:ℝ) :=
      (Nat.floor_lt hq.le).mp E
    change ENNReal.ofReal q ≤ f p
    have A := ENNReal.ofReal_le_ofReal R.le
    simpa [f] using A
  have MF : Measurable f := screening_card_measurable d γ r L Z T
  have P := meas_ge_le_lintegral_div (μ := μ) MF.aemeasurable (ε := ENNReal.ofReal q)
    (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top
  refine (measure_mono incl).trans (P.trans ?_)
  calc
    _ ≤ ENNReal.ofReal (q*e) / ENNReal.ofReal q := by simpa only [div_eq_mul_inv] using mul_le_mul_left h (ENNReal.ofReal q)⁻¹
    _ = _ := by
      rw [←ENNReal.ofReal_div_of_pos hq]
      congr 1
      field_simp [hq.ne']

theorem screen_cost_le_linear {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) {γ r L : ℝ} (hη : r<γ) (hL : 0≤ L) (Z : Finset ι) (T : ℕ)
    (w : ι → ℝ) (K : Option ℕ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) :
    let M := (screenCandidates d γ r L Z T I ω).card
    let B := 32*((γ-r)^2)⁻¹*(L+Real.log (Z.card:ℝ))+1
    ((screenTester d γ r L Z T w K).cost I ω:ℝ) ≤ (T:ℝ)+B*(M:ℝ) := by
  classical
  intro M B
  have HZ := screen_card_le d γ r L Z T I ω
  rw [screenTester_cost_eq]
  change ((T + if screenCap K M then M*screenSecond (γ-r) L M else 0 : ℕ):ℝ) ≤ _
  by_cases H : screenCap K M
  · rw [if_pos H,Nat.cast_add,Nat.cast_mul]
    by_cases h : M=0
    · simp [h]
    · have hM : 0 < M := Nat.pos_of_ne_zero h
      have HB : (screenSecond (γ-r) L M:ℝ) ≤ B := screenSecond_uniform (sub_pos.mpr hη) hL hM HZ
      rw [mul_comm B]
      gcongr
  · rw [if_neg H,add_zero]
    have B0 : 0 ≤ B := by
      by_cases h : Z.card=0
      · simp [B,h]; positivity
      · have hl : 0 ≤ Real.log (Z.card:ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero h)
        unfold B
        positivity
    linarith [mul_nonneg B0 (Nat.cast_nonneg M : (0:ℝ) ≤ M)]

theorem screen_expected_cost_le {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) {γ r L : ℝ} (hη : r<γ) (hL : 0≤ L)
    (Z : Finset ι) (hZ : Z.Nonempty) (T : ℕ) (w : ι → ℝ)
    (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j) (K : Option ℕ) (P : Instance ι) {q : ℝ} (hq : 0≤ q)
    (h : (∫⁻ p, ((screenCandidates d γ r L Z T p.1 p.2).card:ENNReal) ∂screeningLaw w P) ≤ ENNReal.ofReal q) :
    let B := 32*((γ-r)^2)⁻¹*(L+Real.log (Z.card:ℝ))+1
    (∫⁻ p : ScreenSpace ι, ((screenTester d γ r L Z T w K).cost p.1 p.2:ENNReal)
      ∂screeningLaw w P) ≤ ENNReal.ofReal ((T:ℝ)+B*q) := by
  intro B
  let μ := screeningLaw w P
  letI : IsProbabilityMeasure μ := screeningLaw_probability w h0 hW P
  let f (p : ScreenSpace ι) := ((screenCandidates d γ r L Z T p.1 p.2).card:ENNReal)
  have fM : Measurable f := screening_card_measurable d γ r L Z T
  have B0 : 0 ≤ B := by
    have hl : 0 ≤ Real.log (Z.card:ℝ) := Real.log_nonneg (by exact_mod_cast Finset.card_pos.mpr hZ)
    dsimp [B]
    positivity
  calc
    _ ≤ ∫⁻ p : ScreenSpace ι, (T:ENNReal)+ENNReal.ofReal B*f p ∂μ := by
      apply lintegral_mono
      intro p
      have E := ENNReal.ofReal_le_ofReal (screen_cost_le_linear d hη hL Z T w K p.1 p.2)
      change ENNReal.ofReal ((screenTester d γ r L Z T w K).cost p.1 p.2:ℝ) ≤
        ENNReal.ofReal ((T:ℝ)+B*(screenCandidates d γ r L Z T p.1 p.2).card) at E
      simpa only [ENNReal.ofReal_add (Nat.cast_nonneg T) (mul_nonneg B0 (Nat.cast_nonneg _)),
        ENNReal.ofReal_mul B0,ENNReal.ofReal_natCast,f] using E
    _ = (T:ENNReal)+ENNReal.ofReal B*(∫⁻ p, f p ∂μ) := by
      rw [lintegral_add_left measurable_const,lintegral_const_mul _ fM,lintegral_const,measure_univ,mul_one]
    _ ≤ (T:ENNReal)+ENNReal.ofReal B*ENNReal.ofReal q := by gcongr
    _ = _ := by
      rw [←ENNReal.ofReal_mul B0,←ENNReal.ofReal_natCast,
        ←ENNReal.ofReal_add (Nat.cast_nonneg T) (mul_nonneg B0 hq)]

end MetricMinTest
end

section
open MeasureTheory Set MetricMinTest
open scoped ENNReal BigOperators
set_option autoImplicit false
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ δ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 4)) (r : ℝ)
    (hr : r ∈ Set.Ico 0 γ) (Z : Finset ι) (hZ : IsRCover d Z r) (w : ι → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hwZ : ∀ z ∈ Z, 1 ≤ ∑ j, w j * (max (γ - r - d z j) 0) ^ 2)
    (hwopt : ∑ j, w j = regionWorkload d γ Z r) :
    (twoRound d γ δ Z r w).IsValid d γ δ ∧
    (⨆ (P : Instance ι) (_ : IsPositive d γ P),
        ∫⁻ p, ((twoRound d γ δ Z r w).cost p.1 p.2 : ENNReal)
          ∂((twoRound d γ δ Z r w).μξ.prod (streamLaw P))) ≤
      ENNReal.ofReal (regionWorkload d γ Z r * (60 * Real.log (1 / δ) +
        16 * Real.log (regionRatio d γ Z r) + 16 * Real.log (1 + Real.log (Z.card : ℝ)) + 1)) ∧
    Bround 2 d γ δ ≤
      ENNReal.ofReal ((1216 * (Real.log (regionRatio d γ Z r) +
        Real.log (1 + Real.log (Z.card : ℝ))) + 8450) * regionWorkload d γ Z r *
          Real.log (1 / δ)) := by
  classical
  let η := γ-r
  let H := regionWorkload d γ Z r
  let s := Real.log (Z.card:ℝ)
  let ρ := Real.log (regionRatio d γ Z r)
  let lam := Real.log (1+s)
  let L := Real.log (2/δ)
  let L0 := Real.log (1/δ)
  let q := H*η^2/(1+s)
  let A := 32*(η^2)⁻¹*(L+s)+1
  let T := ⌈(8*L+16*ρ+16*lam+16*0)*H⌉₊
  let U := ⌈(8*L+16*ρ+16*lam+16*L)*H⌉₊
  have ⟨ηp,ηs,H16,ratio⟩ := screening_gap_scale hd hγ.2 hr hZ hw0 hwZ hwopt
  have Hpos : 0<H := by dsimp [H]; linarith
  have Wpos : 0<∑ j,w j := by simpa only [H,hwopt] using Hpos
  have ηpos : 0<η := ηp
  have sp : 0≤ s := Real.log_nonneg (by exact_mod_cast Finset.card_pos.mpr hZ.1)
  have ρp : 0≤ ρ := Real.log_nonneg ratio
  have lamp : 0≤ lam := Real.log_nonneg (by linarith only [sp])
  have ⟨L0p,Lp,LL,EL⟩ := screening_log_scales hδ
  have Lp' : 0≤ L := by dsimp [L]; linarith
  have qpos : 0<q := by dsimp [q]; positivity
  have A0 : 0≤ A := by dsimp [A]; positivity
  have hF (z : ι) (hz : z∈Z) : 1 ≤ ∑ j,w j*(screenWeight d γ r z j)^2 := hwZ z hz
  have TT : L/2-(T:ℝ)/(16*H) ≤ -(ρ+lam+0) :=
    screening_launch_tail (L:=L) (ρ:=ρ) (lam:=lam) (x:=0) Hpos
  have UU : L/2-(U:ℝ)/(16*H) ≤ -(ρ+lam+L) :=
    screening_launch_tail (L:=L) (ρ:=ρ) (lam:=lam) (x:=L) Hpos
  have TN : (T:ℝ)+A*q ≤ (40*L+16*ρ+16*lam+16*0+1)*H :=
    screening_launch_cost ηpos ηs H16 Lp ρp lamp (by norm_num) sp
  have UN : (U:ℝ)+A*q ≤ (40*L+16*ρ+16*lam+16*L+1)*H :=
    screening_launch_cost ηpos ηs H16 Lp ρp lamp Lp' sp
  have EQ : twoRound d γ δ Z r w = screenTester d γ r L Z T w none := by
    simpa [T,L,ρ,lam,s,H] using twoRound_eq_uncapped d γ δ Z r w
  rw [EQ]
  refine ⟨?_,?_,?_⟩
  · apply screenTester_valid_of_cap d hr.2 Lp' hδ.1.le EL Z hZ T w hw0 Wpos none
    intro P hp
    simp [screenCap]
  · refine iSup_le fun P => iSup_le fun hp => ?_
    have EM0 := expected_candidates_bound hd hγ.2 hr hZ.1 T w hw0 Wpos hwopt hF TT P hp
    have EM : (∫⁻ p, ((screenCandidates d γ r L Z T p.1 p.2).card:ENNReal)
        ∂screeningLaw w P) ≤ ENNReal.ofReal q := by
      simpa only [neg_zero,Real.exp_zero,mul_one] using EM0
    have M := screen_expected_cost_le d hr.2 Lp' Z hZ.1 T w hw0 Wpos none P qpos.le EM
    change (∫⁻ p : ScreenSpace ι, ((screenTester d γ r L Z T w none).cost p.1 p.2:ENNReal)
        ∂screeningLaw w P) ≤ _
    refine M.trans (ENNReal.ofReal_le_ofReal (TN.trans ?_))
    change (40*L+16*ρ+16*lam+16*0+1)*H ≤ H*(60*L0+16*ρ+16*lam+1)
    rw [mul_comm H]
    apply mul_le_mul_of_nonneg_right _ Hpos.le
    linarith only [LL]
  · let K := some ⌊q⌋₊
    let B := screenTester d γ r L Z U w K
    have VB : B.IsValid d γ δ := by
      apply screenTester_valid_of_cap d hr.2 Lp' hδ.1.le EL Z hZ U w hw0 Wpos K
      intro P hp
      have EM := expected_candidates_bound hd hγ.2 hr hZ.1 U w hw0 Wpos hwopt hF UU P hp
      rw [EL] at EM
      exact screenCap_markov d γ r L Z U (screeningLaw w P) qpos (div_nonneg hδ.1.le (by norm_num)) EM
    let R := (1216*(ρ+lam)+8450)*H*L0
    have R0 : 0 ≤ R := by dsimp [R]; positivity
    have BR (I : B.Ξ) (ω : ι → ℕ → ℝ) : (B.cost I ω:ℝ) ≤ R := by
      change (ℕ → ι) at I
      have UL : (U:ℝ)+A*q ≤ R := UN.trans (by
        dsimp only [R]
        rw [mul_assoc,mul_comm H L0,←mul_assoc]
        apply mul_le_mul_of_nonneg_right _ Hpos.le
        have J := mul_nonneg (show 0≤ ρ+lam by positivity) (show 0≤ L0-1 by linarith)
        nlinarith only [J,L0p,LL,ρp,lamp])
      let M := (screenCandidates d γ r L Z U I ω).card
      by_cases HC : screenCap K M
      · have MC : (M:ℝ) ≤ q :=
          (Nat.cast_le.mpr (show M≤ ⌊q⌋₊ from HC)).trans (Nat.floor_le qpos.le)
        calc
          _ ≤ (U:ℝ)+A*(M:ℝ) := screen_cost_le_linear d hr.2 Lp' Z U w K I ω
          _ ≤ _ := (add_le_add_right (mul_le_mul_of_nonneg_left MC A0) _).trans UL
      · have EC : B.cost I ω=U := by
          change (screenTester d γ r L Z U w K).cost I ω=U
          rw [screenTester_cost_eq]
          change U+(if screenCap K M then M*screenSecond η L M else 0)=U
          rw [if_neg HC,add_zero]
        rw [EC]
        exact (le_add_of_nonneg_right (mul_nonneg A0 qpos.le)).trans UL
    have HN : Bround 2 d γ δ ≤ (⌊R⌋₊:ENNReal) := by
      unfold Bround
      exact (iInf_le _ ⌊R⌋₊).trans (iInf_le _ ⟨B,VB,fun I ω => Nat.le_floor (BR I ω)⟩)
    exact HN.trans (by rw [←ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (Nat.floor_le R0))
end
