-- Prove2me | solution 1 for ReflectedRWLDP.SamplePath.Bstar_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:06:20.643861+00:00
-- url     : https://prove2.me/submissions/d2e9eb06-88c9-4b4f-839b-994c17774dcf

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_8f.hex_cc.Def_MFGLimit_LDP_LDP
import Definitions.hex_21.hex_1a.Def_ReflectedRWLDP_SamplePath_PathSpace
import Definitions.hex_d1.hex_c6.Def_ReflectedRWLDP_SamplePath_LDP
import Definitions.hex_90.hex_0c.Def_ReflectedRWLDP_SamplePath_Model
import Definitions.hex_fd.hex_1c.Def_ReflectedRWLDP_SamplePath_RateFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal


section Sec_Finite41

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

open BellWilliams2001.ThresholdPolicy in
/-- `Λ*(v)` is finite as soon as both `P(V ≥ v)` and `P(V ≤ v)` are positive. -/
lemma legendre_le_of_two_sided (P : Measure Ω) [IsFiniteMeasure P] (V : Ω → ℝ) (hV : Measurable V)
    (v : ℝ) (h1 : 0 < P {ω | v ≤ V ω}) (h2 : 0 < P {ω | V ω ≤ v}) :
    legendre (logMGF P V) v ≤ ((max (-Real.log (P {ω | v ≤ V ω}).toReal)
      (-Real.log (P {ω | V ω ≤ v}).toReal) : ℝ) : EReal) := by
  unfold legendre
  refine iSup_le fun θ => ?_
  have key : ∀ A : Set Ω, MeasurableSet A → (∀ ω ∈ A, θ * v ≤ θ * V ω) → 0 < P A →
      ((θ * v + Real.log (P A).toReal : ℝ) : EReal) ≤ logMGF P V θ := by
    intro A hA hAv hA0
    have hAt : P A ≠ ⊤ := measure_ne_top P A
    unfold logMGF
    calc ((θ * v + Real.log (P A).toReal : ℝ) : EReal)
        = ENNReal.log (ENNReal.ofReal (Real.exp (θ * v)) * P A) := by
          rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
            ENNReal.log_pos_real hA0.ne' hAt, EReal.coe_add]
      _ ≤ ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * V ω)) ∂P) := by
          apply ENNReal.log_le_log
          calc ENNReal.ofReal (Real.exp (θ * v)) * P A
              = ∫⁻ _ in A, ENNReal.ofReal (Real.exp (θ * v)) ∂P := (setLIntegral_const A _).symm
            _ ≤ ∫⁻ ω in A, ENNReal.ofReal (Real.exp (θ * V ω)) ∂P :=
                setLIntegral_mono' hA fun ω hω =>
                  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hAv ω hω))
            _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * V ω)) ∂P := setLIntegral_le_lintegral A _
  have fin : ∀ A : Set Ω, ((θ * v : ℝ) : EReal) - ((θ * v + Real.log (P A).toReal : ℝ) : EReal) =
      ((-Real.log (P A).toReal : ℝ) : EReal) := by
    intro A; rw [← EReal.coe_sub]; congr 1; ring
  rcases le_total 0 θ with hθ | hθ
  · have := key {ω | v ≤ V ω} (measurableSet_le measurable_const hV)
      (fun ω hω => mul_le_mul_of_nonneg_left hω hθ) h1
    calc ((θ * v : ℝ) : EReal) - logMGF P V θ
        ≤ ((θ * v : ℝ) : EReal) - ((θ * v + Real.log (P {ω | v ≤ V ω}).toReal : ℝ) : EReal) :=
          EReal.sub_le_sub le_rfl this
      _ = _ := fin _
      _ ≤ _ := EReal.coe_le_coe_iff.mpr (le_max_left _ _)
  · have := key {ω | V ω ≤ v} (measurableSet_le hV measurable_const)
      (fun ω hω => mul_le_mul_of_nonpos_left hω hθ) h2
    calc ((θ * v : ℝ) : EReal) - logMGF P V θ
        ≤ ((θ * v : ℝ) : EReal) - ((θ * v + Real.log (P {ω | V ω ≤ v}).toReal : ℝ) : EReal) :=
          EReal.sub_le_sub le_rfl this
      _ = _ := fin _
      _ ≤ _ := EReal.coe_le_coe_iff.mpr (le_max_right _ _)

/-- A positive-probability event `{V > 0}` contains a positive-probability event `{V ≥ c}`. -/
lemma exists_pos_level (P : Measure Ω) {V : Ω → ℝ} (h : 0 < P {ω | 0 < V ω}) :
    ∃ c > 0, 0 < P {ω | c ≤ V ω} := by
  by_contra hc
  push Not at hc
  have hU : {ω | 0 < V ω} = ⋃ n : ℕ, {ω | 1 / ((n : ℝ) + 1) ≤ V ω} := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro hω
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hω
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩
      exact lt_of_lt_of_le (by positivity) hn
  rw [hU, measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (hc _ (by positivity))] at h
  exact lt_irrefl _ h

/-- A real random variable with negative mean is negative with positive probability. -/
lemma prob_neg_pos (P : Measure Ω) [IsProbabilityMeasure P] {V : Ω → ℝ}
    (hmean : ∫ ω, V ω ∂P < 0) : 0 < P {ω | V ω < 0} := by
  by_contra h0
  push Not at h0
  have hae : ∀ᵐ ω ∂P, 0 ≤ V ω := by
    rw [ae_iff]
    simpa [not_le] using nonpos_iff_eq_zero.mp h0
  exact absurd (integral_nonneg_of_ae hae) (not_le.mpr hmean)

lemma intervalIntegral_eq_const {g : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hg : ∀ s ∈ Ioc a b, g s = k) : ∫ s in a..b, g s = (b - a) * k := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_fun measurableSet_Ioc hg,
    setIntegral_const]
  simp [Real.volume_Ioc, hab, smul_eq_mul]

lemma reflect_eq_self {ξ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : ∀ s ∈ Icc 0 t, 0 ≤ ξ s) :
    reflect ξ t = ξ t := by
  unfold reflect
  have : ∀ s : Icc (0 : ℝ) t, min (ξ s) 0 = 0 := fun s => min_eq_right (h s s.2)
  simp_rw [this]
  haveI : Nonempty (Icc (0 : ℝ) t) := ⟨⟨0, le_rfl, ht⟩⟩
  rw [ciInf_const, sub_zero]

/-- **`B*_y < ∞`**: the tent path from `y` (slope `c` up to `t₁`, then slope `−d` back to `0`) lies
in `𝔹_y` and has finite cost. -/
theorem Bstar_finite_proof (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) (h : Standing P U p) (y : ℝ)
    (hy : 0 ≤ y) : Bstar P U p y < ⊤ := by
  haveI := h.isProbability
  have hpp := h.p_pos
  set V := U 0
  have hVm : Measurable V := h.measurable 0
  obtain ⟨c, hc, hPc⟩ := exists_pos_level P h.assumption_2_3
  obtain ⟨d, hd, hPd'⟩ := exists_pos_level P (V := fun ω => -V ω)
    (by simpa using prob_neg_pos P h.mean_neg)
  have hPd : 0 < P {ω | V ω ≤ -d} := by
    have : {ω | V ω ≤ -d} = {ω | d ≤ -V ω} := by ext ω; simp only [mem_setOf_eq]; constructor <;> intro <;> linarith
    rw [this]; exact hPd'
  -- two-sided positivity at `c` and at `-d`
  have hc2 : 0 < P {ω | V ω ≤ c} :=
    lt_of_lt_of_le hPd (measure_mono fun ω (hω : V ω ≤ -d) => (by show V ω ≤ c; linarith))
  have hd2 : 0 < P {ω | -d ≤ V ω} :=
    lt_of_lt_of_le hPc (measure_mono fun ω (hω : c ≤ V ω) => (by show -d ≤ V ω; linarith))
  have hLc := legendre_le_of_two_sided P V hVm c hPc hc2
  have hLd := legendre_le_of_two_sided P V hVm (-d) hd2 hPd
  set Kc := max (-Real.log (P {ω | c ≤ V ω}).toReal) (-Real.log (P {ω | V ω ≤ c}).toReal)
  set Kd := max (-Real.log (P {ω | -d ≤ V ω}).toReal) (-Real.log (P {ω | V ω ≤ -d}).toReal)
  -- the tent path
  set t1 : ℝ := 2 * (1 + 1 / c)
  have ht1 : 0 < t1 := by positivity
  set T : ℝ := y + c * t1
  have hT : 0 < T := by positivity
  set t2 : ℝ := t1 + T / d
  have ht12 : t1 < t2 := by simp only [t2]; have : 0 < T / d := by positivity
                            linarith
  set ξ : ℝ → ℝ := fun t => y + c * min t t1 - d * max (t - t1) 0
  set g : ℝ → ℝ := fun s => if s ≤ t1 then c else -d
  have hξ1 : ∀ t, t ≤ t1 → ξ t = y + c * t := fun t ht => by
    simp only [ξ, min_eq_left ht, max_eq_right (by linarith : t - t1 ≤ 0)]; ring
  have hξ2 : ∀ t, t1 ≤ t → ξ t = T - d * (t - t1) := fun t ht => by
    simp only [ξ, T, min_eq_right ht, max_eq_left (by linarith : 0 ≤ t - t1)]
  have hξ0 : ξ 0 = y := by rw [hξ1 0 ht1.le]; ring
  have hξnn : ∀ s ∈ Icc 0 t2, 0 ≤ ξ s := by
    intro s hs
    rcases le_total s t1 with h1 | h1
    · rw [hξ1 s h1]; nlinarith [hs.1]
    · rw [hξ2 s h1]
      have : d * (s - t1) ≤ T := by
        have := hs.2; simp only [t2] at this
        have h' : s - t1 ≤ T / d := by linarith
        calc d * (s - t1) ≤ d * (T / d) := mul_le_mul_of_nonneg_left h' hd.le
          _ = T := by field_simp
      linarith
  have hξt2 : ξ t2 = 0 := by
    rw [hξ2 t2 ht12.le]; simp only [t2]; field_simp; ring
  -- exit time
  have hexit_le : exitTime ξ ≤ ENNReal.ofReal t2 := by
    unfold exitTime
    refine iInf_le_of_le t2 (iInf_le_of_le (by linarith) (iInf_le_of_le ?_ le_rfl))
    rw [reflect_eq_self (by linarith) fun s hs => hξnn s ⟨hs.1, hs.2⟩, hξt2]
  have hexit_ge : ENNReal.ofReal t1 ≤ exitTime ξ := by
    unfold exitTime
    refine le_iInf fun t => le_iInf fun htp => le_iInf fun hr => ?_
    by_contra hlt
    push Not at hlt
    have htt : t < t1 := (ENNReal.ofReal_lt_ofReal_iff ht1).mp hlt
    rw [reflect_eq_self htp.le fun s hs => hξnn s ⟨hs.1, by linarith [hs.2]⟩,
      hξ1 t htt.le] at hr
    nlinarith
  -- continuity and bounded variation
  have hξc : Continuous ξ := by
    simp only [ξ]; fun_prop
  have hξL : LipschitzWith (Real.toNNReal (c + d)) ξ := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by linarith)]
    have e1 := abs_min_sub_min_le_max a t1 b t1
    have e2 := abs_max_sub_max_le_max (a - t1) 0 (b - t1) 0
    simp only [sub_self, abs_zero] at e1 e2
    rw [show a - t1 - (b - t1) = a - b by ring] at e2
    rw [max_eq_left (abs_nonneg (a - b))] at e1 e2
    calc |ξ a - ξ b| = |c * (min a t1 - min b t1) - d * (max (a - t1) 0 - max (b - t1) 0)| := by
          simp only [ξ]; ring_nf
      _ ≤ |c * (min a t1 - min b t1)| + |d * (max (a - t1) 0 - max (b - t1) 0)| := abs_sub _ _
      _ = c * |min a t1 - min b t1| + d * |max (a - t1) 0 - max (b - t1) 0| := by
          rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hd]
      _ ≤ c * |a - b| + d * |a - b| := by gcongr
      _ = (c + d) * |a - b| := by ring
  have hBV : IsBVFrom0 ξ := by
    refine ⟨fun t _ => hξc.continuousWithinAt, fun t _ => ⟨ξ t,
      (hξc.tendsto t).mono_left nhdsWithin_le_nhds⟩, fun t ht => ?_⟩
    have := hξL.locallyBoundedVariationOn (Icc 0 t) 0 t ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
    rwa [inter_self] at this
  -- area
  have harea : 1 ≤ areaToExit p ξ := by
    unfold areaToExit
    have hsub : Ioo (t1 / 2) t1 ⊆ window (exitTime ξ) := by
      intro s hs
      refine ⟨by linarith [hs.1], lt_of_lt_of_le ?_ hexit_ge⟩
      exact (ENNReal.ofReal_lt_ofReal_iff ht1).mpr hs.2
    calc (1 : ℝ≥0∞) ≤ volume (Ioo (t1 / 2) t1) := by
          rw [Real.volume_Ioo]
          apply ENNReal.one_le_ofReal.mpr
          simp only [t1]
          have : 0 ≤ 1 / c := by positivity
          linarith
      _ = ∫⁻ _ in Ioo (t1 / 2) t1, 1 := (setLIntegral_one _).symm
      _ ≤ ∫⁻ s in Ioo (t1 / 2) t1, ENNReal.ofReal (reflect ξ s ^ p) := by
          apply setLIntegral_mono' measurableSet_Ioo
          intro s hs
          rw [reflect_eq_self (by linarith [hs.1]) fun u hu => hξnn u ⟨hu.1, by linarith [hu.2,
            hs.2]⟩, hξ1 s hs.2.le]
          apply ENNReal.one_le_ofReal.mpr
          apply Real.one_le_rpow _ hpp.le
          have h1 : c * (t1 / 2) = c + 1 := by simp only [t1]; field_simp
          nlinarith [hs.1]
      _ ≤ ∫⁻ s in window (exitTime ξ), ENNReal.ofReal (reflect ξ s ^ p) :=
          lintegral_mono_set hsub
  have hBset : ξ ∈ Bset p y := ⟨hBV, hξ0, harea⟩
  -- the Lebesgue decomposition
  set σ0 : StieltjesFunction ℝ := StieltjesFunction.const ℝ 0
  have hgm : Measurable g := Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hgb : ∀ s, ‖g s‖ ≤ max c d := fun s => by
    simp only [g, Real.norm_eq_abs]
    split_ifs
    · rw [abs_of_pos hc]; exact le_max_left _ _
    · rw [abs_neg, abs_of_pos hd]; exact le_max_right _ _
  have hgi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b =>
    intervalIntegrable_iff.mpr (Measure.integrableOn_of_bounded (M := max c d)
      (show volume (Ioc (min a b) (max a b)) ≠ ⊤ from measure_Ioc_lt_top.ne)
      hgm.aestronglyMeasurable (Eventually.of_forall hgb))
  have hint : ∀ t, 0 ≤ t → ξ t = ξ 0 + ∫ s in (0:ℝ)..t, g s := by
    intro t ht
    rcases le_total t t1 with h1 | h1
    · rw [intervalIntegral_eq_const ht (k := c) fun s hs => by
        simp only [g]; rw [if_pos (le_trans hs.2 h1)], hξ1 t h1, hξ0]; ring
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hgi 0 t1) (hgi t1 t),
        intervalIntegral_eq_const ht1.le (k := c) fun s hs => by simp only [g]; rw [if_pos hs.2],
        intervalIntegral_eq_const h1 (k := -d) fun s hs => by
          simp only [g]; rw [if_neg (not_le.mpr hs.1)],
        hξ2 t h1, hξ0]
      simp only [T]; ring
  have hrep : IsLebRep (Ici 0) ξ g σ0 σ0 := by
    refine ⟨fun t _ => Measure.integrableOn_of_bounded (M := max c d) measure_Icc_lt_top.ne
      hgm.aestronglyMeasurable (Eventually.of_forall hgb), fun t _ => rfl, fun t _ => rfl, ?_, ?_,
      fun t ht => ?_⟩
    · rw [StieltjesFunction.measure_const]; exact Measure.MutuallySingular.zero_left
    · rw [StieltjesFunction.measure_const]; exact Measure.MutuallySingular.zero_left
    · rw [hint t ht]; simp [σ0]
  -- the cost
  have hupTo : ∀ τ, upTo σ0 τ = 0 := fun τ => by
    unfold upTo; simp [σ0]
  have hΛ : ∀ s, LambdaStar P V (g s) ≤ ENNReal.ofReal (max Kc Kd) := by
    intro s
    unfold LambdaStar
    rw [← EReal.real_coe_toENNReal]
    apply EReal.toENNReal_le_toENNReal
    simp only [g]
    split_ifs
    · exact le_trans hLc (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
    · exact le_trans hLd (EReal.coe_le_coe_iff.mpr (le_max_right _ _))
  have hcost : cost P U (exitTime ξ) g σ0 σ0 < ⊤ := by
    unfold cost
    rw [hupTo, mul_zero, mul_zero, add_zero, add_zero]
    have hw : window (exitTime ξ) ⊆ Ioo 0 t2 := by
      intro s hs
      refine ⟨hs.1, ?_⟩
      have := lt_of_lt_of_le hs.2 hexit_le
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp this
    calc ∫⁻ s in window (exitTime ξ), LambdaStar P (U 0) (g s)
        ≤ ∫⁻ _ in Ioo 0 t2, ENNReal.ofReal (max Kc Kd) :=
          le_trans (lintegral_mono_set hw) (lintegral_mono fun s => hΛ s)
      _ = ENNReal.ofReal (max Kc Kd) * volume (Ioo 0 t2) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hrate : rateI P U y ξ ≤ cost P U (exitTime ξ) g σ0 σ0 := by
    unfold rateI
    rw [if_pos ⟨hξ0, hBV⟩]
    exact iInf_le_of_le g (iInf_le_of_le σ0 (iInf_le_of_le σ0 (iInf_le_of_le hrep le_rfl)))
  calc Bstar P U p y ≤ rateI P U y ξ := iInf₂_le ξ hBset
    _ ≤ _ := hrate
    _ < ⊤ := hcost

end ReflectedRWLDP.SamplePath

end Sec_Finite41

section Sec_Infra41

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### Variation -/

lemma eVariationOn_add_le (f g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => f x + g x) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le fun ⟨n, u, hu, us⟩ => ?_
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1)) + g (u (i + 1))) (f (u i) + g (u i))
      ≤ ∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) :=
        Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _
    _ = ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) +
          ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add (le_iSup_of_le ⟨n, u, hu, us⟩ le_rfl) (le_iSup_of_le ⟨n, u, hu, us⟩ le_rfl)

lemma boundedVariationOn_of_lipschitz {f : ℝ → ℝ} {C : NNReal} (hf : LipschitzWith C f) (a b : ℝ)
    (hab : a ≤ b) : BoundedVariationOn f (Icc a b) := by
  have := hf.locallyBoundedVariationOn (Icc a b) a b ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  rwa [inter_self] at this

/-! ### The reflection map -/

/-- A path of bounded variation on `[0,t]` is bounded below there. -/
lemma bdd_min_of_BV {ξ : ℝ → ℝ} {t : ℝ} (hξ : BoundedVariationOn ξ (Icc 0 t)) (ht : 0 ≤ t) :
    BddBelow (range fun s : Icc (0 : ℝ) t => min (ξ s) 0) := by
  refine ⟨min (ξ 0 - (eVariationOn ξ (Icc 0 t)).toReal) 0, ?_⟩
  rintro _ ⟨s, rfl⟩
  have he := eVariationOn.edist_le ξ s.2 (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl, ht⟩)
  have hd : |ξ s - ξ 0| ≤ (eVariationOn ξ (Icc 0 t)).toReal := by
    rw [← Real.dist_eq, dist_edist]
    exact ENNReal.toReal_mono hξ he
  simp only
  apply min_le_min_right
  linarith [(abs_le.mp hd).1]

lemma reflect_nonneg {ξ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hb : BddBelow (range fun s : Icc (0 : ℝ) t => min (ξ s) 0)) : 0 ≤ reflect ξ t := by
  unfold reflect
  have := ciInf_le hb ⟨t, ht, le_rfl⟩
  simp only at this
  linarith [min_le_left (ξ t) 0]

/-- **Lemma 5.1** (constant shift): adding `k ≥ 0` on `[0,t]` does not decrease `Ψ(ξ)(t)`. -/
lemma reflect_le_shift {ξ ζ : ℝ → ℝ} {t k : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k)
    (hb : BddBelow (range fun s : Icc (0 : ℝ) t => min (ξ s) 0))
    (hζ : ∀ s ∈ Icc 0 t, ζ s = ξ s + k) : reflect ξ t ≤ reflect ζ t := by
  unfold reflect
  haveI : Nonempty (Icc (0 : ℝ) t) := ⟨⟨0, le_rfl, ht⟩⟩
  have hbζ : BddBelow (range fun s : Icc (0 : ℝ) t => min (ζ s) 0) := by
    obtain ⟨m, hm⟩ := hb
    refine ⟨m, ?_⟩
    rintro _ ⟨s, rfl⟩
    have : m ≤ min (ξ s) 0 := hm ⟨s, rfl⟩
    show m ≤ min (ζ s) 0
    rw [hζ s s.2]
    exact le_trans this (min_le_min_right _ (by linarith))
  have key : (⨅ s : Icc (0 : ℝ) t, min (ζ s) 0) - k ≤ ⨅ s : Icc (0 : ℝ) t, min (ξ s) 0 := by
    rw [sub_le_iff_le_add]
    have : (⨅ s : Icc (0 : ℝ) t, min (ζ s) 0) - k ≤ ⨅ s : Icc (0 : ℝ) t, min (ξ s) 0 := by
      apply le_ciInf
      intro s
      have : (⨅ s : Icc (0 : ℝ) t, min (ζ s) 0) ≤ min (ζ s) 0 := ciInf_le hbζ s
      rw [hζ s s.2] at this
      have h2 : min (ξ s + k) 0 ≤ min (ξ s) 0 + k := by
        rcases le_total (ξ s) 0 with h | h
        · rw [min_eq_left h]; exact min_le_left _ _
        · rw [min_eq_right h]; exact le_trans (min_le_right _ _) (by linarith)
      linarith
    linarith
  rw [hζ t ⟨ht, le_rfl⟩]
  linarith

/-! ### Exit times and windows -/

lemma reflect_ne_zero_of_lt_exit {ξ : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hlt : ENNReal.ofReal t < exitTime ξ) : reflect ξ t ≠ 0 := by
  intro h0
  have : exitTime ξ ≤ ENNReal.ofReal t :=
    iInf_le_of_le t (iInf_le_of_le ht (iInf_le_of_le h0 le_rfl))
  exact absurd (lt_of_lt_of_le hlt this) (lt_irrefl _)

lemma ofReal_le_exitTime {ξ : ℝ → ℝ} {T : ℝ} (h : ∀ t, 0 < t → t < T → reflect ξ t ≠ 0) :
    ENNReal.ofReal T ≤ exitTime ξ := by
  unfold exitTime
  refine le_iInf fun t => le_iInf fun htp => le_iInf fun hr => ?_
  by_contra hlt
  push Not at hlt
  have htT : t < T := (ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1
  exact h t htp htT hr

lemma window_ofReal {T : ℝ} : window (ENNReal.ofReal T) = Ioo 0 T := by
  ext s
  simp only [window, mem_setOf_eq, mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (ENNReal.ofReal_lt_ofReal_iff'.mp h2).1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨h2, lt_trans h1 h2⟩⟩

lemma window_mono {τ τ' : ℝ≥0∞} (h : τ ≤ τ') : window τ ⊆ window τ' :=
  fun _ hs => ⟨hs.1, lt_of_lt_of_le hs.2 h⟩

lemma window_top : window ⊤ = Ioi 0 := by
  ext s; simp [window, ENNReal.ofReal_lt_top]

/-! ### The stopped Stieltjes function -/

/-- `σ(t ∧ T)`. -/
noncomputable def stopSt (σ : StieltjesFunction ℝ) (T : ℝ) : StieltjesFunction ℝ where
  toFun t := σ (min t T)
  mono' a b hab := σ.mono (min_le_min_right T hab)
  right_continuous' t := by
    show ContinuousWithinAt (fun s => σ (min s T)) (Ici t) t
    rcases lt_or_ge t T with h | h
    · have hc : ContinuousWithinAt (fun s => σ s) (Ici t) t := σ.right_continuous t
      apply hc.congr_of_eventuallyEq
      · filter_upwards [inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds h)] with s hs
        rw [min_eq_left hs.2.le]
      · rw [min_eq_left h.le]
    · apply (continuousWithinAt_const (b := σ T)).congr
      · intro s hs
        rw [min_eq_right (le_trans h hs)]
      · rw [min_eq_right h]

/-- `σ(t) − σ(t ∧ T)`. -/
noncomputable def restSt (σ : StieltjesFunction ℝ) (T : ℝ) : StieltjesFunction ℝ where
  toFun t := σ t - σ (min t T)
  mono' a b hab := by
    simp only
    rcases le_total b T with hb | hb
    · rw [min_eq_left hb, min_eq_left (le_trans hab hb)]; simp
    · rw [min_eq_right hb]
      rcases le_total a T with ha | ha
      · rw [min_eq_left ha]; linarith [σ.mono hab, σ.mono ha, σ.mono hb]
      · rw [min_eq_right ha]; linarith [σ.mono hab]
  right_continuous' t := by
    show ContinuousWithinAt (fun s => σ s - σ (min s T)) (Ici t) t
    exact (σ.right_continuous t).sub ((stopSt σ T).right_continuous t)

lemma stopSt_apply (σ : StieltjesFunction ℝ) (T t : ℝ) : stopSt σ T t = σ (min t T) := rfl

lemma stop_add_rest (σ : StieltjesFunction ℝ) (T : ℝ) : stopSt σ T + restSt σ T = σ := by
  ext t
  show σ (min t T) + (σ t - σ (min t T)) = σ t
  ring

lemma stopSt_singular {σ : StieltjesFunction ℝ} (hσ : σ.measure.MutuallySingular volume) (T : ℝ) :
    (stopSt σ T).measure.MutuallySingular volume := by
  have hle : (stopSt σ T).measure ≤ σ.measure := by
    conv_rhs => rw [← stop_add_rest σ T]
    rw [StieltjesFunction.measure_add]
    exact Measure.le_add_right le_rfl
  exact hσ.mono_ac (Measure.absolutelyContinuous_of_le hle) Measure.AbsolutelyContinuous.rfl

/-! ### `Λ*(µ) = 0` -/

variable {Ω : Type*} [MeasurableSpace Ω]

open BellWilliams2001.ThresholdPolicy in
lemma LambdaStar_mean (P : Measure Ω) [IsProbabilityMeasure P] {V : Ω → ℝ} (hV : Integrable V P) :
    LambdaStar P V (∫ ω, V ω ∂P) = 0 := by
  unfold LambdaStar
  apply le_antisymm _ zero_le
  rw [← EReal.toENNReal_coe (x := 0)]
  apply EReal.toENNReal_le_toENNReal
  unfold legendre
  refine iSup_le fun θ => ?_
  rw [EReal.coe_ennreal_zero, EReal.sub_nonpos]
  unfold logMGF
  by_cases hfin : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * V ω)) ∂P = ⊤
  · rw [hfin, ENNReal.log_top]; exact le_top
  have hmeas : AEStronglyMeasurable (fun ω => Real.exp (θ * V ω)) P :=
    (Real.continuous_exp.comp_aestronglyMeasurable (hV.aestronglyMeasurable.const_mul θ))
  have hint : Integrable (fun ω => Real.exp (θ * V ω)) P := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => (Real.exp_pos _).le)]
    exact lt_top_iff_ne_top.mpr hfin
  have hJ : Real.exp (∫ ω, θ * V ω ∂P) ≤ ∫ ω, Real.exp (θ * V ω) ∂P :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) (hV.const_mul θ) hint
  rw [integral_const_mul] at hJ
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => (Real.exp_pos _).le),
    ENNReal.log_ofReal_of_pos (lt_of_lt_of_le (Real.exp_pos _) hJ)]
  apply EReal.coe_le_coe_iff.mpr
  have := Real.log_le_log (Real.exp_pos _) hJ
  rwa [Real.log_exp] at this

end ReflectedRWLDP.SamplePath

end Sec_Infra41

section Sec_Anti41

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

lemma eVariationOn_add_const (f : ℝ → ℝ) (k : ℝ) (s : Set ℝ) :
    eVariationOn (fun x => f x + k) s ≤ eVariationOn f s := by
  refine le_trans (eVariationOn_add_le f (fun _ => k) s) ?_
  have h0 : eVariationOn (fun _ : ℝ => k) s = 0 :=
    eVariationOn.constant_on (Set.subsingleton_singleton.anti (by rintro _ ⟨_, _, rfl⟩; rfl))
  rw [h0, add_zero]

lemma IsBVFrom0.add_const {ξ : ℝ → ℝ} (hξ : IsBVFrom0 ξ) (k : ℝ) : IsBVFrom0 (fun t => ξ t + k) := by
  refine ⟨fun t ht => (hξ.1 t ht).add continuousWithinAt_const, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨l, hl⟩ := hξ.2.1 t ht
    exact ⟨l + k, hl.add_const k⟩
  · exact ne_top_of_le_ne_top (hξ.2.2 t ht) (eVariationOn_add_const ξ k _)

/-- Common final step: a competitor `ζ ∈ 𝔹_y` with a decomposition whose cost is below `c`. -/
lemma Bstar_le_of_competitor (P : Measure Ω) (U : ℕ → Ω → ℝ) (p y : ℝ) {ζ g : ℝ → ℝ}
    {σu σd : StieltjesFunction ℝ} (hζ : ζ ∈ Bset p y) (hrep : IsLebRep (Ici 0) ζ g σu σd)
    {c : ℝ≥0∞} (hc : cost P U (exitTime ζ) g σu σd ≤ c) : Bstar P U p y ≤ c := by
  refine le_trans (iInf₂_le ζ hζ) ?_
  unfold rateI
  rw [if_pos ⟨hζ.2.1, hζ.1⟩]
  exact iInf_le_of_le g (iInf_le_of_le σu (iInf_le_of_le σd (iInf_le_of_le hrep hc)))

/-- **Proposition 4.1 (i)**: `B*_y ≤ B*_x` for `0 ≤ x ≤ y`. -/
theorem Bstar_anti (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) (h : Standing P U p) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : Bstar P U p y ≤ Bstar P U p x := by
  haveI := h.isProbability
  set mu0 := ∫ ω, U 0 ω ∂P
  have hΛmu0 : LambdaStar P (U 0) mu0 = 0 := LambdaStar_mean P h.integrable
  set k := y - x
  have hk : 0 ≤ k := by simp only [k]; linarith
  conv_rhs => unfold Bstar
  refine le_iInf₂ fun ξ hξ => ?_
  obtain ⟨hBV, hξ0, harea⟩ := hξ
  unfold rateI
  rw [if_pos ⟨hξ0, hBV⟩]
  refine le_iInf fun g => le_iInf fun σu => le_iInf fun σd => le_iInf fun hrep => ?_
  have hbdd : ∀ t, 0 ≤ t → BddBelow (range fun s : Icc (0 : ℝ) t => min (ξ s) 0) :=
    fun t ht => bdd_min_of_BV (hBV.2.2 t ht) ht
  have hpos_of : ∀ t, 0 < t → ENNReal.ofReal t < exitTime ξ → 0 < reflect ξ t := fun t ht hlt =>
    lt_of_le_of_ne (reflect_nonneg ht.le (hbdd t ht.le))
      (Ne.symm (reflect_ne_zero_of_lt_exit ht hlt))
  by_cases hτ : exitTime ξ = ⊤
  · -- the path never exits: shift it up by `k`
    set ζ : ℝ → ℝ := fun t => ξ t + k
    have hζBV : IsBVFrom0 ζ := hBV.add_const k
    have hζ0 : ζ 0 = y := by simp only [ζ, k, hξ0]; ring
    have hrefl : ∀ t, 0 < t → reflect ξ t ≤ reflect ζ t := fun t ht =>
      reflect_le_shift ht.le hk (hbdd t ht.le) (fun s _ => rfl)
    have hexit : exitTime ζ = ⊤ := by
      apply ENNReal.eq_top_of_forall_nnreal_le
      intro r
      rw [← ENNReal.ofReal_coe_nnreal]
      apply ofReal_le_exitTime
      intro t ht _
      have := hpos_of t ht (by rw [hτ]; exact ENNReal.ofReal_lt_top)
      exact (lt_of_lt_of_le this (hrefl t ht)).ne'
    have hζB : ζ ∈ Bset p y := by
      refine ⟨hζBV, hζ0, le_trans harea ?_⟩
      unfold areaToExit
      rw [hτ, hexit, window_top]
      apply setLIntegral_mono' measurableSet_Ioi
      intro s hs
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
        (reflect_nonneg (le_of_lt hs) (hbdd s (le_of_lt hs))) (hrefl s hs) h.p_pos.le)
    have hζrep : IsLebRep (Ici 0) ζ g σu σd := by
      refine ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hrep.2.2.2.2.1, fun t ht => ?_⟩
      simp only [ζ]
      rw [hrep.2.2.2.2.2 t ht]; ring
    exact Bstar_le_of_competitor P U p y hζB hζrep (by rw [hexit, hτ])
  · -- stop at the exit time `T`, then follow the mean drift `mu0`
    set T := (exitTime ξ).toReal
    have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
    have hτT : exitTime ξ = ENNReal.ofReal T := (ENNReal.ofReal_toReal hτ).symm
    set ζ : ℝ → ℝ := fun t => ξ (min t T) + (k + mu0 * max (t - T) 0)
    set g' : ℝ → ℝ := fun s => if s ≤ T then g s else mu0
    set σu' := stopSt σu T
    set σd' := stopSt σd T
    have hZ1 : ∀ t, t ≤ T → ζ t = ξ t + k := fun t ht => by
      simp only [ζ, min_eq_left ht, max_eq_right (by linarith : t - T ≤ 0)]; ring
    have hZ2 : ∀ t, T ≤ t → ζ t = ξ T + k + mu0 * (t - T) := fun t ht => by
      simp only [ζ, min_eq_right ht, max_eq_left (by linarith : 0 ≤ t - T)]; ring
    have hζ0 : ζ 0 = y := by rw [hZ1 0 hT0, hξ0]; simp only [k]; ring
    -- bounded variation
    have hlin : LipschitzWith (Real.toNNReal |mu0|) (fun t : ℝ => k + mu0 * max (t - T) 0) := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg _)]
      have e := abs_max_sub_max_le_max (a - T) 0 (b - T) 0
      simp only [sub_self, abs_zero] at e
      rw [show a - T - (b - T) = a - b by ring, max_eq_left (abs_nonneg (a - b))] at e
      calc |k + mu0 * max (a - T) 0 - (k + mu0 * max (b - T) 0)|
          = |mu0| * |max (a - T) 0 - max (b - T) 0| := by rw [← abs_mul]; ring_nf
        _ ≤ |mu0| * |a - b| := by gcongr
    have hlinc : Continuous (fun t : ℝ => k + mu0 * max (t - T) 0) := hlin.continuous
    have hstopc : ∀ t, 0 ≤ t → ContinuousWithinAt (fun s => ξ (min s T)) (Ici t) t := by
      intro t ht
      rcases lt_or_ge t T with h1 | h1
      · apply (hBV.1 t ht).congr_of_eventuallyEq
        · filter_upwards [inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds h1)] with s hs
          rw [min_eq_left hs.2.le]
        · rw [min_eq_left h1.le]
      · apply (continuousWithinAt_const (b := ξ T)).congr
        · intro s hs; rw [min_eq_right (le_trans h1 hs)]
        · rw [min_eq_right h1]
    have hζBV : IsBVFrom0 ζ := by
      refine ⟨fun t ht => (hstopc t ht).add hlinc.continuousWithinAt, fun t ht => ?_,
        fun t ht => ?_⟩
      · rcases le_or_gt t T with h1 | h1
        · obtain ⟨l, hl⟩ := hBV.2.1 t ht
          refine ⟨l + k, (hl.add_const k).congr' ?_⟩
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact (hZ1 s (le_trans (le_of_lt hs) h1)).symm
        · refine ⟨ξ T + k + mu0 * (t - T), ?_⟩
          have hc : Continuous fun s : ℝ => ξ T + k + mu0 * (s - T) := by fun_prop
          refine ((hc.tendsto t).mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [inter_mem_nhdsWithin (Iio t) (Ioi_mem_nhds h1)] with s hs
          exact (hZ2 s hs.2.le).symm
      · refine ne_top_of_le_ne_top ?_ (eVariationOn_add_le _ _ _)
        refine ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top (hBV.2.2 T hT0) ?_,
          boundedVariationOn_of_lipschitz hlin 0 t ht⟩
        exact eVariationOn.comp_le_of_monotoneOn ξ (fun s => min s T)
          (fun a _ b _ hab => min_le_min_right T hab)
          (fun s hs => ⟨le_min hs.1 hT0, min_le_right _ _⟩)
    -- the decomposition
    have hg'int : ∀ t, 0 ≤ t → IntegrableOn g' (Icc 0 t) := by
      intro t ht
      have hsplit : Icc (0:ℝ) t = (Icc 0 t ∩ Iic T) ∪ (Icc 0 t ∩ Ioi T) := by
        rw [← inter_union_distrib_left, Iic_union_Ioi, inter_univ]
      rw [hsplit]
      refine IntegrableOn.union ?_ ?_
      · refine ((hrep.1 t ht).mono_set inter_subset_left).congr_fun (fun s hs => ?_)
          (measurableSet_Icc.inter measurableSet_Iic)
        simp only [g', if_pos (show s ≤ T from hs.2)]
      · refine (integrableOn_const (C := mu0)
          ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne).congr_fun (fun s hs => ?_)
          (measurableSet_Icc.inter measurableSet_Ioi)
        simp only [g', if_neg (not_le.mpr (show T < s from hs.2))]
    have hζrep : IsLebRep (Ici 0) ζ g' σu' σd' := by
      refine ⟨fun t ht => hg'int t ht, fun t ht => hrep.2.1 _ (le_trans (min_le_left _ _) ht),
        fun t ht => hrep.2.2.1 _ (le_trans (min_le_left _ _) ht),
        stopSt_singular hrep.2.2.2.1 T, stopSt_singular hrep.2.2.2.2.1 T, fun t ht => ?_⟩
      have ht' : (0:ℝ) ≤ t := ht
      have hEq : ∀ b, 0 ≤ b → b ≤ T → ∫ s in (0:ℝ)..b, g' s = ∫ s in (0:ℝ)..b, g s := by
        intro b hb hbT
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hb] at hs
        simp only [g', if_pos (le_trans hs.2 hbT)]
      rw [stopSt_apply, stopSt_apply, hζ0]
      rcases le_total t T with h1 | h1
      · rw [hZ1 t h1, hEq t ht' h1, min_eq_left h1, hrep.2.2.2.2.2 t ht', hξ0]
        simp only [k]; ring
      · have hii : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → IntervalIntegrable g' volume a b := by
          intro a b ha hab hbt
          apply IntegrableOn.intervalIntegrable
          rw [uIcc_of_le hab]
          exact (hg'int t ht').mono_set (Icc_subset_Icc ha hbt)
        rw [hZ2 t h1, ← intervalIntegral.integral_add_adjacent_intervals (hii 0 T le_rfl hT0 h1)
            (hii T t hT0 h1 le_rfl), hEq T hT0 le_rfl,
          intervalIntegral_eq_const h1 (k := mu0) fun s hs => by
            simp only [g', if_neg (not_le.mpr hs.1)],
          min_eq_right h1, hrep.2.2.2.2.2 T hT0, hξ0]
        simp only [k]; ring
    -- exit time and area
    have hrefl : ∀ t, 0 < t → t < T → reflect ξ t ≤ reflect ζ t := fun t ht htT =>
      reflect_le_shift ht.le hk (hbdd t ht.le) (fun s hs => hZ1 s (le_trans hs.2 htT.le))
    have hexit : ENNReal.ofReal T ≤ exitTime ζ := by
      apply ofReal_le_exitTime
      intro t ht htT
      have := hpos_of t ht (by rw [hτT]; exact (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨htT, by linarith⟩))
      exact (lt_of_lt_of_le this (hrefl t ht htT)).ne'
    have hζB : ζ ∈ Bset p y := by
      refine ⟨hζBV, hζ0, le_trans harea ?_⟩
      unfold areaToExit
      refine le_trans ?_ (lintegral_mono_set (window_mono hexit))
      rw [hτT, window_ofReal]
      apply setLIntegral_mono' measurableSet_Ioo
      intro s hs
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
        (reflect_nonneg hs.1.le (hbdd s hs.1.le)) (hrefl s hs.1 hs.2) h.p_pos.le)
    -- the cost
    refine Bstar_le_of_competitor P U p y hζB hζrep ?_
    unfold cost
    have hup : ∀ σ : StieltjesFunction ℝ, ∀ τ' : ℝ≥0∞,
        upTo (stopSt σ T) τ' ≤ upTo σ (exitTime ξ) := by
      intro σ τ'
      unfold upTo
      refine iSup_le fun t => iSup_le fun ht => iSup_le fun _ => ?_
      rw [stopSt_apply]
      refine le_iSup_of_le (min t T) (le_iSup_of_le (le_min ht hT0) (le_iSup_of_le ?_ le_rfl))
      rw [hτT]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    have hA : ∫⁻ s in window (exitTime ζ), LambdaStar P (U 0) (g' s) ≤
        ∫⁻ s in window (exitTime ξ), LambdaStar P (U 0) (g s) := by
      have hsub : window (exitTime ζ) ⊆ Ioi 0 := fun s hs => hs.1
      calc ∫⁻ s in window (exitTime ζ), LambdaStar P (U 0) (g' s)
          ≤ ∫⁻ s in Ioi 0, LambdaStar P (U 0) (g' s) := lintegral_mono_set hsub
        _ = (∫⁻ s in Ioc 0 T, LambdaStar P (U 0) (g' s)) +
              ∫⁻ s in Ioi T, LambdaStar P (U 0) (g' s) := by
            have hsplit := lintegral_union (μ := volume)
              (f := fun s => LambdaStar P (U 0) (g' s)) measurableSet_Ioi
              (Ioc_disjoint_Ioi_same (a := (0:ℝ)) (b := T))
            rw [Ioc_union_Ioi_eq_Ioi hT0] at hsplit
            exact hsplit
        _ = ∫⁻ s in Ioc 0 T, LambdaStar P (U 0) (g s) := by
            rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ≥0∞))
              (fun s hs => by simp only [g', if_neg (not_le.mpr (show T < s from hs)), hΛmu0]),
              lintegral_zero]
            simp only [add_zero]
            exact setLIntegral_congr_fun measurableSet_Ioc fun s hs => by
              simp only [g', if_pos hs.2]
        _ = ∫⁻ s in window (exitTime ξ), LambdaStar P (U 0) (g s) := by
            rw [hτT, window_ofReal]
            exact (setLIntegral_congr Ioo_ae_eq_Ioc).symm
    have h1 := hup σu (exitTime ζ)
    have h2 := hup σd (exitTime ζ)
    gcongr

end ReflectedRWLDP.SamplePath

end Sec_Anti41

section Sec_Shift41

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### Time shift of a Stieltjes function -/

/-- `t ↦ σ(t - d)`. -/
noncomputable def shiftSt (σ : StieltjesFunction ℝ) (d : ℝ) : StieltjesFunction ℝ where
  toFun t := σ (t - d)
  mono' a b hab := σ.mono (by linarith)
  right_continuous' t := by
    have hc : ContinuousWithinAt (fun s => σ s) (Ici (t - d)) (t - d) := σ.right_continuous (t - d)
    exact hc.comp (f := fun s : ℝ => s - d) (x := t) (continuous_sub_right d).continuousWithinAt
      (fun s hs => by simp only [mem_Ici] at hs ⊢; linarith)

lemma shiftSt_apply (σ : StieltjesFunction ℝ) (d t : ℝ) : shiftSt σ d t = σ (t - d) := rfl

lemma shiftSt_measure (σ : StieltjesFunction ℝ) (d : ℝ) :
    (shiftSt σ d).measure = σ.measure.map (· + d) := by
  refine Measure.ext_of_Ioc _ _ fun a b _ => ?_
  rw [StieltjesFunction.measure_Ioc, Measure.map_apply (measurable_add_const d) measurableSet_Ioc,
    preimage_add_const_Ioc, StieltjesFunction.measure_Ioc]
  rfl

lemma shiftSt_singular {σ : StieltjesFunction ℝ} (hσ : σ.measure.MutuallySingular volume) (d : ℝ) :
    (shiftSt σ d).measure.MutuallySingular volume := by
  obtain ⟨S, hS, h1, h2⟩ := hσ
  refine ⟨(fun x => x - d) ⁻¹' S, measurable_sub_const d hS, ?_, ?_⟩
  · rw [shiftSt_measure, Measure.map_apply (measurable_add_const d) (measurable_sub_const d hS)]
    convert h1 using 2
    ext x; simp
  · rw [← preimage_compl, (measurePreserving_sub_right volume d).measure_preimage
      hS.compl.nullMeasurableSet]
    exact h2

lemma measurableSet_window (τ : ℝ≥0∞) : MeasurableSet (window τ) :=
  measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- There is a positive level `c` with `Λ*(c) < ∞`. -/
lemma exists_finite_level (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) (h : Standing P U p) :
    ∃ c > 0, LambdaStar P (U 0) c < ⊤ := by
  haveI := h.isProbability
  obtain ⟨c, hc, hPc⟩ := exists_pos_level P h.assumption_2_3
  obtain ⟨d, hd, hPd'⟩ := exists_pos_level P (V := fun ω => -U 0 ω)
    (by simpa using prob_neg_pos P h.mean_neg)
  have hc2 : 0 < P {ω | U 0 ω ≤ c} :=
    lt_of_lt_of_le hPd' (measure_mono fun ω (hω : d ≤ -U 0 ω) => (show U 0 ω ≤ c by linarith))
  have hLc := legendre_le_of_two_sided P (U 0) (h.measurable 0) c hPc hc2
  refine ⟨c, hc, ?_⟩
  unfold LambdaStar
  refine lt_of_le_of_lt (EReal.toENNReal_le_toENNReal hLc) ?_
  rw [EReal.real_coe_toENNReal]
  exact ENNReal.ofReal_lt_top

/-- **Key step of Proposition 4.1 (ii)** (Lemma 5.2 type estimate): from `x` climb linearly with
slope `c` to `y`, then follow `ξ ∈ 𝔹_y`. -/
lemma Bstar_le_ramp (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) (h : Standing P U p) {x y c : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hc : 0 < c) {ξ : ℝ → ℝ} (hξ : ξ ∈ Bset p y) {g : ℝ → ℝ}
    {σu σd : StieltjesFunction ℝ} (hrep : IsLebRep (Ici 0) ξ g σu σd) :
    Bstar P U p x ≤ cost P U (exitTime ξ) g σu σd +
      LambdaStar P (U 0) c * ENNReal.ofReal ((y - x) / c) := by
  obtain ⟨hBV, hξ0, harea⟩ := hξ
  set d := (y - x) / c
  have hd : 0 < d := div_pos (by linarith) hc
  have hcd : x + c * d = y := by simp only [d]; field_simp; ring
  have hy : 0 ≤ y := by linarith
  set ζ : ℝ → ℝ := fun t => if t < d then x + c * t else ξ (t - d)
  set g' : ℝ → ℝ := fun s => if s ≤ d then c else g (s - d)
  have hZ1 : ∀ t, t ≤ d → ζ t = x + c * t := fun t ht => by
    rcases lt_or_eq_of_le ht with h1 | h1
    · simp only [ζ, if_pos h1]
    · simp only [ζ, h1, lt_irrefl, if_false, sub_self, hξ0, hcd]
  have hZ2 : ∀ t, d ≤ t → ζ t = ξ (t - d) := fun t ht => by
    simp only [ζ, if_neg (not_lt.mpr ht)]
  have hζ0 : ζ 0 = x := by rw [hZ1 0 hd.le]; ring
  have hζnn : ∀ s, 0 ≤ s → s ≤ d → 0 ≤ ζ s := fun s hs hsd => by
    rw [hZ1 s hsd]; positivity
  -- bounded variation
  have hramp : LipschitzWith (Real.toNNReal c) (fun t : ℝ => x + c * t) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hc.le,
      show x + c * a - (x + c * b) = c * (a - b) by ring, abs_mul, abs_of_pos hc]
  have hvar : ∀ T, d ≤ T → eVariationOn ζ (Icc 0 T) ≠ ⊤ := by
    intro T hT
    have hsplit := eVariationOn.Icc_add_Icc ζ (s := univ) hd.le hT (mem_univ d)
    simp only [univ_inter] at hsplit
    rw [← hsplit]
    refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
    · rw [eVariationOn.eq_of_eqOn (f' := fun t : ℝ => x + c * t) fun s hs => hZ1 s hs.2]
      exact boundedVariationOn_of_lipschitz hramp 0 d hd.le
    · rw [eVariationOn.eq_of_eqOn (f' := ξ ∘ fun t => t - d) fun s hs => hZ2 s hs.1,
        eVariationOn.comp_eq_of_monotoneOn ξ _ (fun a _ b _ hab => by linarith),
        image_sub_const_Icc, sub_self]
      exact hBV.2.2 (T - d) (by linarith)
  have hζBV : IsBVFrom0 ζ := by
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · rcases lt_or_ge t d with h1 | h1
      · have hc' : ContinuousWithinAt (fun t : ℝ => x + c * t) (Ici t) t :=
          hramp.continuous.continuousWithinAt
        apply hc'.congr_of_eventuallyEq
        · filter_upwards [inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds h1)] with s hs
          exact hZ1 s hs.2.le
        · exact hZ1 t h1.le
      · have hc' : ContinuousWithinAt (ξ ∘ fun s => s - d) (Ici t) t :=
          (hBV.1 (t - d) (by linarith)).comp (f := fun s : ℝ => s - d) (x := t)
            (continuous_sub_right d).continuousWithinAt
            (fun s hs => by simp only [mem_Ici] at hs ⊢; linarith)
        exact hc'.congr (fun s hs => hZ2 s (le_trans h1 hs)) (hZ2 t h1)
    · rcases le_or_gt t d with h1 | h1
      · refine ⟨x + c * t, ((hramp.continuous.tendsto t).mono_left nhdsWithin_le_nhds).congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hZ1 s (le_trans (le_of_lt hs) h1)).symm
      · obtain ⟨l, hl⟩ := hBV.2.1 (t - d) (by linarith)
        refine ⟨l, ?_⟩
        have ht' : Tendsto (fun s => s - d) (𝓝[<] t) (𝓝[<] (t - d)) := by
          apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          · exact ((continuous_sub_right d).tendsto t).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with s hs
            simp only [mem_Iio] at hs ⊢; linarith
        refine (hl.comp ht').congr' ?_
        filter_upwards [inter_mem_nhdsWithin (Iio t) (Ioi_mem_nhds h1)] with s hs
        exact (hZ2 s hs.2.le).symm
    · refine ne_top_of_le_ne_top (hvar (t + d) (by linarith)) ?_
      exact eVariationOn.mono ζ (Icc_subset_Icc le_rfl (by linarith))
  -- the reflected path
  have hbζ : ∀ t, 0 ≤ t → BddBelow (range fun s : Icc (0 : ℝ) t => min (ζ s) 0) :=
    fun t ht => bdd_min_of_BV (hζBV.2.2 t ht) ht
  have hbξ : ∀ t, 0 ≤ t → BddBelow (range fun s : Icc (0 : ℝ) t => min (ξ s) 0) :=
    fun t ht => bdd_min_of_BV (hBV.2.2 t ht) ht
  have hR1 : ∀ t, 0 ≤ t → t ≤ d → reflect ζ t = x + c * t := fun t ht htd => by
    rw [reflect_eq_self ht fun s hs => hζnn s hs.1 (le_trans hs.2 htd), hZ1 t htd]
  have hR2 : ∀ t, d ≤ t → reflect ζ t = reflect ξ (t - d) := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hd.le ht
    have htd : 0 ≤ t - d := by linarith
    unfold reflect
    rw [hZ2 t ht]
    congr 1
    haveI : Nonempty (Icc (0 : ℝ) (t - d)) := ⟨⟨0, le_rfl, htd⟩⟩
    haveI : Nonempty (Icc (0 : ℝ) t) := ⟨⟨0, le_rfl, ht0⟩⟩
    apply le_antisymm
    · refine le_ciInf fun s => ?_
      have := ciInf_le (hbζ t ht0) ⟨s + d, by linarith [s.2.1], by linarith [s.2.2]⟩
      simp only at this
      rwa [hZ2 _ (by linarith [s.2.1]), add_sub_cancel_right] at this
    · refine le_ciInf fun s => ?_
      rcases lt_or_ge (s : ℝ) d with h1 | h1
      · have h0 := ciInf_le (hbξ (t - d) htd) ⟨0, le_rfl, htd⟩
        simp only [hξ0, min_eq_right hy] at h0
        rw [min_eq_right (hζnn s s.2.1 h1.le)]
        exact h0
      · have := ciInf_le (hbξ (t - d) htd) ⟨s - d, by linarith, by linarith [s.2.2]⟩
        simp only at this
        rw [hZ2 s h1]
        exact this
  -- exit time
  have hiff : ∀ t, 0 < t → (reflect ζ t = 0 ↔ d < t ∧ reflect ξ (t - d) = 0) := by
    intro t ht
    rcases le_or_gt t d with h1 | h1
    · rw [hR1 t ht.le h1]
      constructor
      · intro h0; nlinarith
      · intro h0; linarith [h0.1]
    · rw [hR2 t h1.le]
      exact ⟨fun h0 => ⟨h1, h0⟩, fun h0 => h0.2⟩
  have hexit : exitTime ζ = ENNReal.ofReal d + exitTime ξ := by
    apply le_antisymm
    · conv_rhs => unfold exitTime
      rw [ENNReal.add_iInf]
      refine le_iInf fun s => ?_
      rw [ENNReal.add_iInf]
      refine le_iInf fun hs => ?_
      rw [ENNReal.add_iInf]
      refine le_iInf fun hr => ?_
      unfold exitTime
      refine iInf_le_of_le (s + d) (iInf_le_of_le (by linarith) (iInf_le_of_le ?_ ?_))
      · exact ((hiff (s + d) (by linarith)).mpr ⟨by linarith, by rwa [add_sub_cancel_right]⟩)
      · rw [ENNReal.ofReal_add hs.le hd.le, add_comm]
    · conv_lhs => unfold exitTime
      refine le_iInf fun t => le_iInf fun ht => le_iInf fun hr => ?_
      obtain ⟨hdt, hr'⟩ := (hiff t ht).mp hr
      have : exitTime ξ ≤ ENNReal.ofReal (t - d) := by
        unfold exitTime
        exact iInf_le_of_le (t - d) (iInf_le_of_le (by linarith) (iInf_le_of_le hr' le_rfl))
      calc ENNReal.ofReal d + exitTime ξ ≤ ENNReal.ofReal d + ENNReal.ofReal (t - d) := by gcongr
        _ = ENNReal.ofReal t := by
            rw [← ENNReal.ofReal_add hd.le (by linarith)]; congr 1; ring
  -- the shifted window
  have hsubE : MeasurableEmbedding (fun s : ℝ => s - d) := (MeasurableEquiv.subRight d).measurableEmbedding
  have hpres : MeasurePreserving (fun s : ℝ => s - d) volume volume :=
    measurePreserving_sub_right volume d
  have hpre_sub : (fun s : ℝ => s - d) ⁻¹' window (exitTime ξ) ⊆ window (exitTime ζ) := by
    intro s hs
    obtain ⟨h1, h2⟩ := hs
    simp only at h1 h2
    refine ⟨by linarith, ?_⟩
    rw [hexit, show s = d + (s - d) by ring, ENNReal.ofReal_add hd.le h1.le]
    exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top h2
  have hζB : ζ ∈ Bset p x := by
    refine ⟨hζBV, hζ0, le_trans harea ?_⟩
    unfold areaToExit
    rw [← hpres.setLIntegral_comp_preimage_emb hsubE]
    refine le_trans ?_ (lintegral_mono_set hpre_sub)
    apply setLIntegral_mono' (measurable_sub_const d (measurableSet_window _))
    intro s hs
    obtain ⟨h1, _⟩ := hs
    simp only at h1
    rw [hR2 s (by linarith)]
  -- the decomposition
  have hg'int : ∀ t, 0 ≤ t → IntegrableOn g' (Icc 0 t) := by
    intro t ht
    have hsplit : Icc (0:ℝ) t = (Icc 0 t ∩ Iic d) ∪ (Icc 0 t ∩ Ioi d) := by
      rw [← inter_union_distrib_left, Iic_union_Ioi, inter_univ]
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_const (C := c)
          ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne).congr_fun
          (fun s hs => ?_) (measurableSet_Icc.inter measurableSet_Iic)
      simp only [g', if_pos (show s ≤ d from hs.2)]
    · have hI : IntervalIntegrable g volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (hrep.1 t ht)
      have hI2 := hI.comp_sub_right d
      rw [zero_add, intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at hI2
      refine (hI2.mono_set ?_).congr_fun (fun s hs => ?_)
        (measurableSet_Icc.inter measurableSet_Ioi)
      · intro s hs; exact ⟨hs.2.le, by linarith [hs.1.2]⟩
      · simp only [g', if_neg (not_le.mpr (show d < s from hs.2))]
  have hζrep : IsLebRep (Ici 0) ζ g' (shiftSt σu d) (shiftSt σd d) := by
    refine ⟨fun t ht => hg'int t ht, fun t ht => hrep.2.1 _ (by linarith),
      fun t ht => hrep.2.2.1 _ (by linarith),
      shiftSt_singular hrep.2.2.2.1 d, shiftSt_singular hrep.2.2.2.2.1 d, fun t ht => ?_⟩
    have ht' : (0:ℝ) ≤ t := ht
    rw [shiftSt_apply, shiftSt_apply, hζ0]
    rcases le_total t d with h1 | h1
    · rw [hZ1 t h1, intervalIntegral_eq_const ht' (k := c) fun s hs => by
          simp only [g', if_pos (le_trans hs.2 h1)],
        hrep.2.1 _ (by linarith), hrep.2.2.1 _ (by linarith)]
      ring
    · have hii : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → IntervalIntegrable g' volume a b := by
        intro a b ha hab hbt
        apply IntegrableOn.intervalIntegrable
        rw [uIcc_of_le hab]
        exact (hg'int t ht').mono_set (Icc_subset_Icc ha hbt)
      have hsec : ∫ s in d..t, g' s = ∫ s in (0:ℝ)..(t - d), g s := by
        rw [show (0:ℝ) = d - d by ring, ← intervalIntegral.integral_comp_sub_right]
        apply intervalIntegral.integral_congr_ae
        refine Eventually.of_forall fun s hs => ?_
        rw [uIoc_of_le h1] at hs
        simp only [g', if_neg (not_le.mpr hs.1)]
      rw [hZ2 t h1, ← intervalIntegral.integral_add_adjacent_intervals (hii 0 d le_rfl hd.le h1)
          (hii d t hd.le h1 le_rfl), hsec,
        intervalIntegral_eq_const hd.le (k := c) fun s hs => by simp only [g', if_pos hs.2],
        hrep.2.2.2.2.2 (t - d) (show (0:ℝ) ≤ t - d by linarith), hξ0, ← hcd]
      ring
  -- the cost
  refine Bstar_le_of_competitor P U p x hζB hζrep ?_
  unfold cost
  have hup : ∀ σ : StieltjesFunction ℝ, (∀ t, t ≤ 0 → σ t = 0) →
      upTo (shiftSt σ d) (exitTime ζ) ≤ upTo σ (exitTime ξ) := by
    intro σ hσ0
    unfold upTo
    refine iSup_le fun t => iSup_le fun ht => iSup_le fun hle => ?_
    rw [shiftSt_apply]
    rcases le_or_gt t d with h1 | h1
    · rw [hσ0 _ (by linarith), ENNReal.ofReal_zero]; exact bot_le
    · refine le_iSup_of_le (t - d) (le_iSup_of_le (by linarith) (le_iSup_of_le ?_ le_rfl))
      rw [hexit, show t = d + (t - d) by ring, ENNReal.ofReal_add hd.le (by linarith)] at hle
      exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle
  have hA : ∫⁻ s in window (exitTime ζ), LambdaStar P (U 0) (g' s) ≤
      (∫⁻ s in window (exitTime ξ), LambdaStar P (U 0) (g s)) +
        LambdaStar P (U 0) c * ENNReal.ofReal d := by
    have hcover : window (exitTime ζ) ⊆ Ioc 0 d ∪ (fun s : ℝ => s - d) ⁻¹' window (exitTime ξ) := by
      intro s hs
      obtain ⟨h1, h2⟩ := hs
      rcases le_or_gt s d with h3 | h3
      · exact Or.inl ⟨h1, h3⟩
      · refine Or.inr ⟨by simp only; linarith, ?_⟩
        simp only
        rw [hexit, show s = d + (s - d) by ring, ENNReal.ofReal_add hd.le (by linarith)] at h2
        exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp h2
    calc ∫⁻ s in window (exitTime ζ), LambdaStar P (U 0) (g' s)
        ≤ ∫⁻ s in Ioc 0 d ∪ (fun s : ℝ => s - d) ⁻¹' window (exitTime ξ),
            LambdaStar P (U 0) (g' s) := lintegral_mono_set hcover
      _ ≤ (∫⁻ s in Ioc 0 d, LambdaStar P (U 0) (g' s)) +
            ∫⁻ s in (fun s : ℝ => s - d) ⁻¹' window (exitTime ξ), LambdaStar P (U 0) (g' s) :=
          lintegral_union_le _ _ _
      _ = LambdaStar P (U 0) c * ENNReal.ofReal d +
            ∫⁻ s in window (exitTime ξ), LambdaStar P (U 0) (g s) := by
          congr 1
          · rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => LambdaStar P (U 0) c)
              (fun s hs => by simp only [g', if_pos hs.2]), setLIntegral_const, Real.volume_Ioc,
              sub_zero]
          · rw [← hpres.setLIntegral_comp_preimage_emb hsubE (fun b => LambdaStar P (U 0) (g b))]
            apply setLIntegral_congr_fun (measurable_sub_const d (measurableSet_window _))
            intro s hs
            obtain ⟨h1, _⟩ := hs
            simp only at h1
            simp only [g', if_neg (not_le.mpr (show d < s by linarith))]
      _ = _ := add_comm _ _
  have h1 := hup σu hrep.2.1
  have h2 := hup σd hrep.2.2.1
  calc (∫⁻ s in window (exitTime ζ), LambdaStar P (U 0) (g' s)) +
        (thetaPlus P (U 0)).toENNReal * upTo (shiftSt σu d) (exitTime ζ) +
        (-thetaMinus P (U 0)).toENNReal * upTo (shiftSt σd d) (exitTime ζ)
      ≤ ((∫⁻ s in window (exitTime ξ), LambdaStar P (U 0) (g s)) +
        LambdaStar P (U 0) c * ENNReal.ofReal d) +
        (thetaPlus P (U 0)).toENNReal * upTo σu (exitTime ξ) +
        (-thetaMinus P (U 0)).toENNReal * upTo σd (exitTime ξ) := by gcongr
    _ = _ := by ring

/-- **Proposition 4.1 (ii)** (Lipschitz-type bound, cf. Lemma 5.2): `B*_x ≤ B*_y + L (y - x)`. -/
theorem Bstar_shift (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) (h : Standing P U p) :
    ∃ L : NNReal, ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      Bstar P U p x ≤ Bstar P U p y + ENNReal.ofReal (L * (y - x)) := by
  obtain ⟨c, hc, hfin⟩ := exists_finite_level P U p h
  set Λc := LambdaStar P (U 0) c
  refine ⟨Real.toNNReal (Λc.toReal / c), fun x y hx hxy => ?_⟩
  rcases eq_or_lt_of_le hxy with hxy' | hxy'
  · subst hxy'; exact le_self_add
  have hK : ENNReal.ofReal (Real.toNNReal (Λc.toReal / c) * (y - x)) =
      Λc * ENNReal.ofReal ((y - x) / c) := by
    rw [Real.coe_toNNReal _ (div_nonneg ENNReal.toReal_nonneg hc.le),
      show Λc.toReal / c * (y - x) = Λc.toReal * ((y - x) / c) by ring,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne]
  rw [hK, ← tsub_le_iff_right]
  conv_rhs => unfold Bstar
  refine le_iInf₂ fun ξ hξ => ?_
  unfold rateI
  rw [if_pos ⟨hξ.2.1, hξ.1⟩]
  refine le_iInf fun g => le_iInf fun σu => le_iInf fun σd => le_iInf fun hrep => ?_
  exact tsub_le_iff_right.mpr (Bstar_le_ramp P U p h hx hxy' hc hξ hrep)

end ReflectedRWLDP.SamplePath

end Sec_Shift41

section Sec_Pos41a

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

lemma integrable_exp_of_expMoment {P : Measure Ω} {V : Ω → ℝ} (hV : Measurable V) {θ : ℝ}
    (h : expMoment P V θ < ⊤) : Integrable (fun ω => Real.exp (θ * V ω)) P :=
  ⟨(Real.measurable_exp.comp (measurable_const.mul hV)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr h⟩

lemma expMoment_lt_top_of_integrable {P : Measure Ω} {V : Ω → ℝ} {θ : ℝ}
    (h : Integrable (fun ω => Real.exp (θ * V ω)) P) : expMoment P V θ < ⊤ :=
  (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp h.2

lemma logMGF_eq_cgf {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → ℝ} {θ : ℝ}
    (h : Integrable (fun ω => Real.exp (θ * V ω)) P) :
    BellWilliams2001.ThresholdPolicy.logMGF P V θ = ((cgf V P θ : ℝ) : EReal) := by
  have hl : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * V ω)) ∂P = ENNReal.ofReal (mgf V P θ) :=
    (ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  rw [hl, ENNReal.log_ofReal_of_pos (mgf_pos' (IsProbabilityMeasure.ne_zero P) h)]
  rfl

lemma zero_mem_interior_integrableExpSet {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ}
    (h : Standing P U p) : (0 : ℝ) ∈ interior (integrableExpSet (U 0) P) := by
  obtain ⟨hm, hp⟩ := h.assumption_2_1
  unfold thetaMinus at hm
  unfold thetaPlus at hp
  obtain ⟨θ1, hθ1⟩ := iInf_lt_iff.mp hm
  obtain ⟨hf1, hθ1'⟩ := iInf_lt_iff.mp hθ1
  obtain ⟨θ2, hθ2⟩ := lt_iSup_iff.mp hp
  obtain ⟨hf2, hθ2'⟩ := lt_iSup_iff.mp hθ2
  have h1 : θ1 < 0 := by exact_mod_cast hθ1'
  have h2 : 0 < θ2 := by exact_mod_cast hθ2'
  have hI1 : θ1 ∈ integrableExpSet (U 0) P := integrable_exp_of_expMoment (h.measurable 0) hf1
  have hI2 : θ2 ∈ integrableExpSet (U 0) P := integrable_exp_of_expMoment (h.measurable 0) hf2
  have hsub : Icc θ1 θ2 ⊆ integrableExpSet (U 0) P := by
    have := (convex_integrableExpSet (X := U 0) (μ := P)).segment_subset hI1 hI2
    rwa [segment_eq_Icc (by linarith)] at this
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (Ioo_mem_nhds h1 h2)
    (Ioo_subset_Icc_self.trans hsub))

/-- For every `κ > 0` there is `θ > 0` with `E e^{θU} < ∞` and `Λ(θ) ≤ θ(µ + κ)`: the cumulant
generating function has derivative `µ` at `0`. -/
lemma exists_theta_small {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ θ > 0, expMoment P (U 0) θ < ⊤ ∧ BellWilliams2001.ThresholdPolicy.logMGF P (U 0) θ ≤
      ((θ * (∫ ω, U 0 ω ∂P) + θ * κ : ℝ) : EReal) := by
  haveI := h.isProbability
  have h0 := zero_mem_interior_integrableExpSet h
  have hd : HasDerivAt (cgf (U 0) P) (∫ ω, U 0 ω ∂P) 0 := by
    have := (analyticAt_cgf h0).differentiableAt.hasDerivAt
    rwa [deriv_cgf_zero h0, probReal_univ, div_one] at this
  have ht := hd.tendsto_slope_zero_right
  have e1 := ht.eventually (Iio_mem_nhds (show ∫ ω, U 0 ω ∂P < ∫ ω, U 0 ω ∂P + κ by linarith))
  have e2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ interior (integrableExpSet (U 0) P) :=
    nhdsWithin_le_nhds (isOpen_interior.mem_nhds h0)
  have e3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, ht2, ht3⟩ := (e1.and (e2.and e3)).exists
  have hI : Integrable (fun ω => Real.exp (t * U 0 ω)) P := by
    have h' : t ∈ integrableExpSet (U 0) P := interior_subset ht2
    exact h'
  refine ⟨t, ht3, expMoment_lt_top_of_integrable hI, ?_⟩
  rw [logMGF_eq_cgf hI]
  simp only [mem_Iio, zero_add, cgf_zero, sub_zero, smul_eq_mul] at ht1
  have : cgf (U 0) P t ≤ t * (∫ ω, U 0 ω ∂P) + t * κ := by
    have := (inv_mul_lt_iff₀ ht3).mp ht1
    linarith
  exact_mod_cast this

open BellWilliams2001.ThresholdPolicy in
lemma LambdaStar_ge_linear {P : Measure Ω} {V : Ω → ℝ} {θ L : ℝ} (hL : logMGF P V θ ≤ (L : EReal))
    (v : ℝ) : ENNReal.ofReal (θ * v - L) ≤ LambdaStar P V v := by
  unfold LambdaStar
  rw [← EReal.real_coe_toENNReal]
  apply EReal.toENNReal_le_toENNReal
  refine le_trans ?_ (le_iSup _ θ)
  rw [EReal.coe_sub]
  exact EReal.sub_le_sub le_rfl hL

end ReflectedRWLDP.SamplePath

end Sec_Pos41a

section Sec_Pos41b

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-- A right-continuous path started at a positive level stays positive strictly before its exit
time. -/
lemma pos_before_exit {ξ : ℝ → ℝ} (hrc : ∀ t, 0 ≤ t → ContinuousWithinAt ξ (Ici t) t)
    (hy : 0 < ξ 0) {s : ℝ} (hs : 0 ≤ s) (hlt : ENNReal.ofReal s < exitTime ξ) : 0 < ξ s := by
  by_contra hneg
  push Not at hneg
  set A := {u | u ∈ Icc 0 s ∧ ξ u ≤ 0}
  have hsA : s ∈ A := ⟨⟨hs, le_rfl⟩, hneg⟩
  have hbdd : BddBelow A := ⟨0, fun u hu => hu.1.1⟩
  set s0 := sInf A
  have hs0s : s0 ≤ s := csInf_le hbdd hsA
  have hs00 : 0 ≤ s0 := le_csInf ⟨s, hsA⟩ fun u hu => hu.1.1
  have hbelow : ∀ u, 0 ≤ u → u < s0 → 0 < ξ u := by
    intro u hu hus
    by_contra hc
    push Not at hc
    exact absurd (csInf_le hbdd ⟨⟨hu, by linarith⟩, hc⟩) (not_le.mpr hus)
  have hξs0 : ξ s0 ≤ 0 := by
    by_contra hc
    push Not at hc
    have hev : ∀ᶠ u in 𝓝[≥] s0, 0 < ξ u := (hrc s0 hs00).eventually (Ioi_mem_nhds hc)
    obtain ⟨η, hη, hηs⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hev
    have : η ≤ s0 := le_csInf ⟨s, hsA⟩ fun u hu => by
      by_contra hc2
      push Not at hc2
      have := hηs ⟨csInf_le hbdd hu, hc2⟩
      exact absurd hu.2 (not_le.mpr this)
    exact absurd hη (not_lt.mpr this)
  have hs0pos : 0 < s0 := by
    rcases eq_or_lt_of_le hs00 with h0 | h0
    · rw [← h0] at hξs0; linarith
    · exact h0
  have hrefl : reflect ξ s0 = 0 := by
    unfold reflect
    have hb : ∀ u : Icc (0:ℝ) s0, ξ s0 ≤ min (ξ u) 0 := fun u => by
      rcases eq_or_lt_of_le u.2.2 with h1 | h1
      · rw [h1, min_eq_left hξs0]
      · rw [min_eq_right (hbelow u u.2.1 h1).le]; exact hξs0
    have hinf : ⨅ u : Icc (0:ℝ) s0, min (ξ u) 0 = ξ s0 := by
      apply le_antisymm
      · have := ciInf_le ⟨ξ s0, by rintro _ ⟨u, rfl⟩; exact hb u⟩
          (⟨s0, hs00, le_rfl⟩ : Icc (0:ℝ) s0)
        simpa [min_eq_left hξs0] using this
      · haveI : Nonempty (Icc (0:ℝ) s0) := ⟨⟨s0, hs00, le_rfl⟩⟩
        exact le_ciInf hb
    rw [hinf, sub_self]
  have : exitTime ξ ≤ ENNReal.ofReal s0 := by
    unfold exitTime
    exact iInf_le_of_le s0 (iInf_le_of_le hs0pos (iInf_le_of_le hrefl le_rfl))
  exact absurd (lt_of_lt_of_le hlt (this.trans (ENNReal.ofReal_le_ofReal hs0s))) (lt_irrefl _)

/-- `∫_0^{ŷ/m} (ŷ - m s)^p ds = ŷ^{p+1} / (m (p+1))`. -/
lemma integral_drift_rpow {yh m p : ℝ} (hyh : 0 < yh) (hm : 0 < m) (hp : 0 < p) :
    ∫ s in (0:ℝ)..(yh / m), (yh - m * s) ^ p = yh ^ (p + 1) / (m * (p + 1)) := by
  rw [intervalIntegral.integral_comp_sub_mul (fun x => x ^ p) hm.ne',
    show yh - m * (yh / m) = 0 by field_simp; ring, mul_zero, sub_zero,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero, smul_eq_mul]
  field_simp

lemma lintegral_drift_rpow {yh m p : ℝ} (hyh : 0 < yh) (hm : 0 < m) (hp : 0 < p) :
    ∫⁻ s in Ioo 0 (yh / m), ENNReal.ofReal ((yh - m * s) ^ p) =
      ENNReal.ofReal (yh ^ (p + 1) / (m * (p + 1))) := by
  have hc : Continuous fun s : ℝ => (yh - m * s) ^ p :=
    (Real.continuous_rpow_const hp.le).comp (by fun_prop)
  have hT : 0 ≤ yh / m := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((hc.integrableOn_Icc (a := 0) (b := yh / m)).mono_set Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
        apply Real.rpow_nonneg
        have : m * s ≤ yh := by
          have := hs.2
          calc m * s ≤ m * (yh / m) := by gcongr
            _ = yh := by field_simp
        linarith),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT,
    integral_drift_rpow hyh hm hp]

lemma ofReal_integral_le_lintegral' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have hp : Integrable (fun x => max (f x) 0) μ := hf.pos_part
  calc ENNReal.ofReal (∫ x, f x ∂μ) ≤ ENNReal.ofReal (∫ x, max (f x) 0 ∂μ) :=
        ENNReal.ofReal_le_ofReal (integral_mono hf hp fun x => le_max_left _ _)
    _ = ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun x => le_max_right _ _)
    _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
        congr 1; ext x
        rcases le_total (f x) 0 with h | h
        · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
        · rw [max_eq_left h]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Positivity of `B*_y`** for `0 < y < ȳ` (Proposition 4.1 (iii), p. 28). -/
theorem Bstar_pos_of_pos (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) (h : Standing P U p) {y : ℝ}
    (hy0 : 0 < y) (hyb : y < ybar P U p) : 0 < Bstar P U p y := by
  haveI := h.isProbability
  have hp := h.p_pos
  set mu0 := ∫ ω, U 0 ω ∂P
  set m := -mu0
  have hm : 0 < m := by simp only [m]; linarith [h.mean_neg]
  set yb := ybar P U p
  set yh := (y + yb) / 2
  have hyh : y < yh := by simp only [yh]; linarith
  have hyhb : yh < yb := by simp only [yh]; linarith
  have hyh0 : 0 < yh := by linarith
  set δ := yh - y
  have hδ : 0 < δ := by simp only [δ]; linarith
  set T := yh / m
  have hT : 0 < T := by positivity
  set κ := δ / (2 * T)
  have hκ : 0 < κ := by positivity
  obtain ⟨θ, hθ, hfin, hL⟩ := exists_theta_small h hκ
  set L := θ * mu0 + θ * κ
  set ε := θ * δ / 2
  have hε : 0 < ε := by positivity
  -- the area threshold
  have hyb_eq : yb ^ (p + 1) = m * (p + 1) := by
    simp only [yb, ybar, alpha, m, abs_of_neg h.mean_neg]
    rw [← Real.rpow_mul (by have := h.mean_neg; positivity)]
    rw [show 1 / (1 + p) * (p + 1) = 1 by field_simp; ring, Real.rpow_one]
  have hsmall : yh ^ (p + 1) / (m * (p + 1)) < 1 := by
    rw [div_lt_one (by positivity), ← hyb_eq]
    exact Real.rpow_lt_rpow hyh0.le hyhb (by linarith)
  -- the bound
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hε) ?_
  unfold Bstar
  refine le_iInf₂ fun ξ hξ => ?_
  obtain ⟨hBV, hξ0, harea⟩ := hξ
  unfold rateI
  rw [if_pos ⟨hξ0, hBV⟩]
  refine le_iInf fun g => le_iInf fun σu => le_iInf fun σd => le_iInf fun hrep => ?_
  have hpos : ∀ s, 0 ≤ s → ENNReal.ofReal s < exitTime ξ → 0 < ξ s :=
    fun s hs hlt => pos_before_exit hBV.1 (by rw [hξ0]; exact hy0) hs hlt
  -- a time `s ≤ T` before exit where `ξ(s) ≥ ŷ + µ s`
  have hfind : ∃ s, 0 < s ∧ ENNReal.ofReal s < exitTime ξ ∧ s ≤ T ∧ yh + mu0 * s ≤ ξ s := by
    by_cases hc : ENNReal.ofReal T < exitTime ξ
    · refine ⟨T, hT, hc, le_rfl, ?_⟩
      have hmu : mu0 ≠ 0 := ne_of_lt h.mean_neg
      have : yh + mu0 * T = 0 := by
        have e : mu0 * (yh / -mu0) = -yh := by field_simp
        simp only [T, m, e]; ring
      rw [this]; exact (hpos T hT.le hc).le
    · push Not at hc
      by_contra hno
      push Not at hno
      have hwin : window (exitTime ξ) ⊆ Ioo 0 T := fun s hs =>
        ⟨hs.1, (ENNReal.ofReal_lt_ofReal_iff hT).mp (lt_of_lt_of_le hs.2 hc)⟩
      have hA : areaToExit p ξ ≤ ENNReal.ofReal (yh ^ (p + 1) / (m * (p + 1))) := by
        unfold areaToExit
        rw [← lintegral_drift_rpow hyh0 hm hp]
        refine le_trans (setLIntegral_mono' (measurableSet_window _) fun s hs => ?_)
          (lintegral_mono_set hwin)
        have hξnn : ∀ u ∈ Icc 0 s, 0 ≤ ξ u := fun u hu =>
          (hpos u hu.1 (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu.2) hs.2)).le
        rw [reflect_eq_self hs.1.le hξnn]
        have h1 := hno s hs.1 hs.2 (hwin hs).2.le
        apply ENNReal.ofReal_le_ofReal
        apply Real.rpow_le_rpow (hξnn s ⟨hs.1.le, le_rfl⟩) _ hp.le
        simp only [m]; linarith
      have := lt_of_le_of_lt (le_trans harea hA) (ENNReal.ofReal_lt_one.mpr hsmall)
      exact lt_irrefl _ this
  obtain ⟨s, hs0, hsexit, hsT, hξs⟩ := hfind
  -- the cost of reaching `ξ(s)`
  have hrep_s := hrep.2.2.2.2.2 s hs0.le
  rw [hξ0] at hrep_s
  have hσd : 0 ≤ σd s := by rw [← hrep.2.2.1 0 le_rfl]; exact σd.mono hs0.le
  have hgint : IntegrableOn g (Ioo 0 s) := (hrep.1 s hs0.le).mono_set Ioo_subset_Icc_self
  have hint : ∫ u in Ioo 0 s, (θ * g u - L) = θ * (∫ u in (0:ℝ)..s, g u) - s * L := by
    rw [integral_sub (hgint.const_mul θ) (integrableOn_const (by simp)), integral_const_mul,
      setIntegral_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs0.le]
    simp [Real.volume_Ioo, hs0.le, smul_eq_mul, measureReal_def]
  have hA : ENNReal.ofReal (θ * (∫ u in (0:ℝ)..s, g u) - s * L) ≤
      ∫⁻ u in window (exitTime ξ), LambdaStar P (U 0) (g u) := by
    rw [← hint]
    refine le_trans (ofReal_integral_le_lintegral' ((hgint.const_mul θ).sub
      (integrableOn_const (by simp)))) ?_
    refine le_trans (setLIntegral_mono' measurableSet_Ioo fun u _ => LambdaStar_ge_linear hL (g u))
      (lintegral_mono_set fun u hu => ⟨hu.1, lt_of_le_of_lt
        (ENNReal.ofReal_le_ofReal hu.2.le) hsexit⟩)
  have hB : ENNReal.ofReal (θ * σu s) ≤
      (thetaPlus P (U 0)).toENNReal * upTo σu (exitTime ξ) := by
    rw [ENNReal.ofReal_mul hθ.le]
    gcongr
    · rw [← EReal.real_coe_toENNReal]
      apply EReal.toENNReal_le_toENNReal
      unfold thetaPlus
      exact le_iSup₂_of_le θ hfin le_rfl
    · unfold upTo
      exact le_iSup_of_le s (le_iSup_of_le hs0.le (le_iSup_of_le hsexit.le le_rfl))
  have hkey : ε ≤ θ * (∫ u in (0:ℝ)..s, g u) - s * L + θ * σu s := by
    have e1 : θ * (∫ u in (0:ℝ)..s, g u) + θ * σu s = θ * (ξ s - y + σd s) := by
      rw [hrep_s]; ring
    have e2 : θ * (yh + mu0 * s - y) ≤ θ * (ξ s - y + σd s) := by
      apply mul_le_mul_of_nonneg_left _ hθ.le; linarith
    have e3 : s * (θ * κ) ≤ T * (θ * κ) := by
      apply mul_le_mul_of_nonneg_right hsT; positivity
    have e4 : T * (θ * κ) = θ * δ / 2 := by simp only [κ]; field_simp
    simp only [ε, L, δ] at *
    nlinarith
  calc ENNReal.ofReal ε ≤ ENNReal.ofReal (θ * (∫ u in (0:ℝ)..s, g u) - s * L + θ * σu s) :=
        ENNReal.ofReal_le_ofReal hkey
    _ ≤ ENNReal.ofReal (θ * (∫ u in (0:ℝ)..s, g u) - s * L) + ENNReal.ofReal (θ * σu s) :=
        ENNReal.ofReal_add_le
    _ ≤ (∫⁻ u in window (exitTime ξ), LambdaStar P (U 0) (g u)) +
          (thetaPlus P (U 0)).toENNReal * upTo σu (exitTime ξ) := add_le_add hA hB
    _ ≤ cost P U (exitTime ξ) g σu σd := by
        unfold cost
        exact le_self_add

/-- **Proposition 4.1 (iii)**, positivity: `B*_y > 0` for `y ∈ [0, ȳ)`. -/
theorem Bstar_pos_proof (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) (h : Standing P U p) (y : ℝ)
    (hy : y ∈ Ico 0 (ybar P U p)) : 0 < Bstar P U p y := by
  rcases eq_or_lt_of_le hy.1 with h0 | h0
  · subst h0
    have hb : 0 < ybar P U p := hy.2
    have h1 := Bstar_pos_of_pos P U p h (y := ybar P U p / 2) (by positivity) (by linarith)
    exact lt_of_lt_of_le h1 (Bstar_anti P U p h le_rfl (by positivity))
  · exact Bstar_pos_of_pos P U p h h0 hy.2

end ReflectedRWLDP.SamplePath

end Sec_Pos41b

open ReflectedRWLDP.SamplePath in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) (y : ℝ) (hy : y ∈ Ico 0 (ybar P U p)) : 0 < Bstar P U p y :=
  Bstar_pos_proof P U p h y hy
