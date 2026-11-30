-- Prove2me | solution 1 for Avram2004.EX.S_C_upos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:17.138487+00:00
-- url     : https://prove2.me/submissions/5a198224-e9da-4b84-976b-4ddb029e33df

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs
import Theorems.hex_0d.hex_b3.Thm_Avram2004_EX_S_C_region
import Theorems.hex_df.hex_b8.Thm_Avram2004_EX_S_W_mono

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Nat Interval

namespace Avram2004.EX.EXTEND

open Avram2004.Markov92562e40

section Landau
variable {Ω : Type*} {m : MeasurableSpace Ω}

lemma mem_ies_of_nonneg {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ}
    (hYm : AEMeasurable Y μ) (hY : ∀ᵐ ω ∂μ, Y ω ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ integrableExpSet Y μ := by
  refine Integrable.mono' (integrable_const (1:ℝ)) ?_ ?_
  · exact (Real.measurable_exp.comp_aemeasurable (hYm.const_mul t)).aestronglyMeasurable
  · filter_upwards [hY] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht hω)

lemma ies_upclosed {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ}
    (hYm : AEMeasurable Y μ) (hY : ∀ᵐ ω ∂μ, Y ω ≤ 0) {t s : ℝ}
    (ht : t ∈ integrableExpSet Y μ) (hts : t ≤ s) : s ∈ integrableExpSet Y μ := by
  rcases le_total 0 s with hs | hs
  · exact mem_ies_of_nonneg hYm hY hs
  · exact (convex_iff_ordConnected.mp convex_integrableExpSet).out ht
      (mem_ies_of_nonneg hYm hY le_rfl) ⟨hts, hs⟩

theorem landau {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ}
    (hYm : AEMeasurable Y μ) (hY : ∀ᵐ ω ∂μ, Y ω ≤ 0) {U : Set ℝ} (hUo : IsOpen U)
    (hUup : ∀ t ∈ U, ∀ s, t ≤ s → s ∈ U) {R : ℝ → ℝ} (hR : AnalyticOnNhd ℝ R U)
    {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc12 : c1 < c2) (hsub : Ioo c1 c2 ⊆ U)
    (heq : EqOn (mgf Y μ) R (Ioo c1 c2)) :
    ∀ t ∈ U, Integrable (fun ω => Real.exp (t * Y ω)) μ ∧ mgf Y μ t = R t := by
  set J := integrableExpSet Y μ with hJdef
  have hJ0 : ∀ t, 0 ≤ t → t ∈ J := fun t ht => mem_ies_of_nonneg hYm hY ht
  have hJup : ∀ t ∈ J, ∀ s, t ≤ s → s ∈ J := fun t ht s hs => ies_upclosed hYm hY ht hs
  set z0 := (c1 + c2) / 2 with hz0def
  have hz0 : z0 ∈ Ioo c1 c2 := ⟨by rw [hz0def]; linarith, by rw [hz0def]; linarith⟩
  have hident : ∀ V : Set ℝ, IsOpen V → IsPreconnected V → V ⊆ U → V ⊆ J → z0 ∈ V →
      EqOn (mgf Y μ) R V := by
    intro V hVo hVc hVU hVJ hz0V
    have hVi : V ⊆ interior J := interior_maximal hVJ hVo
    exact (analyticOnNhd_mgf.mono hVi).eqOn_of_preconnected_of_eventuallyEq (hR.mono hVU) hVc
      hz0V (heq.eventuallyEq_of_mem (Ioo_mem_nhds hz0.1 hz0.2))
  have hUJ : U ⊆ J := by
    intro t0 ht0U
    by_contra ht0J
    have hJlb : ∀ j ∈ J, t0 < j := fun j hj => lt_of_not_ge fun h => ht0J (hJup j hj t0 h)
    have hJne : J.Nonempty := ⟨0, hJ0 0 le_rfl⟩
    have hbdd : BddBelow J := ⟨t0, fun j hj => (hJlb j hj).le⟩
    set a := sInf J with hadef
    have hta : t0 ≤ a := le_csInf hJne fun j hj => (hJlb j hj).le
    have haU : a ∈ U := hUup t0 ht0U a hta
    have ha0 : a ≤ 0 := csInf_le hbdd (hJ0 0 le_rfl)
    have hIoiJ : Ioi a ⊆ J := fun t ht => by
      obtain ⟨j, hjJ, hjt⟩ := exists_lt_of_csInf_lt hJne ht
      exact hJup j hjJ t hjt.le
    have hIoiU : Ioi a ⊆ U := fun t ht => hUup a haU t (le_of_lt ht)
    have hEq : EqOn (mgf Y μ) R (Ioi a) :=
      hident _ isOpen_Ioi isPreconnected_Ioi hIoiU hIoiJ (by show a < z0; linarith [hz0.1])
    obtain ⟨p, r, hp⟩ := hR a haU
    obtain ⟨ρn, hρpos, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
    have hρpos' : (0 : ℝ) < ρn := by exact_mod_cast hρpos
    set ρ : ℝ := (ρn : ℝ) with hρdef
    have hy : ((‖(ρ / 4 : ℝ)‖₊ : ℝ≥0) : ℝ≥0∞) < r := by
      refine lt_of_le_of_lt ?_ hρr
      rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    have hser := hp.changeOrigin hy
    set t1 := a + ρ / 4 with ht1def
    have ht1int : t1 ∈ interior J :=
      interior_maximal hIoiJ isOpen_Ioi (by show a < t1; rw [ht1def]; linarith)
    have hmgf := hasFPowerSeriesAt_mgf ht1int
    have hev : R =ᶠ[𝓝 t1] mgf Y μ := by
      filter_upwards [Ioi_mem_nhds (show a < t1 by rw [ht1def]; linarith)] with t ht
      exact (hEq ht).symm
    have hpq := hser.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hmgf hev
    rw [hpq] at hser
    set z : ℝ := -(ρ / 2) with hzdef
    have hzmem : z ∈ Metric.eball (0 : ℝ) (r - ‖(ρ / 4 : ℝ)‖₊) := by
      rw [Metric.mem_eball, edist_zero_right]
      rw [lt_tsub_iff_right]
      refine lt_of_le_of_lt ?_ hρr
      rw [enorm_eq_nnnorm, ← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      simp only [NNReal.coe_add, coe_nnnorm, Real.norm_eq_abs, hzdef, abs_neg]
      rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
      linarith
    have hsum := hser.hasSum hzmem
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hsum
    set c : ℕ → ℝ := fun n => μ[fun ω => Y ω ^ n * Real.exp (t1 * Y ω)] / n ! with hcdef

    set g : ℕ → Ω → ℝ := fun n ω => (z * Y ω) ^ n / n ! * Real.exp (t1 * Y ω) with hgdef
    have hgint : ∀ n, Integrable (g n) μ := by
      intro n
      have := (integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht1int n).const_mul
        (z ^ n / n !)
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp only [hgdef, mul_pow]; ring
    have hgnn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ g n ω := by
      intro n
      filter_upwards [hY] with ω hω
      have : 0 ≤ z * Y ω := mul_nonneg_of_nonpos_of_nonpos (by rw [hzdef]; linarith) hω
      positivity
    have hgI : ∀ n, ∫ ω, g n ω ∂μ = c n * z ^ n := by
      intro n
      have : (fun ω => g n ω) = fun ω => (z ^ n / n !) * (Y ω ^ n * Real.exp (t1 * Y ω)) := by
        funext ω; simp only [hgdef, mul_pow]; ring
      rw [this, integral_const_mul, hcdef]; ring
    have hcnn : ∀ n, 0 ≤ c n * z ^ n := fun n => by
      rw [← hgI n]; exact integral_nonneg_of_ae (hgnn n)
    have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (Real.exp ((t1 + z) * Y ω)) =
        ∑' n, ENNReal.ofReal (g n ω) := by
      filter_upwards [hY] with ω hω
      have hzY : 0 ≤ z * Y ω := mul_nonneg_of_nonpos_of_nonpos (by rw [hzdef]; linarith) hω
      have hs := (NormedSpace.expSeries_div_hasSum_exp (z * Y ω)).mul_right
        (Real.exp (t1 * Y ω))
      rw [← Real.exp_eq_exp_ℝ] at hs
      show _ = ∑' n, ENNReal.ofReal ((z * Y ω) ^ n / n ! * Real.exp (t1 * Y ω))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable,
        hs.tsum_eq, ← Real.exp_add]
      congr 2; ring
    have hlin : ∫⁻ ω, ENNReal.ofReal (Real.exp ((t1 + z) * Y ω)) ∂μ =
        ENNReal.ofReal (R (t1 + z)) := by
      rw [lintegral_congr_ae hpt, lintegral_tsum]
      · rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hcnn hsum.summable]
        congr 1; funext n
        rw [← ofReal_integral_eq_lintegral_ofReal (hgint n) (hgnn n), hgI n]
      · intro n
        exact ENNReal.measurable_ofReal.comp_aemeasurable (hgint n).aemeasurable
    have ht2 : t1 + z ∈ J := by
      refine (lintegral_ofReal_ne_top_iff_integrable ?_ ?_).mp ?_
      · exact (Real.measurable_exp.comp_aemeasurable (hYm.const_mul _)).aestronglyMeasurable
      · exact Eventually.of_forall fun ω => (Real.exp_pos _).le
      · rw [hlin]; exact ENNReal.ofReal_ne_top
    have := csInf_le hbdd ht2
    rw [ht1def, hzdef] at this
    linarith
  have hUi : U ⊆ interior J := interior_maximal hUJ hUo
  have hUc : IsPreconnected U := by
    have : U.OrdConnected := ⟨fun x hx y _ z hz => hUup x hx z hz.1⟩
    exact this.isPreconnected
  intro t ht
  exact ⟨hUJ ht, hident U hUo hUc subset_rfl hUJ (hsub hz0) ht⟩

end Landau

section Analytic

lemma abs_le_of_mem_uIoc {x y : ℝ} (hy : y ∈ Ι 0 x) : |y| ≤ |x| := by
  rcases Set.mem_uIoc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_pos h1, abs_of_pos (h1.trans_le h2)]; exact h2
  · rw [abs_of_nonpos h2, abs_of_neg (by linarith)]; linarith

lemma analytic_lap {f : ℝ → ℝ} (hfm : Measurable f) (hf0 : ∀ y, 0 ≤ f y) (x : ℝ)
    (hfi : IntervalIntegrable f volume 0 x) (v : ℝ) :
    AnalyticAt ℝ (fun v => ∫ y in (0:ℝ)..x, Real.exp (-(v * y)) * f y) v := by
  set ν : Measure ℝ := (volume.restrict (Ι 0 x)).withDensity
    (fun y => ((f y).toNNReal : ℝ≥0∞)) with hν
  have hmeas : Measurable (fun y => (f y).toNNReal) := hfm.real_toNNReal
  have hfiOn : IntegrableOn f (Ι 0 x) volume := (intervalIntegrable_iff).mp hfi
  have hall : ∀ t, t ∈ integrableExpSet (fun y : ℝ => -y) ν := by
    intro t
    show Integrable (fun y => Real.exp (t * -y)) ν
    rw [hν, integrable_withDensity_iff_integrable_smul hmeas]
    refine Integrable.mono' (hfiOn.const_mul (Real.exp (|t| * |x|))) ?_ ?_
    · exact (hmeas.coe_nnreal_real.aestronglyMeasurable).smul
        (by fun_prop : Continuous fun y : ℝ => Real.exp (t * -y)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
      have hb : Real.exp (t * -y) ≤ Real.exp (|t| * |x|) := by
        apply Real.exp_le_exp.mpr
        calc t * -y ≤ |t * -y| := le_abs_self _
          _ = |t| * |y| := by rw [abs_mul, abs_neg]
          _ ≤ |t| * |x| := mul_le_mul_of_nonneg_left (abs_le_of_mem_uIoc hy) (abs_nonneg t)
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hf0 y), Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (hf0 y), abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right hb (hf0 y)
  have hint : interior (integrableExpSet (fun y : ℝ => -y) ν) = univ := by
    rw [eq_univ_of_forall hall, interior_univ]
  have han : AnalyticAt ℝ (mgf (fun y : ℝ => -y) ν) v := analyticAt_mgf (by rw [hint]; trivial)
  have heq : (fun v => ∫ y in (0:ℝ)..x, Real.exp (-(v * y)) * f y) =
      fun v => (if (0:ℝ) ≤ x then (1:ℝ) else -1) * mgf (fun y : ℝ => -y) ν v := by
    funext w
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_eq_mul]
    simp only [mgf]
    rw [hν, integral_withDensity_eq_integral_smul hmeas]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hf0 y)]
    rw [show w * -y = -(w * y) by ring]; ring
  rw [heq]; exact analyticAt_const.mul han

variable {Ω : Type*} [MeasurableSpace Ω]

lemma WW_eq (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) {u : ℝ} (hu : 0 ≤ u) (x : ℝ) :
    WW P X u x = Shared.scaleFun (Shared.tilt P X 0) u x := by
  show Shared.scaleFunExt (Shared.tilt P X 0) u x = _
  rw [Shared.scaleFunExt, if_pos hu]

lemma WW_nonneg (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) {u : ℝ} (hu : 0 ≤ u) (x : ℝ) :
    0 ≤ WW P X u x := by
  rw [WW_eq P X hu]; exact (Avram2004.H48e.scaleFun_props _ _).1 x

lemma WW_eq_zero (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) {u : ℝ} (hu : 0 ≤ u) {x : ℝ} (hx : x ≤ 0) :
    WW P X u x = 0 := by
  rw [WW_eq P X hu]; exact (Avram2004.H48e.scaleFun_props _ _).2 x hx

lemma lap_analytic (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hmono : Monotone (WW P X u)) (x v : ℝ) :
    AnalyticAt ℝ (fun v => ∫ y in (0:ℝ)..x, Real.exp (-(v * y)) * WW P X u y) v :=
  analytic_lap hmono.measurable (fun y => WW_nonneg P X hu y) x hmono.intervalIntegrable v

lemma RHSu_analyticAt (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hmono : Monotone (WW P X u)) (k z : ℝ) {v : ℝ}
    (hv : v ∈ interior (integrableExpSet (X 1) P)) :
    AnalyticAt ℝ (fun v => RHSu P X u v k z) v := by
  have hL := lap_analytic P X hu hmono
  have hψ : AnalyticAt ℝ (fun v => Shared.psi P X v) v := analyticAt_cgf hv
  have hZ : ∀ x, AnalyticAt ℝ (fun v => ZZ P X u v x) v := by
    intro x
    unfold ZZ
    exact ((analyticAt_id.mul analyticAt_const).rexp').mul
      (analyticAt_const.add ((analyticAt_const.sub hψ).mul (hL x v)))
  unfold RHSu
  exact ((analyticAt_id.mul analyticAt_const).neg.rexp').mul ((hZ _).sub
    ((analyticAt_const.mul ((analyticAt_id.mul (hZ k)).add
      ((analyticAt_const.sub hψ).mul analyticAt_const))).div_const))

lemma RHSu_cwa (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hmono : Monotone (WW P X u)) (k z : ℝ) {v : ℝ} {S : Set ℝ}
    (hψ : ContinuousWithinAt (fun v => Shared.psi P X v) S v) :
    ContinuousWithinAt (fun v => RHSu P X u v k z) S v := by
  have hL : ∀ x, ContinuousWithinAt
      (fun v => ∫ y in (0:ℝ)..x, Real.exp (-(v * y)) * WW P X u y) S v :=
    fun x => (lap_analytic P X hu hmono x v).continuousAt.continuousWithinAt
  have hZ : ∀ x, ContinuousWithinAt (fun v => ZZ P X u v x) S v := by
    intro x
    unfold ZZ
    exact ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousWithinAt).mul
      (continuousWithinAt_const.add ((continuousWithinAt_const.sub hψ).mul (hL x)))
  unfold RHSu
  exact ((Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).continuousWithinAt).mul
    ((hZ _).sub ((continuousWithinAt_const.mul ((continuousWithinAt_id.mul (hZ k)).add
      ((continuousWithinAt_const.sub hψ).mul continuousWithinAt_const))).div_const _))

lemma psi_cwa (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hXm : Measurable (X 1)) {v : ℝ} (hv : v ∈ integrableExpSet (X 1) P)
    (hv1 : v + 1 ∈ integrableExpSet (X 1) P) :
    ContinuousWithinAt (fun w => Shared.psi P X w) (Ici v) v := by
  have hm : ContinuousWithinAt (fun w => mgf (X 1) P w) (Ici v) v := by
    refine continuousWithinAt_of_dominated
      (bound := fun ω => Real.exp (v * X 1 ω) + Real.exp ((v + 1) * X 1 ω)) ?_ ?_
      ((integrable_of_mem_integrableExpSet hv).add (integrable_of_mem_integrableExpSet hv1)) ?_
    · exact Eventually.of_forall fun w =>
        (Real.measurable_exp.comp (hXm.const_mul w)).aestronglyMeasurable
    · have : ∀ᶠ w in 𝓝[Ici v] v, w ∈ Icc v (v + 1) := Icc_mem_nhdsGE (by linarith)
      filter_upwards [this] with w hw
      refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rcases le_total 0 (X 1 ω) with h | h
      · have : Real.exp (w * X 1 ω) ≤ Real.exp ((v + 1) * X 1 ω) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw.2 h)
        linarith [Real.exp_pos (v * X 1 ω)]
      · have : Real.exp (w * X 1 ω) ≤ Real.exp (v * X 1 ω) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hw.1 h)
        linarith [Real.exp_pos ((v + 1) * X 1 ω)]
    · exact Eventually.of_forall fun ω =>
        (by fun_prop : Continuous fun w => Real.exp (w * X 1 ω)).continuousWithinAt
  exact hm.log (mgf_pos hv).ne'

end Analytic

lemma interior_upclosed {J : Set ℝ} (hJ : ∀ t ∈ J, ∀ w, t ≤ w → w ∈ J) :
    ∀ t ∈ interior J, ∀ w, t ≤ w → w ∈ interior J := by
  intro t ht w hw
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp ht)
  have : Ioi l ⊆ J := by
    intro y hy
    rcases lt_or_ge y t with h | h
    · exact hsub ⟨hy, h.trans hr⟩
    · exact hJ t (interior_subset ht) y h
  exact interior_maximal this isOpen_Ioi (hl.trans_le hw)

section PartC
variable {Ω : Type*}

noncomputable def Dref (s x : ℝ) (X : ℝ≥0 → Ω → ℝ) (k : ℝ) (ω : Ω) : ℝ :=
  match Exit.tau s x X k ω with
  | none => 0
  | some t => Exit.refl s x X t ω

noncomputable def Tre (s x : ℝ) (X : ℝ≥0 → Ω → ℝ) (k : ℝ) (ω : Ω) : ℝ :=
  match Exit.tau s x X k ω with
  | none => 0
  | some t => (t : ℝ)

lemma exitF_eq (s x : ℝ) (X : ℝ≥0 → Ω → ℝ) (k u w : ℝ) (ω : Ω) :
    Exit.exitFunctional s x X k u w ω =
      Exit.exitFunctional s x X k u 0 ω * Real.exp (-(w * Dref s x X k ω)) := by
  unfold Exit.exitFunctional Dref
  rcases Option.eq_none_or_eq_some (Exit.tau s x X k ω) with hτ | ⟨t, hτ⟩ <;> simp only [hτ]
  · simp
  · rw [← Real.exp_add]; congr 1; ring

lemma exitF_eq_u (s x : ℝ) (X : ℝ≥0 → Ω → ℝ) (k u w : ℝ) (ω : Ω) :
    Exit.exitFunctional s x X k u w ω =
      Exit.exitFunctional s x X k 0 w ω * Real.exp (-(u * Tre s x X k ω)) := by
  unfold Exit.exitFunctional Tre
  rcases Option.eq_none_or_eq_some (Exit.tau s x X k ω) with hτ | ⟨t, hτ⟩ <;> simp only [hτ]
  · simp
  · rw [← Real.exp_add]; congr 1; ring

lemma exitF_nonneg (s x : ℝ) (X : ℝ≥0 → Ω → ℝ) (k u w : ℝ) (ω : Ω) :
    0 ≤ Exit.exitFunctional s x X k u w ω := by
  unfold Exit.exitFunctional
  rcases Option.eq_none_or_eq_some (Exit.tau s x X k ω) with hτ | ⟨t, hτ⟩ <;> simp only [hτ]
  · exact le_rfl
  · exact (Real.exp_pos _).le

lemma Tre_nonneg (s x : ℝ) (X : ℝ≥0 → Ω → ℝ) (k : ℝ) (ω : Ω) : 0 ≤ Tre s x X k ω := by
  unfold Tre
  rcases Option.eq_none_or_eq_some (Exit.tau s x X k ω) with hτ | ⟨t, hτ⟩ <;> simp only [hτ]
  · exact le_rfl
  · exact t.2

lemma Dref_nonneg [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (s x k : ℝ) (ω : Ω) : 0 ≤ Dref s x X k ω := by
  unfold Dref
  rcases Option.eq_none_or_eq_some (Exit.tau s x X k ω) with hτ | ⟨t, hτ⟩ <;> simp only [hτ]
  · exact le_rfl
  · exact Avram2004.Canadized.AV2.refl_nonneg hX s x ω t

lemma Dref_eq (s x : ℝ) (X : ℝ≥0 → Ω → ℝ) (k u v1 : ℝ) (hv1 : v1 ≠ 0) (ω : Ω) :
    Dref s x X k ω = (Real.log (Exit.exitFunctional s x X k u 0 ω) -
      Real.log (Exit.exitFunctional s x X k u v1 ω)) / v1 := by
  unfold Exit.exitFunctional Dref
  rcases Option.eq_none_or_eq_some (Exit.tau s x X k ω) with hτ | ⟨t, hτ⟩ <;> simp only [hτ]
  · simp
  · rw [Real.log_exp, Real.log_exp]; field_simp; ring

end PartC

lemma mono_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Fn : ℕ → Ω → ℝ} {G : Ω → ℝ}
    {r : ℕ → ℝ} {r0 : ℝ} (hint : ∀ n, Integrable (Fn n) P) (hI : ∀ n, ∫ ω, Fn n ω ∂P = r n)
    (hnn : ∀ n ω, 0 ≤ Fn n ω) (hmono : ∀ ω, Monotone fun n => Fn n ω)
    (hlim : ∀ ω, Tendsto (fun n => Fn n ω) atTop (𝓝 (G ω))) (hGm : AEStronglyMeasurable G P)
    (hr : Tendsto r atTop (𝓝 r0)) :
    Integrable G P ∧ ∫ ω, G ω ∂P = r0 := by
  have hGnn : ∀ ω, 0 ≤ G ω := fun ω => ge_of_tendsto' (hlim ω) fun n => hnn n ω
  have hr0 : 0 ≤ r0 := ge_of_tendsto' hr fun n => by rw [← hI n]; exact integral_nonneg (hnn n)
  have h1 : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (Fn n ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (G ω) ∂P)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n => (hint n).aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun ω n m hnm => ENNReal.ofReal_le_ofReal (hmono ω hnm))
      (Eventually.of_forall fun ω => (ENNReal.continuous_ofReal.tendsto _).comp (hlim ω))
  have h2 : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (Fn n ω) ∂P) atTop (𝓝 (ENNReal.ofReal r0)) := by
    have : (fun n => ∫⁻ ω, ENNReal.ofReal (Fn n ω) ∂P) = fun n => ENNReal.ofReal (r n) := by
      funext n
      rw [← hI n, ofReal_integral_eq_lintegral_ofReal (hint n) (Eventually.of_forall (hnn n))]
    rw [this]; exact (ENNReal.continuous_ofReal.tendsto _).comp hr
  have heq := tendsto_nhds_unique h1 h2
  have hGi : Integrable G P :=
    (lintegral_ofReal_ne_top_iff_integrable hGm (Eventually.of_forall hGnn)).mp
      (by rw [heq]; exact ENNReal.ofReal_ne_top)
  refine ⟨hGi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hGnn) hGm, heq,
    ENNReal.toReal_ofReal hr0]

lemma tendsto_wn (v : ℝ) :
    Tendsto (fun n : ℕ => v + 1 / ((n : ℝ) + 1)) atTop (𝓝[>] v) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
  · simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · show v < v + 1 / ((n : ℝ) + 1)
    have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

lemma wn_anti (v : ℝ) : Antitone (fun n : ℕ => v + 1 / ((n : ℝ) + 1)) := by
  intro n m hnm
  dsimp only
  have : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  linarith

theorem S_C_upos_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (hS : Shared.Standing P X) {s x k u v : ℝ} (hxs : x ≤ s) (hk : 0 < k) (hu : 0 < u)
    (hv : Integrable (fun ω => Real.exp (v * X 1 ω)) P) :
    Integrable (Exit.exitFunctional s x X k u v) P ∧
    ∫ ω, Exit.exitFunctional s x X k u v ω ∂P = RHSu P X u v k (s - x) := by
  set F : ℝ → Ω → ℝ := fun w => Exit.exitFunctional s x X k u w with hFdef
  set R : ℝ → ℝ := fun w => RHSu P X u w k (s - x) with hRdef
  set I := integrableExpSet (X 1) P with hIdef
  have hI0 : ∀ t, 0 ≤ t → t ∈ I := fun t ht => integrable_exp_X1 𝓕 P X hX ht
  have hIup : ∀ t ∈ I, ∀ w, t ≤ w → w ∈ I := by
    intro t ht w hw
    rcases le_total 0 w with h | h
    · exact hI0 w h
    · exact (convex_iff_ordConnected.mp convex_integrableExpSet).out ht (hI0 0 le_rfl) ⟨hw, h⟩
  have hmono := S_W_mono 𝓕 P X hX hu
  have hκ := kap_pos 𝓕 P X hX hu
  have hreg : ∀ w, 0 ≤ w → w < kap P X u → Integrable (F w) P ∧ ∫ ω, F w ω ∂P = R w :=
    fun w h0 h1 => S_C_region 𝓕 P X hX hS hxs hk hu h0 h1
  set v1 := kap P X u / 2 with hv1def
  have hv1 : 0 < v1 := by positivity
  set D := Dref s x X k with hDdef
  have hD0 : ∀ ω, 0 ≤ D ω := Dref_nonneg hX.isSNLevy s x k
  have hF0int := (hreg 0 le_rfl hκ).1
  have hF1int := (hreg v1 hv1.le (by linarith)).1
  have hDm : AEMeasurable D P := by
    have : D = fun ω => (Real.log (F 0 ω) - Real.log (F v1 ω)) / v1 :=
      funext fun ω => Dref_eq s x X k u v1 hv1.ne' ω
    rw [this]
    exact ((Real.measurable_log.comp_aemeasurable hF0int.aemeasurable).sub
      (Real.measurable_log.comp_aemeasurable hF1int.aemeasurable)).div_const _
  have hF0nn : ∀ ω, 0 ≤ F 0 ω := fun ω => exitF_nonneg s x X k u 0 ω
  have hFD : ∀ w ω, F w ω = F 0 ω * Real.exp (-(w * D ω)) := fun w ω => exitF_eq s x X k u w ω
  set μ := P.withDensity (fun ω => ((F 0 ω).toNNReal : ℝ≥0∞)) with hμdef
  have hdm : AEMeasurable (fun ω => (F 0 ω).toNNReal) P := hF0int.aemeasurable.real_toNNReal
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hF0int.2
  have hpt : ∀ t ω, (F 0 ω).toNNReal • Real.exp (t * -D ω) = F t ω := by
    intro t ω
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hF0nn ω), hFD t ω,
      show t * -D ω = -(t * D ω) by ring]
  have hmgf : ∀ t, mgf (fun ω => -D ω) μ t = ∫ ω, F t ω ∂P := by
    intro t
    simp only [mgf]
    rw [hμdef, integral_withDensity_eq_integral_smul₀ hdm]
    exact integral_congr_ae (Eventually.of_forall fun ω => hpt t ω)
  have hintF : ∀ t, Integrable (fun ω => Real.exp (t * -D ω)) μ ↔ Integrable (F t) P := by
    intro t
    rw [hμdef, integrable_withDensity_iff_integrable_smul₀ hdm]
    exact integrable_congr (Eventually.of_forall fun ω => hpt t ω)
  have hU : ∀ t ∈ interior I, Integrable (F t) P ∧ ∫ ω, F t ω ∂P = R t := by
    have hIoi : Ioi 0 ⊆ interior I :=
      interior_maximal (fun t ht => hI0 t (le_of_lt ht)) isOpen_Ioi
    have := landau (μ := μ) (Y := fun ω => -D ω)
      (hDm.neg.mono_ac (withDensity_absolutelyContinuous _ _))
      (Eventually.of_forall fun ω => neg_nonpos.mpr (hD0 ω)) isOpen_interior
      (interior_upclosed hIup) (fun t ht => RHSu_analyticAt P X hu.le hmono k (s - x) ht)
      le_rfl hκ (fun t ht => hIoi ht.1)
      (fun t ht => by rw [hmgf]; exact (hreg t ht.1.le ht.2).2)
    intro t ht
    obtain ⟨h1, h2⟩ := this t ht
    exact ⟨(hintF t).mp h1, (hmgf t).symm.trans h2⟩
  have hgt : ∀ w, v < w → Integrable (F w) P ∧ ∫ ω, F w ω ∂P = R w := fun w hw =>
    hU w (interior_maximal (fun y hy => hIup v hv y (le_of_lt hy)) isOpen_Ioi hw)
  have hRc : ContinuousWithinAt R (Ioi v) v :=
    (RHSu_cwa P X hu.le hmono k (s - x)
      (psi_cwa P X (hX.isSNLevy.measurable 1) hv (hIup v hv _ (by linarith)))).mono Ioi_subset_Ici_self
  set wn : ℕ → ℝ := fun n => v + 1 / ((n : ℝ) + 1) with hwndef
  have hwn := tendsto_wn v
  have hwgt : ∀ n, v < wn n := fun n => by
      show v < v + 1 / ((n : ℝ) + 1)
      have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  refine mono_limit (Fn := fun n => F (wn n)) (r := fun n => R (wn n))
    (fun n => (hgt _ (hwgt n)).1) (fun n => (hgt _ (hwgt n)).2)
    (fun n ω => exitF_nonneg s x X k u _ ω) ?_ ?_ ?_ (hRc.tendsto.comp hwn)
  · intro ω n m' hnm
    show F (wn n) ω ≤ F (wn m') ω
    rw [hFD (wn n), hFD (wn m')]
    apply mul_le_mul_of_nonneg_left _ (hF0nn ω)
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right (wn_anti v hnm) (hD0 ω))
  · intro ω
    have hc : Continuous (fun w => F 0 ω * Real.exp (-(w * D ω))) := by fun_prop
    have := (hc.tendsto v).comp (hwn.mono_right nhdsWithin_le_nhds)
    simp only [Function.comp_def] at this
    convert this using 1
    · funext n; exact hFD _ ω
    · exact congrArg _ (hFD v ω)
  · have : F v = fun ω => F 0 ω * Real.exp (-(v * D ω)) := funext fun ω => hFD v ω
    show AEStronglyMeasurable (F v) P
    rw [this]
    exact hF0int.aestronglyMeasurable.mul
      ((by fun_prop : Continuous fun d : ℝ => Real.exp (-(v * d))).measurable.comp_aemeasurable hDm).aestronglyMeasurable


end Avram2004.EX.EXTEND

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004 Avram2004.EX Avram2004.Markov92562e40

theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (hS : Shared.Standing P X) {s x k u v : ℝ} (hxs : x ≤ s) (hk : 0 < k) (hu : 0 < u)
    (hv : Integrable (fun ω => Real.exp (v * X 1 ω)) P) :
    Integrable (Exit.exitFunctional s x X k u v) P ∧
    ∫ ω, Exit.exitFunctional s x X k u v ω ∂P = RHSu P X u v k (s - x) :=
  @Avram2004.EX.EXTEND.S_C_upos_pf Ω m 𝓕 P _ X hX hS s x k u v hxs hk hu hv
