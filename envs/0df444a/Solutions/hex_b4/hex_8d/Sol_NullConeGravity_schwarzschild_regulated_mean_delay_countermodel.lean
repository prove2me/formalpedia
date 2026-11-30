-- Prove2me | solution 1 for NullConeGravity.schwarzschild_regulated_mean_delay_countermodel
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T07:52:20.854758+00:00
-- url     : https://prove2.me/submissions/b8b4c1cd-7446-407d-8659-5ead216f1efa

import Definitions.hex_fd.hex_82.Def_NullConeGravity_cutoffClockForm
import Theorems.hex_51.hex_91.Thm_NullConeGravity_cutoff_clock_form_bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter NullConeGravity
open scoped BigOperators Interval InnerProductSpace Topology

noncomputable section

private abbrev ScalarOp := ℂ →L[ℂ] ℂ
private abbrev scalarOp (a : ℝ) : ScalarOp := algebraMap ℝ ScalarOp a

private theorem scalar_apply (a : ℝ) (z : ℂ) : scalarOp a z = (a : ℂ) * z := by
  change (algebraMap ℝ ScalarOp a) z = _
  rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℂ a (1 : ScalarOp), smul_apply]
  rfl

private theorem scalar_norm (a : ℝ) (z : ℂ) : ‖scalarOp a z‖^2 = a^2 * ‖z‖^2 := by
  rw [scalar_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem sqrt_norm_eq_inner (W : ScalarOp) (hW : 0 ≤ W) (z : ℂ) :
    ‖(CFC.sqrt W) z‖^2 = (inner ℂ z (W z)).re := by
  have hS : (CFC.sqrt W).adjoint = CFC.sqrt W :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg W))
  calc
    _ = (inner ℂ (CFC.sqrt W z) (CFC.sqrt W z)).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    _ = (inner ℂ z (((CFC.sqrt W).adjoint * CFC.sqrt W) z)).re := by
      rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
    _ = (inner ℂ z (W z)).re := by rw [hS, CFC.sqrt_mul_sqrt_self W hW]

private theorem scalar_inner (a : ℝ) (z : ℂ) :
    (inner ℂ z (scalarOp a z)).re = a * ‖z‖^2 := by
  rw [scalar_apply]
  change RCLike.re (inner ℂ z ((a : ℂ) • z)) = _
  rw [inner_smul_right]
  change ((a : ℂ) * inner ℂ z z).re = _
  have hz : (inner ℂ z z).re = ‖z‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hz]

private theorem scalar_sqrt_norm (a : ℝ) (ha : 0 ≤ a) (z : ℂ) :
    ‖(CFC.sqrt (scalarOp a)) z‖^2 = a * ‖z‖^2 := by
  rw [sqrt_norm_eq_inner _ (algebraMap_nonneg _ ha), scalar_inner]

private theorem scalar_energy (c t : ℝ) (z : ℂ) :
    cutoffFocusingEnergy c (scalarOp t) z = cutoffClockSymbol c t * ‖z‖^2 := by
  have hpos : 0 ≤ cutoffClockSymbol c t :=
    inv_nonneg.mpr ((Real.exp_pos _).le.trans (le_max_right _ _))
  unfold cutoffFocusingEnergy
  rw [cfc_algebraMap]
  exact scalar_sqrt_norm _ hpos z

private abbrev roundRoot (r : ℝ) := (scalarOp (Real.sqrt r)).toPMap ⊤

private theorem root_action (r : ℝ) (z : ℂ) :
    angularRootAction (roundRoot r) z = scalarOp (Real.sqrt r) z := by
  classical
  have hz : z ∈ (roundRoot r).domain := Submodule.mem_top
  rw [angularRootAction, dif_pos hz]
  rfl

private theorem round_density (r : ℝ) (hr : 0 ≤ r) (z : ℂ) :
    angularDensityAction (roundRoot r) z = scalarOp r z := by
  rw [angularDensityAction, root_action, root_action, ← mul_apply_eq_comp,
    ← map_mul, Real.mul_self_sqrt hr]

private def affineWeight (ε slope v : ℝ) := 1 + slope * (v - ε)

private theorem affineWeight_ge_one {ε slope v : ℝ} (ha : 0 ≤ slope) (hv : ε ≤ v) :
    1 ≤ affineWeight ε slope v := by
  unfold affineWeight
  linarith [mul_nonneg ha (sub_nonneg.mpr hv)]

private theorem affineWeight_mono {ε slope : ℝ} (ha : 0 ≤ slope) :
    Monotone (affineWeight ε slope) := by
  intro v w hvw
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hvw ε) ha)

private def heatScalar (ε slope v : ℝ) := (max 1 (affineWeight ε slope v))⁻¹

private theorem heat_bounds (ε slope v : ℝ) : 0 < heatScalar ε slope v ∧ heatScalar ε slope v ≤ 1 := by
  have h : 1 ≤ max 1 (affineWeight ε slope v) := le_max_left _ _
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le h), inv_le_one_of_one_le₀ h⟩

private theorem affineWeight_continuous (ε a : ℝ) : Continuous (affineWeight ε a) :=
  continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))

private theorem heat_measurable (ε a : ℝ) : Measurable (heatScalar ε a) :=
  ((continuous_const.max (affineWeight_continuous ε a)).inv₀
    (fun v => (zero_lt_one.trans_le (le_max_left 1 (affineWeight ε a v))).ne')).measurable

private theorem heat_eq (ε a v : ℝ) (ha : 0 ≤ a) (hεv : ε ≤ v) :
    heatScalar ε a v = Real.exp (-(Real.log (affineWeight ε a v))) := by
  have h := affineWeight_ge_one ha hεv
  rw [heatScalar, max_eq_right h, Real.exp_neg, Real.exp_log (zero_lt_one.trans_le h)]

private def roundSector {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (hμ : μ.real univ = 4 * Real.pi)
    (ε r a : ℝ) (hr : 0 < r) : FixedAreaClockSector μ ε ℂ where
  area := (4 * Real.pi) * r^2
  area_pos := by positivity
  angularRoot := fun _ => roundRoot r
  root_selfAdjoint := by
    intro y
    change (roundRoot r).adjoint = roundRoot r
    rw [ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense
      (scalarOp (Real.sqrt r)) (by simp : Dense ((⊤ : Submodule ℂ ℂ) : Set ℂ))]
    exact congrArg (fun T : ScalarOp => T.toPMap (⊤ : Submodule ℂ ℂ))
      (ContinuousLinearMap.isSelfAdjoint_iff'.mp
        (IsSelfAdjoint.of_nonneg (algebraMap_nonneg _ (Real.sqrt_nonneg r))))
  root_nonneg := by
    intro y z
    change 0 ≤ (inner ℂ (z : ℂ) (scalarOp (Real.sqrt r) (z : ℂ))).re
    rw [scalar_inner]
    positivity
  squareDomain := fun z => Eventually.of_forall fun _ => ⟨Submodule.mem_top, Submodule.mem_top⟩
  totalDensity := scalarOp ((4 * Real.pi) * r)
  totalDensity_nonneg := algebraMap_nonneg _ (by positivity)
  firstMoment := by
    intro z
    simp only [root_action, scalar_norm, Real.sq_sqrt hr.le]
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const, scalar_sqrt_norm _ (by positivity), hμ, smul_eq_mul]
    ring
  fixedArea := by
    intro z
    simp only [round_density r hr.le, scalar_norm]
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const, hμ, smul_eq_mul]
    ring
  heat := fun _ v => scalarOp (heatScalar ε a v)
  heat_bounds := by
    intro y v _
    exact ⟨algebraMap_nonneg _ (heat_bounds ε a v).1.le, by
      simpa only [map_one] using algebraMap_mono ScalarOp (heat_bounds ε a v).2⟩
  measurable_energy := by
    intro c _ z
    simp only [round_density r hr.le, scalar_energy, scalar_norm]
    have hm : Measurable (fun p : Y × ℝ => cutoffClockSymbol c (heatScalar ε a p.2)) :=
      (((heat_measurable ε a).comp measurable_snd).max measurable_const).inv
    exact (hm.mul measurable_const).aestronglyMeasurable


private theorem affineWeight_deriv (ε a v : ℝ) : HasDerivAt (affineWeight ε a) a v := by
  have hd := (((hasDerivAt_id v).sub_const ε).const_mul a).const_add 1
  rw [mul_one] at hd
  exact hd

private theorem affineWeight_integral (ε a : ℝ) :
    (∫ v in ε..1, affineWeight ε a v) = (1 - ε) + a * (1 - ε)^2 / 2 := by
  let primitive := fun v => (v - ε) + (a / 2) * (v - ε)^2
  have hderiv (v : ℝ) : HasDerivAt primitive (affineWeight ε a v) v := by
    have h := (hasDerivAt_id v).sub_const ε
    have hd := h.add ((h.pow 2).const_mul (a / 2))
    have he : (1 : ℝ) + a / 2 * ((2 : ℝ) * (v - ε) ^ (2 - 1 : ℕ) * 1) =
        affineWeight ε a v := by simp [affineWeight]; ring
    change HasDerivAt primitive
      ((1 : ℝ) + a / 2 * ((2 : ℝ) * (v - ε) ^ (2 - 1 : ℕ) * 1)) v at hd
    rwa [he] at hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hderiv v)
    ((affineWeight_continuous ε a).intervalIntegrable ε 1)]
  dsimp [primitive]
  ring

private theorem cutoff_weight_eq (ε a c v : ℝ) (ha : 0 ≤ a) (hv : v ∈ Icc ε 1)
    (cBound : Real.log (affineWeight ε a 1) ≤ c)
    (hsym : ∀ ξ : ℝ, cutoffClockSymbol c (Real.exp (-ξ)) = Real.exp (min ξ c)) :
    cutoffClockSymbol c (heatScalar ε a v) = affineWeight ε a v := by
  have hp := zero_lt_one.trans_le (affineWeight_ge_one ha hv.1)
  have hlog := Real.log_le_log hp (affineWeight_mono ha hv.2)
  rw [heat_eq ε a v ha hv.1, hsym, min_eq_left (hlog.trans cBound), Real.exp_log hp]

private def normalizedProbe {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (hμ : μ.real univ = 4 * Real.pi)
    (ε r a : ℝ) (hr : 0 < r) :
    (roundSector μ hμ ε r a hr).formDomain :=
  (CFC.sqrt (roundSector μ hμ ε r a hr).totalDensity).toLinearMap.rangeRestrict
    (↑(Real.sqrt (((4 * Real.pi) * r)⁻¹)) : ℂ)

private theorem probe_norm {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (hμ : μ.real univ = 4 * Real.pi)
    (ε r a : ℝ) (hr : 0 < r) :
    ‖(normalizedProbe μ hμ ε r a hr : ℂ)‖ = 1 := by
  let z : ℂ := ↑(Real.sqrt (((4 * Real.pi) * r)⁻¹))
  have hb : 0 < (4 * Real.pi) * r := by positivity
  have hz : ‖z‖^2 = ((4 * Real.pi) * r)⁻¹ := by
    dsimp [z]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (inv_nonneg.mpr hb.le)]
  have hsq : ‖(normalizedProbe μ hμ ε r a hr : ℂ)‖^2 = 1 := by
    change ‖(CFC.sqrt (scalarOp ((4 * Real.pi) * r))) z‖^2 = 1
    rw [scalar_sqrt_norm _ hb.le, hz, mul_inv_cancel₀ hb.ne']
  rw [← Real.sqrt_sq (norm_nonneg (normalizedProbe μ hμ ε r a hr : ℂ)), hsq, Real.sqrt_one]

private theorem round_reading {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (hμ : μ.real univ = 4 * Real.pi)
    (ε r a c : ℝ) (hr : 0 < r) (hε : ε ∈ Icc 0 1) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (cBound : Real.log (affineWeight ε a 1) ≤ c)
    (x : (roundSector μ hμ ε r a hr).formDomain) (hx : ‖(x : ℂ)‖ = 1) :
    cutoffClockForm (roundSector μ hμ ε r a hr) c x =
      r * ((1 - ε) + a * (1 - ε)^2 / 2) := by
  let D := roundSector μ hμ ε r a hr
  let ν := volume.restrict (Ioc ε 1)
  let z := D.inverseDensityRoot x
  let g := fun v => cutoffClockSymbol c (heatScalar ε a v)
  have hform := cutoff_clock_form_bounds D hε c hc
  have hz := (hform.2.2.2.2 x).1
  change (CFC.sqrt (scalarOp ((4 * Real.pi) * r))) z = (x : ℂ) at hz
  have hb : 0 < (4 * Real.pi) * r := by positivity
  have hnorm : ((4 * Real.pi) * r) * ‖z‖^2 = 1 := by
    rw [← scalar_sqrt_norm _ hb.le, hz, hx, one_pow]
  have henergy :
      (fun p : Y × ℝ => cutoffFocusingEnergy c (D.heat p.1 p.2) (D.density p.1 z)) =
        (fun p : Y × ℝ => g p.2 * (r^2 * ‖z‖^2)) := by
    funext p
    change cutoffFocusingEnergy c (scalarOp (heatScalar ε a p.2))
      (angularDensityAction (roundRoot r) z) = _
    rw [round_density r hr.le, scalar_energy, scalar_norm]
  have hi := (hform.2.2.2.2 x).2.1
  change Integrable (fun p : Y × ℝ => cutoffFocusingEnergy c (D.heat p.1 p.2)
    (D.density p.1 z)) (μ.prod ν) at hi
  rw [henergy] at hi
  have hg : (∫ v, g v ∂ν) = (1 - ε) + a * (1 - ε)^2 / 2 := by
    rw [← affineWeight_integral ε a, intervalIntegral.integral_of_le hε.2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc ε 1) measurableSet_Ioc] with v hv
    exact cutoff_weight_eq ε a c v ha ⟨hv.1.le, hv.2⟩ cBound hform.1
  change (∫ p : Y × ℝ, cutoffFocusingEnergy c (D.heat p.1 p.2) (D.density p.1 z)
    ∂μ.prod ν) = _
  rw [henergy, integral_prod _ hi]
  simp_rw [integral_mul_const]
  rw [integral_const, hμ, smul_eq_mul, hg]
  calc
    (4 * Real.pi) * ((1 - ε) + a * (1 - ε)^2 / 2) * (r^2 * ‖z‖^2) =
        (r * ((1 - ε) + a * (1 - ε)^2 / 2)) * (((4 * Real.pi) * r) * ‖z‖^2) := by ring
    _ = _ := by rw [hnorm, mul_one]


/-- A finite area-clock model for the ordered form in Eq. (4.27).
The cap admits a shear-free state and a focused state at the same area. The
normalized Eq. (5.39a) weights leave a positive relative clock excess. -/
theorem solution {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (hμ : μ.real univ = 4 * Real.pi)
    (ε ratio gamma : ℝ) (hε : ε ∈ Ioo 0 1) (hratio : 1 - ε < ratio) :
    ∃ delay > 0, delay = (ratio - (1 - ε)) / 4 ∧ ∃ K ≥ 0, ∀ R > 0,
      ∃ (D : Fin 2 → FixedAreaClockSector μ ε ℂ)
        (ψ : (i : Fin 2) → (D i).formDomain)
        (Xi Q : Fin 2 → ℝ → ℝ),
        (∀ i, (D i).area = (4 * Real.pi) * R^2 ∧
          (D i).totalDensity = algebraMap ℝ (ℂ →L[ℂ] ℂ) ((4 * Real.pi) * R) ∧
          (∀ y z, (D i).density y z = (algebraMap ℝ (ℂ →L[ℂ] ℂ) R) z) ∧
          ‖(ψ i : ℂ)‖ = 1 ∧ Xi i ε = 0) ∧
        (∀ i y v, v ∈ Icc ε 1 →
          Xi i v ∈ Icc 0 K ∧
          0 ≤ Q i v ∧ HasDerivAt (Xi i) (Q i v) v ∧
          Xi i v = (∫ w in ε..v, Q i w) ∧
          (D i).heat y v = algebraMap ℝ (ℂ →L[ℂ] ℂ) (Real.exp (-Xi i v))) ∧
        (∀ v, Xi 0 v = 0) ∧
        ∀ c ≥ K,
          let reading := fun i => cutoffClockForm (D i) c (ψ i)
          let baseline := fun i => (1 - ε) * Real.sqrt ((D i).area / (4 * Real.pi))
          let weight := fun i => Real.exp (-(D i).area / (4 * gamma))
          let Z := ∑ i, weight i
          (∀ i, baseline i ≤ reading i ∧ reading i ∈ Icc 0 (ratio * R)) ∧
          reading 0 = baseline 0 ∧
          reading 1 = baseline 1 + 2 * delay * R ∧ 0 < Z ∧
          (∑ i, weight i * (D i).area) / Z = (4 * Real.pi) * R^2 ∧
          (∑ i, weight i * (reading i - baseline i)) / Z = delay * R := by
  let gap := 1 - ε
  let delay := (ratio - gap) / 4
  let a := 4 * delay / gap^2
  let K := Real.log (affineWeight ε a 1)
  have hgap : 0 < gap := sub_pos.mpr hε.2
  have hdelay : 0 < delay := div_pos (sub_pos.mpr hratio) (by norm_num)
  have ha : 0 ≤ a := by positivity
  have hK : 0 ≤ K := Real.log_nonneg (affineWeight_ge_one ha hε.2.le)
  have hShift : a * (1 - ε)^2 / 2 = 2 * delay := by
    change (4 * delay / gap^2) * gap^2 / 2 = 2 * delay
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hgap.ne')]
    ring
  have hAdmitted : gap + 2 * delay ≤ ratio := by dsimp [delay, gap] at *; linarith
  let slope := fun i : Fin 2 => if i = 0 then 0 else a
  have hslope (i : Fin 2) : 0 ≤ slope i ∧ slope i ≤ a := by
    fin_cases i <;> simp [slope, ha]
  have hlogUpper (i : Fin 2) (v : ℝ) (hv : v ∈ Icc ε 1) :
      Real.log (affineWeight ε (slope i) v) ≤ K := by
    apply Real.log_le_log (zero_lt_one.trans_le (affineWeight_ge_one (hslope i).1 hv.1))
    apply (affineWeight_mono (hslope i).1 hv.2).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hslope i).2 hgap.le)
  refine ⟨delay, hdelay, rfl, K, hK, ?_⟩
  intro R hR
  let D := fun i => roundSector μ hμ ε R (slope i) hR
  let ψ := fun i => normalizedProbe μ hμ ε R (slope i) hR
  let Xi := fun i v => Real.log (affineWeight ε (slope i) v)
  let Q := fun i v => slope i / affineWeight ε (slope i) v
  have hCap (i : Fin 2) : Xi i ε = 0 := by simp [Xi, affineWeight]
  have hdf (i : Fin 2) (v : ℝ) (hv : ε ≤ v) : HasDerivAt (Xi i) (Q i v) v := by
    have hp := zero_lt_one.trans_le (affineWeight_ge_one (hslope i).1 hv)
    have h := (Real.hasDerivAt_log hp.ne').comp v (affineWeight_deriv ε (slope i) v)
    rw [mul_comm, ← div_eq_mul_inv] at h
    exact h
  refine ⟨D, ψ, Xi, Q, ?_, ?_, by intro v; simp [Xi, slope, affineWeight], ?_⟩
  · intro i
    exact ⟨rfl, rfl, fun _ z => round_density R hR.le z, probe_norm μ hμ ε R (slope i) hR, hCap i⟩
  · intro i y v hv
    have hbase := affineWeight_ge_one (hslope i).1 hv.1
    refine ⟨⟨Real.log_nonneg hbase, hlogUpper i v hv⟩,
      div_nonneg (hslope i).1 (zero_le_one.trans hbase), hdf i v hv.1, ?_, ?_⟩
    · have hcontinuous : ContinuousOn (Q i) (Icc ε v) :=
        continuousOn_const.div (affineWeight_continuous ε (slope i)).continuousOn
          (fun w hw => (zero_lt_one.trans_le (affineWeight_ge_one (hslope i).1 hw.1)).ne')
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := Xi i) (f' := Q i) (by
          rw [uIcc_of_le hv.1]
          intro w hw
          exact hdf i w hw.1)
        ((by rw [uIcc_of_le hv.1]; exact hcontinuous : ContinuousOn (Q i) [[ε, v]]).intervalIntegrable)
      rw [hCap, sub_zero] at h
      exact h.symm
    · change scalarOp (heatScalar ε (slope i) v) = scalarOp (Real.exp (-Xi i v))
      rw [heat_eq ε (slope i) v (hslope i).1 hv.1]
  · intro c hc reading baseline weight Z
    let A := (4 * Real.pi) * R^2
    let w := Real.exp (-A / (4 * gamma))
    have posAngular : 0 < 4 * Real.pi := by positivity
    have hArea (i : Fin 2) : (D i).area = A := rfl
    have hBase (i : Fin 2) : baseline i = gap * R := by
      change (1 - ε) * Real.sqrt ((D i).area / (4 * Real.pi)) = _
      rw [hArea, show A / (4 * Real.pi) = R^2 by
        dsimp [A]; field_simp [posAngular.ne'], Real.sqrt_sq hR.le]
    have hread (i : Fin 2) :
        reading i = R * ((1 - ε) + slope i * (1 - ε)^2 / 2) :=
      round_reading μ hμ ε R (slope i) c hR ⟨hε.1.le, hε.2.le⟩
        (hslope i).1 (hK.trans hc)
        ((hlogUpper i 1 ⟨hε.2.le, le_rfl⟩).trans hc) (ψ i)
        (probe_norm μ hμ ε R (slope i) hR)
    have hread0 : reading 0 = gap * R := by
      rw [hread 0]
      simp [slope, gap, mul_comm]
    have hread1 : reading 1 = gap * R + 2 * delay * R := by
      rw [hread 1]
      have hs : slope 1 = a := by simp [slope]
      rw [hs, hShift]
      dsimp [gap]
      ring
    have hWeight (i : Fin 2) : weight i = w := rfl
    have hZ : Z = w + w := by simp only [Z, Fin.sum_univ_two, hWeight]
    have hZpos : 0 < Z := by rw [hZ]; exact add_pos (Real.exp_pos _) (Real.exp_pos _)
    refine ⟨?_, hread0.trans (hBase 0).symm, by rw [hread1, hBase], hZpos, ?_, ?_⟩
    · intro i
      have hUpper := mul_le_mul_of_nonneg_right hAdmitted hR.le
      rw [add_mul] at hUpper
      fin_cases i
      · change baseline 0 ≤ reading 0 ∧ reading 0 ∈ Icc 0 (ratio * R)
        rw [hBase, hread0]
        refine ⟨le_rfl, mul_nonneg hgap.le hR.le, ?_⟩
        exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * delay * R)).trans hUpper
      · change baseline 1 ≤ reading 1 ∧ reading 1 ∈ Icc 0 (ratio * R)
        rw [hBase, hread1]
        exact ⟨le_add_of_nonneg_right (by positivity), by positivity, hUpper⟩
    · change (∑ i, weight i * (D i).area) / Z = A
      apply (div_eq_iff hZpos.ne').mpr
      simp only [Fin.sum_univ_two, hWeight, hArea, hZ]
      ring
    · apply (div_eq_iff hZpos.ne').mpr
      simp only [Fin.sum_univ_two, hWeight, hBase, hread0, hread1, hZ]
      ring

#print axioms solution

