-- Prove2me | solution 1 for RiskBasedADL.gbm_account_cvar
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:34:19.731808+00:00
-- url     : https://prove2.me/submissions/f8c17838-136c-47a2-8763-3d7fbad36381

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_f7.hex_56.Def_RiskBasedADL_PriceModel
import Definitions.hex_16.hex_40.Def_RiskBasedADL_CVaR
import Definitions.hex_48.hex_26.Def_RiskBasedADL_TailFunctions
import Definitions.hex_52.hex_e0.Def_RiskBasedADL_GBM

open MeasureTheory ProbabilityTheory Set Real

namespace RBADL_CVAR

/-- left quantile of a measure on ℝ -/
noncomputable def qf (μ : Measure ℝ) (u : ℝ) : ℝ := sInf {z : ℝ | u ≤ cdf μ z}

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem qf_nonempty {u : ℝ} (hu : u < 1) : {z : ℝ | u ≤ cdf μ z}.Nonempty := by
  obtain ⟨z, hz⟩ := ((tendsto_order.1 (tendsto_cdf_atTop μ)).1 u hu).exists
  exact ⟨z, hz.le⟩

theorem qf_bdd {u : ℝ} (hu : 0 < u) : BddBelow {z : ℝ | u ≤ cdf μ z} := by
  obtain ⟨z0, hz0⟩ := Filter.eventually_atBot.1 ((tendsto_order.1 (tendsto_cdf_atBot μ)).2 u hu)
  refine ⟨z0, fun z hz => ?_⟩
  by_contra h
  push Not at h
  have := hz0 z h.le
  simp only [mem_ofPred_eq] at hz
  linarith

theorem qf_mem {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : u ≤ cdf μ (qf μ u) := by
  by_contra h
  push Not at h
  set a := qf μ u
  have hrc := (cdf μ).right_continuous a
  have hev : ∀ᶠ z in nhdsWithin a (Ici a), cdf μ z < u :=
    (tendsto_order.1 hrc).2 u h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have : a < a + ε := by linarith
  obtain ⟨z, hz, hzlt⟩ := exists_lt_of_csInf_lt (qf_nonempty μ hu1) this
  have hza : a ≤ z := csInf_le (qf_bdd μ hu0) hz
  have h1 : cdf μ (a + ε / 2) < u := by
    apply hball
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    · show a ≤ a + ε / 2; linarith
  by_cases hz2 : z ≤ a + ε / 2
  · have := monotone_cdf μ hz2
    simp only [mem_ofPred_eq] at hz
    linarith
  · push Not at hz2
    have h2 : cdf μ z < u := by
      apply hball
      refine ⟨?_, hza⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    simp only [mem_ofPred_eq] at hz
    linarith

theorem qf_le_iff {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (z : ℝ) : qf μ u ≤ z ↔ u ≤ cdf μ z := by
  constructor
  · intro h; exact (qf_mem μ hu0 hu1).trans (monotone_cdf μ h)
  · intro h; exact csInf_le (qf_bdd μ hu0) h

theorem qf_monotoneOn : MonotoneOn (qf μ) (Ioo 0 1) := by
  intro u hu u' hu' huu'
  apply csInf_le_csInf (qf_bdd μ hu.1) (qf_nonempty μ hu'.2)
  intro z hz
  simp only [mem_ofPred_eq] at hz ⊢
  linarith

theorem qf_map : (volume.restrict (Ioo (0:ℝ) 1)).map (qf μ) = μ := by
  have hae : AEMeasurable (qf μ) (volume.restrict (Ioo (0:ℝ) 1)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (qf_monotoneOn μ)
  refine Measure.ext_of_Iic _ _ (fun a => ?_)
  rw [Measure.map_apply_of_aemeasurable hae measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Ioo, ← ofReal_cdf]
  set c := cdf μ a
  have hc0 : 0 ≤ c := cdf_nonneg μ a
  have hc1 : c ≤ 1 := cdf_le_one μ a
  have hset : qf μ ⁻¹' Iic a ∩ Ioo 0 1 = Ioo 0 1 ∩ Iic c := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo]
    constructor
    · rintro ⟨h, h0, h1⟩; exact ⟨⟨h0, h1⟩, (qf_le_iff μ h0 h1 a).1 h⟩
    · rintro ⟨⟨h0, h1⟩, h⟩; exact ⟨(qf_le_iff μ h0 h1 a).2 h, h0, h1⟩
  rw [hset]
  rcases lt_or_eq_of_le hc1 with h | h
  · have : Ioo (0:ℝ) 1 ∩ Iic c = Ioc 0 c := by
      ext u; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨⟨h0, _⟩, h2⟩; exact ⟨h0, h2⟩
      · rintro ⟨h0, h2⟩; exact ⟨⟨h0, by linarith⟩, h2⟩
    rw [this, Real.volume_Ioc, sub_zero]
  · have : Ioo (0:ℝ) 1 ∩ Iic c = Ioo 0 1 := by
      ext u; simp only [mem_inter_iff, mem_Ioo, mem_Iic]
      constructor
      · rintro ⟨h0, _⟩; exact h0
      · rintro ⟨h0, h1⟩; exact ⟨⟨h0, h1⟩, by linarith⟩
    rw [this, Real.volume_Ioo, h, sub_zero]

theorem qf_integrableOn (hμ : Integrable id μ) : IntegrableOn (qf μ) (Ioo 0 1) := by
  have hae : AEMeasurable (qf μ) (volume.restrict (Ioo (0:ℝ) 1)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (qf_monotoneOn μ)
  have h := hμ
  rw [← qf_map μ] at h
  exact (integrable_map_measure measurable_id.aestronglyMeasurable hae).1 h

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem prob_eq_cdf {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (z : ℝ) :
    P.real {ω | Z ω ≤ z} = cdf (P.map Z) z := by
  haveI := Measure.isProbabilityMeasure_map hZ
  rw [cdf_eq_real, Measure.real, Measure.real,
    Measure.map_apply_of_aemeasurable hZ measurableSet_Iic]
  rfl

theorem VaR_eq_qf {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (u : ℝ) :
    RiskBasedADL.VaR P Z u = qf (P.map Z) u := by
  unfold RiskBasedADL.VaR qf
  simp_rw [prob_eq_cdf P hZ]

theorem VaR_integrableOn {Z : Ω → ℝ} (hZ : Integrable Z P) {β : ℝ} (hβ : 0 ≤ β) :
    IntegrableOn (fun u => RiskBasedADL.VaR P Z u) (Ioo β 1) := by
  have hae := hZ.aemeasurable
  haveI := Measure.isProbabilityMeasure_map hae
  have hid : Integrable id (P.map Z) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hae).2 hZ
  have := (qf_integrableOn (P.map Z) hid).mono_set (Ioo_subset_Ioo_left hβ)
  simp_rw [VaR_eq_qf P hae]
  exact this

theorem VaR_mono {Z₁ Z₂ : Ω → ℝ} (h1 : Integrable Z₁ P) (h2 : Integrable Z₂ P)
    (h : Z₁ ≤ᵐ[P] Z₂) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    RiskBasedADL.VaR P Z₁ u ≤ RiskBasedADL.VaR P Z₂ u := by
  have hae1 := h1.aemeasurable
  have hae2 := h2.aemeasurable
  haveI := Measure.isProbabilityMeasure_map hae1
  haveI := Measure.isProbabilityMeasure_map hae2
  rw [VaR_eq_qf P hae1, VaR_eq_qf P hae2]
  apply csInf_le_csInf (qf_bdd _ hu0) (qf_nonempty _ hu1)
  intro z hz
  simp only [mem_ofPred_eq] at hz ⊢
  rw [← prob_eq_cdf P hae1, ← prob_eq_cdf P hae2] at *
  refine hz.trans ?_
  have : P {ω | Z₂ ω ≤ z} ≤ P {ω | Z₁ ω ≤ z} :=
    measure_mono_ae (h.mono fun ω hω (h2 : Z₂ ω ≤ z) => hω.trans h2)
  exact ENNReal.toReal_mono (measure_ne_top _ _) this

theorem CVaR_mono {Z₁ Z₂ : Ω → ℝ} (h1 : Integrable Z₁ P) (h2 : Integrable Z₂ P)
    (h : Z₁ ≤ᵐ[P] Z₂) {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) 1) :
    RiskBasedADL.CVaR P Z₁ β ≤ RiskBasedADL.CVaR P Z₂ β := by
  unfold RiskBasedADL.CVaR
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (by linarith [hβ.2]))
  apply setIntegral_mono_on (VaR_integrableOn P h1 hβ.1.le) (VaR_integrableOn P h2 hβ.1.le)
    measurableSet_Ioo
  intro u hu
  exact VaR_mono P h1 h2 h (lt_trans hβ.1 hu.1) hu.2

end RBADL_CVAR


namespace RBADL_CVAR

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem VaR_comp {X : Ω → ℝ} (hX : AEMeasurable X P) {g : ℝ → ℝ} (hg : Continuous g)
    (hgm : Monotone g) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    RiskBasedADL.VaR P (fun ω => g (X ω)) u = g (RiskBasedADL.VaR P X u) := by
  haveI := Measure.isProbabilityMeasure_map hX
  rw [VaR_eq_qf P hX u]
  set q := qf (P.map X) u
  unfold RiskBasedADL.VaR
  apply IsLeast.csInf_eq
  constructor
  · show u ≤ P.real {ω | g (X ω) ≤ g q}
    calc u ≤ cdf (P.map X) q := qf_mem _ hu0 hu1
      _ = P.real {ω | X ω ≤ q} := (prob_eq_cdf P hX q).symm
      _ ≤ P.real {ω | g (X ω) ≤ g q} := measureReal_mono (fun ω (h : X ω ≤ q) => hgm h)
  · intro z hz
    simp only [mem_ofPred_eq] at hz
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ p in nhds q, z < g p := hg.continuousAt.eventually (lt_mem_nhds hlt)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hp' : z < g (q - δ / 2) := hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hsub : {ω | g (X ω) ≤ z} ⊆ {ω | X ω ≤ q - δ / 2} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      by_contra h
      push Not at h
      have := hgm h.le
      linarith
    have h1 : P.real {ω | g (X ω) ≤ z} ≤ cdf (P.map X) (q - δ / 2) := by
      rw [← prob_eq_cdf P hX]; exact measureReal_mono hsub
    have h2 : ¬ (u ≤ cdf (P.map X) (q - δ / 2)) := by
      rw [← qf_le_iff _ hu0 hu1]; simp only [q]; linarith
    exact h2 (hz.trans h1)

/-- the quantile preimage of `[q β, ∞)` is a.e. `(β, 1)` when the law has no atoms -/
theorem qf_ae_set (μ : Measure ℝ) [IsProbabilityMeasure μ] (hat : ∀ x, μ {x} = 0)
    {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) 1) :
    (qf μ ⁻¹' Ici (qf μ β) : Set ℝ) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)] Ioo β 1 := by
  have hae : AEMeasurable (qf μ) (volume.restrict (Ioo (0:ℝ) 1)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (qf_monotoneOn μ)
  have hna : ∀ᵐ u ∂(volume.restrict (Ioo (0:ℝ) 1)), qf μ u ≠ qf μ β := by
    rw [ae_iff]
    have : {u | ¬ qf μ u ≠ qf μ β} = qf μ ⁻¹' {qf μ β} := by ext u; simp
    rw [this, ← Measure.map_apply_of_aemeasurable hae (measurableSet_singleton _), qf_map μ]
    exact hat _
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hna] with u hu hne
  apply propext
  change qf μ u ∈ Ici (qf μ β) ↔ u ∈ Ioo β 1
  simp only [mem_Ici, mem_Ioo]
  constructor
  · intro h
    refine ⟨?_, hu.2⟩
    by_contra hle
    push Not at hle
    have := qf_monotoneOn μ hu ⟨hβ.1, hβ.2⟩ hle
    exact hne (le_antisymm this h)
  · intro h
    exact qf_monotoneOn μ ⟨hβ.1, hβ.2⟩ hu h.1.le

theorem prob_tail {X : Ω → ℝ} (hX : AEMeasurable X P) (hat : ∀ x, (P.map X) {x} = 0)
    {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) 1) :
    P.real {ω | RiskBasedADL.VaR P X β ≤ X ω} = 1 - β := by
  haveI := Measure.isProbabilityMeasure_map hX
  have hae : AEMeasurable (qf (P.map X)) (volume.restrict (Ioo (0:ℝ) 1)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (qf_monotoneOn _)
  rw [VaR_eq_qf P hX]
  have h1 : P.real {ω | qf (P.map X) β ≤ X ω} = (P.map X).real (Ici (qf (P.map X) β)) := by
    rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hX measurableSet_Ici]; rfl
  rw [h1]
  have hs := qf_ae_set (P.map X) hat hβ
  generalize qf (P.map X) β = c at hs ⊢
  conv_lhs => rw [← qf_map (P.map X)]
  rw [Measure.real, Measure.map_apply_of_aemeasurable hae measurableSet_Ici,
    measure_congr hs, Measure.restrict_apply measurableSet_Ioo]
  have : Ioo β 1 ∩ Ioo (0:ℝ) 1 = Ioo β 1 := by
    ext u; simp only [mem_inter_iff, mem_Ioo]; constructor
    · rintro ⟨h, -⟩; exact h
    · rintro h; exact ⟨h, by linarith [hβ.1], h.2⟩
  rw [this, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hβ.2])]

theorem CVaR_tail {X : Ω → ℝ} (hX : AEMeasurable X P) (hat : ∀ x, (P.map X) {x} = 0)
    {g : ℝ → ℝ} (hg : Continuous g) (hgm : Monotone g) {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) 1) :
    RiskBasedADL.CVaR P (fun ω => g (X ω)) β =
      (1 - β)⁻¹ * ∫ ω, {ω | RiskBasedADL.VaR P X β ≤ X ω}.indicator (fun ω => g (X ω)) ω ∂P := by
  haveI := Measure.isProbabilityMeasure_map hX
  set μ := P.map X
  have hae : AEMeasurable (qf μ) (volume.restrict (Ioo (0:ℝ) 1)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (qf_monotoneOn μ)
  unfold RiskBasedADL.CVaR
  congr 1
  have e1 : ∫ u in Ioo β 1, RiskBasedADL.VaR P (fun ω => g (X ω)) u =
      ∫ u in Ioo β 1, g (qf μ u) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    simp only
    rw [VaR_comp P hX hg hgm (lt_trans hβ.1 hu.1) hu.2, VaR_eq_qf P hX]
  rw [e1]
  have e2 : ∫ u in Ioo β 1, g (qf μ u) =
      ∫ u in Ioo (0:ℝ) 1, (Ioo β 1).indicator (fun u => g (qf μ u)) u := by
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    congr 2
    ext u; simp only [mem_inter_iff, mem_Ioo]; constructor
    · intro h; exact ⟨h, by linarith [hβ.1], h.2⟩
    · rintro ⟨h, -⟩; exact h
  rw [e2]
  have e3 : (Ioo β 1).indicator (fun u => g (qf μ u)) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      (qf μ ⁻¹' Ici (qf μ β)).indicator (fun u => g (qf μ u)) :=
    indicator_ae_eq_of_ae_eq_set (qf_ae_set μ (fun x => hat x) hβ).symm
  rw [integral_congr_ae e3]
  have e4 : (qf μ ⁻¹' Ici (qf μ β)).indicator (fun u => g (qf μ u)) =
      fun u => (Ici (qf μ β)).indicator g (qf μ u) := by
    funext u; by_cases h : qf μ u ∈ Ici (qf μ β) <;> simp [indicator, h]
  rw [e4]
  have hgi : Measurable ((Ici (qf μ β)).indicator g) := hg.measurable.indicator measurableSet_Ici
  rw [← integral_map hae hgi.aestronglyMeasurable, qf_map μ,
    integral_map hX hgi.aestronglyMeasurable, VaR_eq_qf P hX]
  congr 1

end RBADL_CVAR


namespace RBADL_CVAR_GBM

theorem tilt (b c : ℝ) :
    ∫ z, (Ici c).indicator (fun z => rexp (b * z)) z ∂(gaussianReal 0 1) =
      rexp (b ^ 2 / 2) * cdf (gaussianReal 0 1) (b - c) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpt : (fun z => gaussianPDFReal 0 1 z • (Ici c).indicator (fun z => rexp (b * z)) z) =
      fun z => rexp (b ^ 2 / 2) * (Ici c).indicator (gaussianPDFReal b 1) z := by
    funext z
    by_cases hz : z ∈ Ici c
    · rw [indicator_of_mem hz, indicator_of_mem hz, gaussianPDFReal_def, gaussianPDFReal_def,
        smul_eq_mul]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp
  rw [hpt, integral_const_mul, integral_indicator measurableSet_Ici]
  congr 1
  have h1 : (gaussianReal b 1).real (Ici c) = ∫ x in Ici c, gaussianPDFReal b 1 x := by
    rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici
        (fun x _ => gaussianPDFReal_nonneg _ _ x))]
  rw [← h1, cdf_eq_real]
  have h2 : gaussianReal b 1 = (gaussianReal 0 1).map (b - ·) := by
    rw [gaussianReal_map_const_sub, sub_zero]
  rw [h2, Measure.real, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ici]
  congr 2
  ext x; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith

/-- transfer of an integral of a function of `Z` to the standard normal law -/
theorem integral_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : Measurable Z) (hlaw : P.map Z = gaussianReal 0 1) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (Z ω) ∂P = ∫ z, f z ∂(gaussianReal 0 1) := by
  rw [← hlaw, integral_map hZ.aemeasurable hf.aestronglyMeasurable]

end RBADL_CVAR_GBM


namespace RBADL_CVAR_A21

open RiskBasedADL RBADL_CVAR RBADL_CVAR_GBM Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- the GBM price map `z ↦ pτ exp(a + b z)` -/
noncomputable def gmap (pτ a b : ℝ) (z : ℝ) : ℝ := pτ * rexp (a + b * z)

theorem gmap_cont (pτ a b : ℝ) : Continuous (gmap pτ a b) := by unfold gmap; fun_prop

theorem gmap_strictMono {pτ a b : ℝ} (hpτ : 0 < pτ) (hb : 0 < b) : StrictMono (gmap pτ a b) := by
  intro x y h
  unfold gmap
  apply mul_lt_mul_of_pos_left _ hpτ
  apply Real.exp_lt_exp.2
  nlinarith

theorem stdNormal_VaR {Z : Ω → ℝ} (hZ : Measurable Z) (hlaw : P.map Z = gaussianReal 0 1) (u : ℝ) :
    VaR P Z u = stdNormalQuantile u := by
  rw [VaR_eq_qf P hZ.aemeasurable, hlaw]; rfl

theorem pT_eq {Z pT : Ω → ℝ} {pτ mu σ Δ : ℝ} (hp : ∀ ω, pT ω = pτ * rexp ((mu - σ ^ 2 / 2) * Δ + σ * √Δ * Z ω)) :
    pT = fun ω => gmap pτ ((mu - σ ^ 2 / 2) * Δ) (σ * √Δ) (Z ω) := by
  funext ω; rw [hp ω]; rfl

theorem gbm_VaR {Z pT : Ω → ℝ} {pτ mu σ Δ β : ℝ} (hpτ : 0 < pτ) (hσ : 0 < σ) (hΔ : 0 < Δ)
    (hβ : β ∈ Ioo (0:ℝ) 1) (hgbm : IsGBM P pT Z pτ mu σ Δ) :
    VaR P pT β = gbmPBeta pτ mu σ Δ β := by
  obtain ⟨hZ, hlaw, hp⟩ := hgbm
  have hb : 0 < σ * √Δ := mul_pos hσ (Real.sqrt_pos.2 hΔ)
  rw [pT_eq hp, VaR_comp P hZ.aemeasurable (gmap_cont _ _ _) (gmap_strictMono hpτ hb).monotone
    hβ.1 hβ.2, stdNormal_VaR hZ hlaw]
  rfl

theorem gbm_noatom {Z pT : Ω → ℝ} {pτ mu σ Δ : ℝ} (hpτ : 0 < pτ) (hσ : 0 < σ) (hΔ : 0 < Δ)
    (hgbm : IsGBM P pT Z pτ mu σ Δ) (x : ℝ) : (P.map pT) {x} = 0 := by
  obtain ⟨hZ, hlaw, hp⟩ := hgbm
  have hb : 0 < σ * √Δ := mul_pos hσ (Real.sqrt_pos.2 hΔ)
  rw [pT_eq hp]
  have : (fun ω => gmap pτ ((mu - σ ^ 2 / 2) * Δ) (σ * √Δ) (Z ω)) =
      gmap pτ ((mu - σ ^ 2 / 2) * Δ) (σ * √Δ) ∘ Z := rfl
  rw [this, ← Measure.map_map (gmap_cont _ _ _).measurable hZ, hlaw,
    Measure.map_apply (gmap_cont _ _ _).measurable (measurableSet_singleton _)]
  apply gaussianReal_absolutelyContinuous 0 one_ne_zero
  apply Set.Subsingleton.measure_zero _ volume
  intro y hy y' hy'
  exact (gmap_strictMono hpτ hb).injective (hy.trans hy'.symm)

theorem gbm_meas {Z pT : Ω → ℝ} {pτ mu σ Δ : ℝ} (hgbm : IsGBM P pT Z pτ mu σ Δ) : Measurable pT := by
  obtain ⟨hZ, hlaw, hp⟩ := hgbm
  rw [pT_eq hp]; exact (gmap_cont _ _ _).measurable.comp hZ

theorem gbm_integrable {Z pT : Ω → ℝ} {pτ mu σ Δ : ℝ} (hgbm : IsGBM P pT Z pτ mu σ Δ) :
    Integrable pT P := by
  obtain ⟨hZ, hlaw, hp⟩ := hgbm
  rw [pT_eq hp]
  have hi : Integrable (gmap pτ ((mu - σ ^ 2 / 2) * Δ) (σ * √Δ)) (gaussianReal 0 1) := by
    have : gmap pτ ((mu - σ ^ 2 / 2) * Δ) (σ * √Δ) =
        fun z => (pτ * rexp ((mu - σ ^ 2 / 2) * Δ)) * rexp (σ * √Δ * z) := by
      funext z; unfold gmap; rw [Real.exp_add]; ring
    rw [this]; exact (integrable_exp_mul_gaussianReal _).const_mul _
  rw [← hlaw] at hi
  exact (integrable_map_measure (gmap_cont _ _ _).measurable.aestronglyMeasurable hZ.aemeasurable).1 hi

/-- Black–Scholes call formula -/
theorem bs_call {Z pT : Ω → ℝ} {pτ mu σ Δ : ℝ} (hpτ : 0 < pτ) (hσ : 0 < σ) (hΔ : 0 < Δ)
    (hgbm : IsGBM P pT Z pτ mu σ Δ) (K : ℝ) (hK : 0 < K) :
    ∫ ω, max (pT ω - K) 0 ∂P =
      pτ * rexp (mu * Δ) * stdNormalCdf (bsD1 pτ mu σ Δ K) - K * stdNormalCdf (bsD2 pτ mu σ Δ K) := by
  obtain ⟨hZ, hlaw, hp⟩ := hgbm
  set a := (mu - σ ^ 2 / 2) * Δ with ha
  set b := σ * √Δ with hbdef
  have hb : 0 < b := mul_pos hσ (Real.sqrt_pos.2 hΔ)
  set c := (Real.log (K / pτ) - a) / b with hc
  have hiff : ∀ z, c ≤ z ↔ K ≤ pτ * rexp (a + b * z) := by
    intro z
    rw [hc, div_le_iff₀ hb, sub_le_iff_le_add, Real.log_le_iff_le_exp (div_pos hK hpτ),
      div_le_iff₀' hpτ, show z * b + a = a + b * z by ring]
  have hpt : ∀ ω, max (pT ω - K) 0 =
      (fun z => pτ * rexp a * (Ici c).indicator (fun z => rexp (b * z)) z -
        K * (Ici c).indicator (fun z => rexp (0 * z)) z) (Z ω) := by
    intro ω
    simp only
    rw [hp ω]
    by_cases h : c ≤ Z ω
    · rw [indicator_of_mem (show Z ω ∈ Ici c from h), indicator_of_mem (show Z ω ∈ Ici c from h),
        zero_mul, Real.exp_zero, max_eq_left (by linarith [(hiff _).1 h]), Real.exp_add]
      ring
    · rw [indicator_of_notMem (show Z ω ∉ Ici c from h),
        indicator_of_notMem (show Z ω ∉ Ici c from h), max_eq_right]
      · ring
      · have := mt (hiff (Z ω)).2 h; push Not at this; linarith
  simp_rw [hpt]
  have hm : Measurable (fun z => pτ * rexp a * (Ici c).indicator (fun z => rexp (b * z)) z -
        K * (Ici c).indicator (fun z => rexp (0 * z)) z) := by
    apply Measurable.sub
    · exact (Measurable.indicator (by fun_prop) measurableSet_Ici).const_mul _
    · exact (Measurable.indicator (by fun_prop) measurableSet_Ici).const_mul _
  rw [integral_comp hZ hlaw hm, integral_sub, integral_const_mul, integral_const_mul, tilt, tilt]
  · unfold stdNormalCdf
    have hb2 : b ^ 2 = σ ^ 2 * Δ := by rw [hbdef, mul_pow, Real.sq_sqrt hΔ.le]
    have he : rexp a * rexp (b ^ 2 / 2) = rexp (mu * Δ) := by
      rw [← Real.exp_add, hb2]; congr 1; rw [ha]; ring
    have hlog : Real.log (K / pτ) = - Real.log (pτ / K) := by
      rw [← Real.log_inv, inv_div]
    have hd1 : b - c = bsD1 pτ mu σ Δ K := by
      unfold bsD1
      rw [hc, ← hbdef, hlog]
      field_simp
      rw [hb2, ha]; ring
    have hd2 : 0 - c = bsD2 pτ mu σ Δ K := by
      unfold bsD2
      rw [← hd1, ← hbdef]; ring
    rw [hd1, hd2, ← he]
    simp only [zero_pow two_ne_zero, zero_div, Real.exp_zero, one_mul]
    ring
  · exact ((integrable_exp_mul_gaussianReal b).indicator measurableSet_Ici).const_mul _
  · exact ((integrable_exp_mul_gaussianReal 0).indicator measurableSet_Ici).const_mul _

end RBADL_CVAR_A21


namespace RBADL_CVAR_A21

open RiskBasedADL RBADL_CVAR RBADL_CVAR_GBM

theorem sf_form {n : ℕ} (M : SingleAssetModel n) (i : Fin n) {x : ℝ} (hx : x < M.q i) (p : ℝ) :
    M.shortfall i x p = (M.q i - x) * max (p - M.pzR i x) 0 := by
  have hpos : 0 < M.q i - x := by linarith
  unfold SingleAssetModel.shortfall SingleAssetModel.equity SingleAssetModel.pzR
  rw [mul_max_of_nonneg _ _ hpos.le, mul_zero]
  congr 1
  field_simp
  ring

theorem sf_cont {n : ℕ} (M : SingleAssetModel n) (i : Fin n) (x : ℝ) :
    Continuous (fun p => M.shortfall i x p) := by
  unfold SingleAssetModel.shortfall SingleAssetModel.equity; fun_prop

theorem sf_mono {n : ℕ} (M : SingleAssetModel n) (i : Fin n) {x : ℝ} (hx : x < M.q i) :
    Monotone (fun p => M.shortfall i x p) := by
  intro p p' h
  simp only
  rw [sf_form M i hx, sf_form M i hx]
  exact mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (by linarith)

end RBADL_CVAR_A21

open RiskBasedADL RBADL_CVAR RBADL_CVAR_GBM RBADL_CVAR_A21 in
theorem solution {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (pT Z : Ω → ℝ) (mu σ Δ β : ℝ) (hσ : 0 < σ) (hΔ : 0 < Δ) (hβ : β ∈ Set.Ioo 0 1)
    (hgbm : IsGBM P pT Z M.pτ mu σ Δ) (i : Fin n) (x : ℝ) (hx : x ∈ Set.Ico 0 (M.q i)) :
    CVaR P (fun ω => M.shortfall i x (pT ω)) β =
        condExpOn P (fun ω => M.shortfall i x (pT ω))
          {ω | gbmPBeta M.pτ mu σ Δ β ≤ pT ω} ∧
      (M.pzR i x ≤ gbmPBeta M.pτ mu σ Δ β →
        CVaR P (fun ω => M.shortfall i x (pT ω)) β =
            (M.q i - x) * (tailMean P pT (gbmPBeta M.pτ mu σ Δ β) β - M.pzR i x) ∧
          CVaR P (fun ω => M.shortfall i x (pT ω)) β =
            M.q i * (tailMean P pT (gbmPBeta M.pτ mu σ Δ β) β - M.pe i) +
              x * (M.pτ - tailMean P pT (gbmPBeta M.pτ mu σ Δ β) β) - M.m i) ∧
      (gbmPBeta M.pτ mu σ Δ β ≤ M.pzR i x →
        CVaR P (fun ω => M.shortfall i x (pT ω)) β =
          (M.q i - x) / (1 - β) * ∫ ω, max (pT ω - M.pzR i x) 0 ∂P) ∧
      ∀ K : ℝ, 0 < K → ∫ ω, max (pT ω - K) 0 ∂P =
        M.pτ * Real.exp (mu * Δ) * stdNormalCdf (bsD1 M.pτ mu σ Δ K) -
          K * stdNormalCdf (bsD2 M.pτ mu σ Δ K) := by
  have hpτ := M.pτ_pos
  have hxq : x < M.q i := hx.2
  have hqx : 0 < M.q i - x := by linarith
  have hβ1 : (1 - β) ≠ 0 := by linarith [hβ.2]
  have hmeas := gbm_meas hgbm
  have hint := gbm_integrable hgbm
  have hat := gbm_noatom hpτ hσ hΔ hgbm
  have hVaR := gbm_VaR hpτ hσ hΔ hβ hgbm
  set pβ := gbmPBeta M.pτ mu σ Δ β
  set A := {ω | pβ ≤ pT ω} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const hmeas
  have hprob : P.real A = 1 - β := by
    have := prob_tail P hmeas.aemeasurable hat hβ
    rw [hVaR] at this; exact this
  have hcvar : CVaR P (fun ω => M.shortfall i x (pT ω)) β =
      (1 - β)⁻¹ * ∫ ω, A.indicator (fun ω => M.shortfall i x (pT ω)) ω ∂P := by
    have := CVaR_tail P hmeas.aemeasurable hat (sf_cont M i x) (sf_mono M i hxq) hβ
    rw [hVaR] at this; exact this
  refine ⟨?_, ?_, ?_, fun K hK => bs_call hpτ hσ hΔ hgbm K hK⟩
  · rw [hcvar, condExpOn, hprob, inv_mul_eq_div]
  · intro hz
    have hpt : A.indicator (fun ω => M.shortfall i x (pT ω)) =
        fun ω => (M.q i - x) * (A.indicator pT ω - M.pzR i x * A.indicator 1 ω) := by
      funext ω
      by_cases h : ω ∈ A
      · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h, sf_form M i hxq,
          max_eq_left (by have : pβ ≤ pT ω := h; linarith), Pi.one_apply, mul_one]
      · rw [indicator_of_notMem h, indicator_of_notMem h, indicator_of_notMem h]; ring
    have hI : ∫ ω, A.indicator (fun ω => M.shortfall i x (pT ω)) ω ∂P =
        (M.q i - x) * (∫ ω, A.indicator pT ω ∂P - M.pzR i x * (1 - β)) := by
      have hi2 : Integrable (fun ω => M.pzR i x * A.indicator (1 : Ω → ℝ) ω) P :=
        ((integrable_const (1:ℝ)).indicator hAm).const_mul _
      rw [hpt, integral_const_mul, integral_sub (hint.indicator hAm) hi2, integral_const_mul,
        integral_indicator_one hAm, hprob]
    have h1 : CVaR P (fun ω => M.shortfall i x (pT ω)) β =
        (M.q i - x) * (tailMean P pT pβ β - M.pzR i x) := by
      rw [hcvar, hI, tailMean]
      field_simp
      rfl
    refine ⟨h1, ?_⟩
    rw [h1]
    unfold SingleAssetModel.pzR
    field_simp
    ring
  · intro hz
    have hpt : A.indicator (fun ω => M.shortfall i x (pT ω)) = fun ω => M.shortfall i x (pT ω) := by
      funext ω
      by_cases h : ω ∈ A
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, sf_form M i hxq, max_eq_right, mul_zero]
        have : ¬ (pβ ≤ pT ω) := h
        linarith
    rw [hcvar, hpt]
    simp_rw [sf_form M i hxq]
    rw [integral_const_mul]
    field_simp
