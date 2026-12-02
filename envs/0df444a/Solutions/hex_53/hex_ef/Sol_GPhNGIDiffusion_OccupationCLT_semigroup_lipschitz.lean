-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.semigroup_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:16:14.982324+00:00
-- url     : https://prove2.me/submissions/5921ab3a-7753-422c-a802-5222bb0002b3

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
import Theorems.hex_ef.hex_4f.Thm_GPhNGIDiffusion_OccupationCLT_drift_lipschitz
import Theorems.hex_42.hex_9f.Thm_GPhNGIDiffusion_OccupationCLT_markov_property
import Theorems.hex_48.hex_69.Thm_GPhNGIDiffusion_OccupationCLT_solution_adapted
import Theorems.hex_42.hex_18.Thm_GPhNGIDiffusion_OccupationCLT_law_density_bound


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.MN

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The product of measures with densities has the product density. -/
lemma pi_withDensity_eq {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (hfm : ∀ i, Measurable (f i))
    (hf0 : ∀ i x, 0 ≤ f i x) (hfi : ∀ i, Integrable (f i)) :
    Measure.pi (fun i => (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f i x))) =
      (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  haveI : ∀ i, IsFiniteMeasure ((volume : Measure ℝ).withDensity
      (fun x => ENNReal.ofReal (f i x))) :=
    fun i => isFiniteMeasure_withDensity_ofReal (hfi i).hasFiniteIntegral
  refine Measure.pi_eq (μ := fun i => (volume : Measure ℝ).withDensity
    (fun x => ENNReal.ofReal (f i x))) (fun s hs => ?_)
  have hprod_int : Integrable (fun x : ι → ℝ => ∏ i, (s i).indicator (f i) (x i))
      (Measure.pi fun _ => volume) :=
    Integrable.fintype_prod (fun i => (hfi i).indicator (hs i))
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have e1 : ∫⁻ x in univ.pi s, ENNReal.ofReal (∏ i, f i (x i)) =
      ∫⁻ x : ι → ℝ, ENNReal.ofReal (∏ i, (s i).indicator (f i) (x i)) := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    congr 1; funext x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      congr 1
      exact Finset.prod_congr rfl (fun i _ => by rw [indicator_of_mem (hx i (mem_univ i))])
    · rw [indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by
        by_contra hc; push_neg at hc; exact hx (fun i _ => hc i)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)]
      simp
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal (by rw [volume_pi]; exact hprod_int)
    (Eventually.of_forall fun x => Finset.prod_nonneg fun i _ =>
      indicator_nonneg (fun y _ => hf0 i y) _)]
  rw [volume_pi, integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [withDensity_apply _ (hs i), ← ofReal_integral_eq_lintegral_ofReal ((hfi i).integrableOn)
      (Eventually.of_forall fun x => hf0 i x), integral_indicator (hs i)]
  · intro i _
    exact integral_nonneg (fun x => indicator_nonneg (fun y _ => hf0 i y) x)

lemma gauss_pdf_ge (T : ℝ≥0) (R x : ℝ) (hx : |x| ≤ R) :
    gaussianPDFReal 0 T R ≤ gaussianPDFReal 0 T x := by
  unfold gaussianPDFReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.2
  have h1 : x ^ 2 ≤ R ^ 2 := by
    have := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
    exact this
  simp only [sub_zero]
  rcases eq_or_ne T 0 with hT | hT
  · rw [hT]; simp
  · have hT' : (0:ℝ) < T := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hT)
    have : (0:ℝ) < 2 * T := by positivity
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right h1 this.le

/-- The law of `B_T` in coordinates is the product of `N(0, T)` laws. -/
lemma law_coords (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B) (T : ℝ≥0) :
    P.map (fun ω => (B T ω).ofLp) = Measure.pi (fun _ : Fin d => gaussianReal 0 T) := by
  have hmi : ∀ i, Measurable (fun ω => B T ω i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hB.1 T)
  have hind : iIndepFun (fun i ω => B T ω i) P :=
    hB.2.2.2.comp (fun i (p : ℝ≥0 → ℝ) => p T) (fun i => measurable_pi_apply T)
  have := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmi i).aemeasurable)).1 hind
  have e : (fun ω => (B T ω).ofLp) = fun ω i => B T ω i := rfl
  rw [e, this]
  congr 1; funext i
  exact ((hB.2.2.1 i).toIsPreBrownianReal.hasLaw_eval T).map_eq

/-- Lebesgue lower bound for the law of `B_T` on balls. -/
lemma law_lower (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B) (T : ℝ≥0) (hT : 0 < T) (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : Set (E d), MeasurableSet S → S ⊆ Metric.closedBall 0 R →
      ENNReal.ofReal c * volume S ≤ P.map (B T) S := by
  set g : ℝ → ℝ := gaussianPDFReal 0 T with hg
  refine ⟨g R ^ d, pow_pos (gaussianPDFReal_pos 0 T R hT.ne') d, fun S hS hSR => ?_⟩
  have hBm : Measurable (B T) := hB.1 T
  have hpi := law_coords P B hB T
  have hgauss : gaussianReal 0 T = (volume : Measure ℝ).withDensity
      (fun x => ENNReal.ofReal (g x)) := gaussianReal_of_var_ne_zero 0 hT.ne'
  have hpw := pi_withDensity_eq (ι := Fin d) (fun _ => g) (fun _ => measurable_gaussianPDFReal 0 T)
    (fun _ x => gaussianPDFReal_nonneg 0 T x) (fun _ => integrable_gaussianPDFReal 0 T)
  rw [← hgauss] at hpw
  set S' : Set (Fin d → ℝ) := (fun x => WithLp.toLp 2 x) ⁻¹' S with hS'
  have hS'm : MeasurableSet S' := (PiLp.volume_preserving_toLp (Fin d)).measurable hS
  have e1 : P.map (B T) S = P.map (fun ω => (B T ω).ofLp) S' := by
    rw [Measure.map_apply hBm hS, Measure.map_apply (by fun_prop) hS'm]
    rfl
  have e2 : volume S = volume S' :=
    ((PiLp.volume_preserving_toLp (Fin d)).measure_preimage hS.nullMeasurableSet).symm
  rw [e1, e2, hpi, hpw, withDensity_apply _ hS'm, ← setLIntegral_const]
  refine setLIntegral_mono' hS'm (fun x hx => ?_)
  apply ENNReal.ofReal_le_ofReal
  have hpc : g R ^ d = ∏ _i : Fin d, g R := by simp [Finset.prod_const]
  rw [hpc]
  refine Finset.prod_le_prod (fun i _ => gaussianPDFReal_nonneg 0 T R) (fun i _ => ?_)
  apply gauss_pdf_ge
  have hxS : WithLp.toLp 2 x ∈ Metric.closedBall (0 : E d) R := hSR hx
  rw [Metric.mem_closedBall, dist_zero_right] at hxS
  have := PiLp.norm_apply_le (WithLp.toLp 2 x) i
  rw [Real.norm_eq_abs] at this
  exact this.trans hxS

end GPhNGIDiffusion.OccupationCLT.MN


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.GS

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

/-- The product Gaussian `N(0, ε)^{⊗ d}` on coordinates. -/
noncomputable def gpi (ε : ℝ≥0) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => gaussianReal 0 ε)

/-- The centred Gaussian `N(0, ε I)` on `E d`. -/
noncomputable def gnu (ε : ℝ≥0) : Measure (E d) := (gpi (d := d) ε).map (WithLp.toLp 2)

instance (ε : ℝ≥0) : IsProbabilityMeasure (gpi (d := d) ε) := by
  unfold gpi; infer_instance

lemma toLp_meas : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → E d) :=
  (PiLp.volume_preserving_toLp (Fin d)).measurable

instance (ε : ℝ≥0) : IsProbabilityMeasure (gnu (d := d) ε) := by
  unfold gnu; exact Measure.isProbabilityMeasure_map toLp_meas.aemeasurable

/-- The Cameron–Martin density `L_a(z) = exp((⟨a,z⟩ − |a|²/2)/ε)`. -/
noncomputable def L (ε : ℝ≥0) (a z : E d) : ℝ := Real.exp ((inner ℝ a z - ‖a‖ ^ 2 / 2) / ε)

lemma L_pos (ε : ℝ≥0) (a z : E d) : 0 < L ε a z := Real.exp_pos _

lemma L_meas (ε : ℝ≥0) (a : E d) : Measurable (L ε a) := by
  unfold L; fun_prop

lemma pdf_shift (ε : ℝ≥0) (hε : ε ≠ 0) (a x : ℝ) :
    gaussianPDFReal a ε x = gaussianPDFReal 0 ε x * Real.exp ((a * x - a ^ 2 / 2) / ε) := by
  have h : (ε : ℝ) ≠ 0 := by exact_mod_cast hε
  unfold gaussianPDFReal
  simp only [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

lemma gauss_eq (ε : ℝ≥0) (hε : ε ≠ 0) (m : ℝ) :
    gaussianReal m ε = volume.withDensity (fun x => ENNReal.ofReal (gaussianPDFReal m ε x)) := by
  rw [gaussianReal_of_var_ne_zero _ hε, gaussianPDF_def]

lemma pi_gauss (ε : ℝ≥0) (hε : ε ≠ 0) (m : Fin d → ℝ) :
    Measure.pi (fun i => gaussianReal (m i) ε) =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal (m i) ε (x i))) := by
  simp_rw [gauss_eq ε hε]
  exact MN.pi_withDensity_eq (fun i => gaussianPDFReal (m i) ε)
    (fun i => measurable_gaussianPDFReal _ _) (fun i x => gaussianPDFReal_nonneg _ _ _)
    (fun i => integrable_gaussianPDFReal _ _)

lemma gpi_map_add (ε : ℝ≥0) (hε : ε ≠ 0) (a : Fin d → ℝ) :
    (gpi ε).map (fun x => x + a) = (gpi ε).withDensity
      (fun x => ENNReal.ofReal (∏ i, Real.exp ((a i * x i - a i ^ 2 / 2) / ε))) := by
  haveI : ∀ i, SigmaFinite ((gaussianReal 0 ε).map (fun y => y + a i)) := fun i => by
    rw [gaussianReal_map_add_const]; infer_instance
  have h1 : (gpi ε).map (fun x => x + a) = Measure.pi (fun i => gaussianReal (a i) ε) := by
    have := Measure.pi_map_pi (μ := fun _ : Fin d => gaussianReal 0 ε)
      (f := fun i (y : ℝ) => y + a i) (fun i => (measurable_add_const _).aemeasurable)
    have e : (fun x : Fin d → ℝ => x + a) = fun x i => x i + a i := by
      funext x i; rfl
    rw [gpi, e, this]
    congr 1; funext i
    rw [gaussianReal_map_add_const, zero_add]
  rw [h1, pi_gauss ε hε, gpi]
  have h0 : Measure.pi (fun _ : Fin d => gaussianReal 0 ε) =
      Measure.pi (fun i : Fin d => gaussianReal ((0 : Fin d → ℝ) i) ε) := rfl
  rw [h0, pi_gauss ε hε, ← withDensity_mul]
  · congr 1; funext x
    simp only [Pi.mul_apply, Pi.zero_apply]
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _),
      ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => pdf_shift ε hε _ _
  · exact ENNReal.measurable_ofReal.comp (Finset.measurable_prod _
      fun i _ => (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i))
  · exact ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => by fun_prop)

lemma prod_exp_eq (ε : ℝ≥0) (a x : Fin d → ℝ) :
    ∏ i, Real.exp ((a i * x i - a i ^ 2 / 2) / ε) =
      L ε (WithLp.toLp 2 a) (WithLp.toLp 2 x) := by
  rw [← Real.exp_sum, L]
  congr 1
  have h1 : inner ℝ (WithLp.toLp 2 a) (WithLp.toLp 2 x) = ∑ i, a i * x i := by
    simp [PiLp.inner_apply, mul_comm]
  have h2 : ‖(WithLp.toLp 2 a : E d)‖ ^ 2 = ∑ i, a i ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  rw [h1, h2]
  simp only [sub_div, Finset.sum_sub_distrib, Finset.sum_div]

lemma toLp_add_ofLp (x : Fin d → ℝ) (a : E d) :
    WithLp.toLp 2 x + a = WithLp.toLp 2 (x + a.ofLp) := by
  rfl

/-- Cameron–Martin shift identity (Bochner form). -/
lemma shift_integral (ε : ℝ≥0) (hε : ε ≠ 0) (a : E d) (f : E d → ℝ) (hf : Measurable f) :
    ∫ z, f (z + a) ∂(gnu ε) = ∫ z, L ε a z * f z ∂(gnu ε) := by
  rw [gnu, integral_map toLp_meas.aemeasurable (f := fun z => f (z + a))
      (hf.comp (measurable_add_const a)).aestronglyMeasurable,
    integral_map toLp_meas.aemeasurable (f := fun z => L ε a z * f z)
      ((L_meas ε a).mul hf).aestronglyMeasurable]
  have e1 : (fun x : Fin d → ℝ => f (WithLp.toLp 2 x + a)) =
      fun x => (f ∘ WithLp.toLp 2) (x + a.ofLp) := by
    funext x; rw [toLp_add_ofLp]; rfl
  rw [e1, ← integral_map (measurable_add_const _).aemeasurable
    (hf.comp toLp_meas).aestronglyMeasurable, gpi_map_add ε hε,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext x
  rw [smul_eq_mul, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le),
    prod_exp_eq]
  rfl

/-- Cameron–Martin shift identity (lower Lebesgue integral form). -/
lemma shift_lintegral (ε : ℝ≥0) (hε : ε ≠ 0) (a : E d) (f : E d → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f (z + a) ∂(gnu ε) = ∫⁻ z, ENNReal.ofReal (L ε a z) * f z ∂(gnu ε) := by
  rw [gnu, lintegral_map (f := fun z => f (z + a)) (hf.comp (measurable_add_const a)) toLp_meas,
    lintegral_map (f := fun z => ENNReal.ofReal (L ε a z) * f z)
      ((ENNReal.measurable_ofReal.comp (L_meas ε a)).mul hf) toLp_meas]
  have e1 : (fun x : Fin d → ℝ => f (WithLp.toLp 2 x + a)) =
      fun x => (f ∘ WithLp.toLp 2) (x + a.ofLp) := by
    funext x; rw [toLp_add_ofLp]; rfl
  rw [e1, ← lintegral_map (hf.comp toLp_meas) (measurable_add_const _), gpi_map_add ε hε,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (hf.comp toLp_meas)]
  congr 1; funext x
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [prod_exp_eq]

lemma shift_integrable (ε : ℝ≥0) (hε : ε ≠ 0) (a : E d) (f : E d → ℝ) (hf : Measurable f)
    (hi : Integrable (fun z => f (z + a)) (gnu ε)) :
    Integrable (fun z => L ε a z * f z) (gnu ε) := by
  refine ⟨((L_meas ε a).mul hf).aestronglyMeasurable, ?_⟩
  have h := hi.2
  unfold HasFiniteIntegral at h ⊢
  have e : ∫⁻ z, ‖L ε a z * f z‖ₑ ∂(gnu ε) = ∫⁻ z, ‖f (z + a)‖ₑ ∂(gnu ε) := by
    rw [shift_lintegral ε hε a (fun z => ‖f z‖ₑ) hf.enorm]
    congr 1; funext z
    rw [enorm_mul, Real.enorm_eq_ofReal (L_pos ε a z).le]
  rwa [e]

end GPhNGIDiffusion.OccupationCLT.GS


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.GS

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

lemma inner_comp (c : E d) :
    (fun x : Fin d → ℝ => inner ℝ c (WithLp.toLp 2 x)) =
      ∑ i, fun x : Fin d → ℝ => (fun y : ℝ => c i * y) (x i) := by
  funext x
  simp [Finset.sum_apply, PiLp.inner_apply, mul_comm]

lemma inner_meas (c : E d) : Measurable (fun z : E d => inner ℝ c z) := by fun_prop

lemma coord_memLp (ε : ℝ≥0) (c : E d) (i : Fin d) :
    MemLp (fun y : ℝ => c i * y) 2 (gaussianReal 0 ε) :=
  (memLp_id_gaussianReal 2).const_mul (c i)

lemma inner_memLp (ε : ℝ≥0) (c : E d) : MemLp (fun z : E d => inner ℝ c z) 2 (gnu ε) := by
  rw [gnu, memLp_map_measure_iff (inner_meas c).aestronglyMeasurable toLp_meas.aemeasurable]
  have e : (fun z : E d => inner ℝ c z) ∘ WithLp.toLp 2 =
      ∑ i, fun x : Fin d → ℝ => (fun y : ℝ => c i * y) (x i) := inner_comp c
  rw [e]
  refine memLp_finset_sum' _ fun i _ => ?_
  exact (coord_memLp ε c i).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 ε) i)

lemma inner_integrable (ε : ℝ≥0) (c : E d) : Integrable (fun z : E d => inner ℝ c z) (gnu ε) :=
  (inner_memLp ε c).integrable one_le_two

lemma inner_mean (ε : ℝ≥0) (c : E d) : ∫ z, inner ℝ c z ∂(gnu ε) = 0 := by
  rw [gnu, integral_map toLp_meas.aemeasurable (inner_meas c).aestronglyMeasurable]
  have e : (fun x : Fin d → ℝ => inner ℝ c (WithLp.toLp 2 x)) =
      fun x => ∑ i, c i * x i := by
    funext x; simp [PiLp.inner_apply, mul_comm]
  rw [e, integral_finset_sum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    have h := integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 ε) (i := i)
      (f := fun y : ℝ => c i * y) (by fun_prop)
    rw [gpi, h, integral_const_mul, integral_id_gaussianReal, mul_zero]
  · intro i _
    exact ((coord_memLp ε c i).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 ε) i)).integrable one_le_two

lemma inner_var (ε : ℝ≥0) (c : E d) :
    Var[fun z : E d => inner ℝ c z; gnu ε] = ε * ‖c‖ ^ 2 := by
  rw [gnu, variance_map (inner_meas c).aemeasurable toLp_meas.aemeasurable]
  have e : (fun z : E d => inner ℝ c z) ∘ WithLp.toLp 2 =
      ∑ i, fun x : Fin d → ℝ => (fun y : ℝ => c i * y) (x i) := inner_comp c
  rw [e, gpi, variance_sum_pi (fun i => coord_memLp ε c i)]
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := variance_const_mul (c i) (fun y : ℝ => y) (gaussianReal 0 ε)
  have h2 : Var[fun y : ℝ => y; gaussianReal 0 ε] = ε := variance_id_gaussianReal
  rw [h1, h2]
  simp [Real.norm_eq_abs, sq_abs, mul_comm]

lemma inner_sq (ε : ℝ≥0) (c : E d) :
    ∫ z, (inner ℝ c z) ^ 2 ∂(gnu ε) = ε * ‖c‖ ^ 2 := by
  have h := variance_eq_sub (inner_memLp ε c)
  rw [inner_var, inner_mean] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h
  rw [h]; rfl

lemma inner_abs_le (ε : ℝ≥0) (c : E d) :
    ∫ z, |inner ℝ c z| ∂(gnu ε) ≤ Real.sqrt ε * ‖c‖ := by
  have hm : MemLp (fun z : E d => |inner ℝ c z|) 2 (gnu ε) := (inner_memLp ε c).abs
  have h := variance_eq_sub hm
  have h0 := variance_nonneg (fun z : E d => |inner ℝ c z|) (gnu ε)
  have e : (gnu ε)[(fun z : E d => |inner ℝ c z|) ^ 2] = ∫ z, (inner ℝ c z) ^ 2 ∂(gnu ε) := by
    congr 1; funext z; simp [sq_abs]
  rw [e, inner_sq] at h
  have h2 : (∫ z, |inner ℝ c z| ∂(gnu ε)) ^ 2 ≤ ε * ‖c‖ ^ 2 := by linarith
  have h3 : 0 ≤ ∫ z, |inner ℝ c z| ∂(gnu ε) := integral_nonneg fun z => abs_nonneg _
  calc ∫ z, |inner ℝ c z| ∂(gnu ε) = Real.sqrt ((∫ z, |inner ℝ c z| ∂(gnu ε)) ^ 2) :=
        (Real.sqrt_sq h3).symm
    _ ≤ Real.sqrt (ε * ‖c‖ ^ 2) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt ε * ‖c‖ := by
        rw [Real.sqrt_mul (NNReal.coe_nonneg ε), Real.sqrt_sq (norm_nonneg c)]

end GPhNGIDiffusion.OccupationCLT.GS


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Interval

namespace GPhNGIDiffusion.OccupationCLT.GS

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

lemma L_smul (ε : ℝ≥0) (s : ℝ) (c z : E d) :
    L ε (s • c) z = Real.exp ((s * inner ℝ c z - s ^ 2 * ‖c‖ ^ 2 / 2) / ε) := by
  rw [L, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- `∂ₛ L_{sc}(z)`. -/
noncomputable def dL (ε : ℝ≥0) (c z : E d) (s : ℝ) : ℝ :=
  L ε (s • c) z * ((inner ℝ c z - s * ‖c‖ ^ 2) / ε)

lemma dL_eq (ε : ℝ≥0) (c z : E d) (s : ℝ) : dL ε c z s =
    Real.exp ((s * inner ℝ c z - s ^ 2 * ‖c‖ ^ 2 / 2) / ε) * ((inner ℝ c z - s * ‖c‖ ^ 2) / ε) := by
  rw [dL, L_smul]

lemma L_hasDeriv (ε : ℝ≥0) (c z : E d) (s : ℝ) :
    HasDerivAt (fun s => L ε (s • c) z) (dL ε c z s) s := by
  have e : (fun s : ℝ => L ε (s • c) z) =
      fun s => Real.exp ((s * inner ℝ c z - s ^ 2 * ‖c‖ ^ 2 / 2) / ε) :=
    funext fun s => L_smul ε s c z
  rw [e, dL_eq]
  have h1 : HasDerivAt (fun s : ℝ => s * inner ℝ c z) (inner ℝ c z) s := by
    simpa using (hasDerivAt_id s).mul_const (inner ℝ c z)
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * ‖c‖ ^ 2 / 2) (s * ‖c‖ ^ 2) s := by
    refine (((hasDerivAt_pow 2 s).mul_const (‖c‖ ^ 2)).div_const 2).congr_deriv ?_
    rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring
  have h := (h1.sub h2).div_const (ε : ℝ)
  exact h.exp

lemma L_zero (ε : ℝ≥0) (c z : E d) : L ε ((0:ℝ) • c) z = 1 := by
  simp [L]

lemma dL_cont (ε : ℝ≥0) (c z : E d) : Continuous (dL ε c z) := by
  have e : dL ε c z = fun s => Real.exp ((s * inner ℝ c z - s ^ 2 * ‖c‖ ^ 2 / 2) / ε) *
      ((inner ℝ c z - s * ‖c‖ ^ 2) / ε) := funext fun s => dL_eq ε c z s
  rw [e]; fun_prop

lemma dL_joint (ε : ℝ≥0) (c : E d) : Measurable (fun p : ℝ × E d => dL ε c p.2 p.1) := by
  have e : (fun p : ℝ × E d => dL ε c p.2 p.1) = fun p =>
      Real.exp ((p.1 * inner ℝ c p.2 - p.1 ^ 2 * ‖c‖ ^ 2 / 2) / ε) *
        ((inner ℝ c p.2 - p.1 * ‖c‖ ^ 2) / ε) := funext fun p => dL_eq ε c p.2 p.1
  rw [e]; exact (by fun_prop : Continuous _).measurable

lemma inner_shift (c z : E d) (s : ℝ) :
    inner ℝ c (z + s • c) - s * ‖c‖ ^ 2 = inner ℝ c z := by
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring

lemma bdd_int (ε : ℝ≥0) (f : E d → ℝ) (hf : Measurable f) (K : ℝ) (hK : ∀ z, |f z| ≤ K) :
    Integrable f (gnu ε) :=
  Integrable.mono' (integrable_const K) hf.aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hK z)

/-- Gaussian integration by parts in a fixed direction (Bismut formula for `N(0, εI)`). -/
theorem gauss_bismut (ε : ℝ≥0) (hε : ε ≠ 0) (c : E d) (h : E d → ℝ) (hm : Measurable h)
    (K : ℝ) (hK : ∀ z, |h z| ≤ K) (hc : ∀ z, Continuous fun δ : ℝ => h (z + δ • c)) (δ₀ : ℝ) :
    HasDerivAt (fun δ : ℝ => ∫ z, h (z + δ • c) ∂(gnu ε))
      ((∫ z, h (z + δ₀ • c) * inner ℝ c z ∂(gnu ε)) / ε) δ₀ := by
  set ν := gnu (d := d) ε with hν
  set g : ℝ → ℝ := fun s => (∫ z, h (z + s • c) * inner ℝ c z ∂ν) / ε with hg
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hε' : (0:ℝ) < ε := by
    have := ε.2; exact lt_of_le_of_ne this (by exact_mod_cast hε.symm)
  have hgc : Continuous g := by
    refine Continuous.div_const ?_ _
    refine continuous_of_dominated (bound := fun z => K * |inner ℝ c z|) (fun s => ?_)
      (fun s => ?_) ?_ ?_
    · exact ((hm.comp (measurable_add_const _)).mul (inner_meas c)).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hK _) (abs_nonneg _)
    · exact (inner_integrable ε c).abs.const_mul K
    · exact Eventually.of_forall fun z => (hc z).mul continuous_const
  have hmeas_s : ∀ s : ℝ, Measurable fun z => h (z + s • c) := fun s =>
    hm.comp (measurable_add_const _)
  -- the slice identity
  set f : ℝ → E d → ℝ := fun s z => h z * ((inner ℝ c z - s * ‖c‖ ^ 2) / ε) with hf
  have hfm : ∀ s, Measurable (f s) := fun s => hm.mul (by fun_prop)
  have hfs : ∀ s z, f s (z + s • c) = h (z + s • c) * (inner ℝ c z / ε) := by
    intro s z; simp only [hf]; rw [inner_shift]
  have hfi : ∀ s, Integrable (fun z => f s (z + s • c)) ν := by
    intro s
    simp_rw [hfs]
    exact ((inner_integrable ε c).div_const _).bdd_mul (hmeas_s s).aestronglyMeasurable
      (c := K) (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hK _)
  have hslice : ∀ s, ∫ z, h z * dL ε c z s ∂ν = g s := by
    intro s
    have e1 : (fun z => h z * dL ε c z s) = fun z => L ε (s • c) z * f s z := by
      funext z; simp only [dL, hf]; ring
    rw [e1, ← shift_integral ε hε (s • c) (f s) (hfm s), hg]
    simp_rw [hfs]
    rw [← integral_div]
    congr 1; funext z; ring
  have hslice_int : ∀ s, Integrable (fun z => h z * dL ε c z s) ν := by
    intro s
    have e1 : (fun z => h z * dL ε c z s) = fun z => L ε (s • c) z * f s z := by
      funext z; simp only [dL, hf]; ring
    rw [e1]; exact shift_integrable ε hε (s • c) (f s) (hfm s) (hfi s)
  have hslice_norm : ∀ s, ∫ z, ‖h z * dL ε c z s‖ ∂ν ≤ K * ((∫ z, |inner ℝ c z| ∂ν) / ε) := by
    intro s
    have e1 : (fun z => ‖h z * dL ε c z s‖) = fun z => L ε (s • c) z * |f s z| := by
      funext z
      simp only [dL, hf, Real.norm_eq_abs, abs_mul, abs_of_pos (L_pos ε (s • c) z)]; ring
    rw [e1, ← shift_integral ε hε (s • c) (fun z => |f s z|) (hfm s).abs]
    simp_rw [hfs, abs_mul, abs_div, abs_of_pos hε']
    rw [← integral_div, ← integral_const_mul]
    refine integral_mono ?_ ?_ fun z => ?_
    · exact ((hfi s).abs).congr (Eventually.of_forall fun z => by simp only [hfs, abs_mul, abs_div, abs_of_pos hε'])
    · exact ((inner_integrable ε c).abs.div_const (ε : ℝ)).const_mul K
    · exact mul_le_mul_of_nonneg_right (hK _) (by positivity)
  have key : ∀ δ, ∫ z, h (z + δ • c) ∂ν = ∫ z, h z ∂ν + ∫ s in (0:ℝ)..δ, g s := by
    intro δ
    haveI : IsFiniteMeasure (volume.restrict (Ι (0:ℝ) δ)) :=
      isFiniteMeasure_restrict.2 (by rw [Set.uIoc]; exact measure_Ioc_lt_top.ne)
    have hprod_m : Measurable (Function.uncurry fun s z => h z * dL ε c z s) :=
      (hm.comp measurable_snd).mul (dL_joint ε c)
    have hint : Integrable (Function.uncurry fun s z => h z * dL ε c z s)
        ((volume.restrict (Ι (0:ℝ) δ)).prod ν) := by
      rw [integrable_prod_iff hprod_m.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun s => hslice_int s, ?_⟩
      refine Integrable.mono' (integrable_const (K * ((∫ z, |inner ℝ c z| ∂ν) / ε))) ?_
        (Eventually.of_forall fun s => ?_)
      · exact hprod_m.aestronglyMeasurable.norm.integral_prod_right'
      · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
        exact hslice_norm s
    have hswap := intervalIntegral_integral_swap hint
    have hinner : ∀ z, ∫ s in (0:ℝ)..δ, h z * dL ε c z s = h z * (L ε (δ • c) z - 1) := by
      intro z
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => L_hasDeriv ε c z s) ((dL_cont ε c z).intervalIntegrable _ _), L_zero]
    have hLh : Integrable (fun z => L ε (δ • c) z * h z) ν :=
      shift_integrable ε hε (δ • c) h hm (bdd_int ε _ (hmeas_s δ) K fun z => hK _)
    have hh : Integrable h ν := bdd_int ε h hm K hK
    calc ∫ z, h (z + δ • c) ∂ν = ∫ z, L ε (δ • c) z * h z ∂ν := shift_integral ε hε _ h hm
      _ = ∫ z, h z ∂ν + ∫ z, h z * (L ε (δ • c) z - 1) ∂ν := by
          rw [← integral_add hh]
          · congr 1; funext z; ring
          · exact (hLh.sub hh).congr (Eventually.of_forall fun z => by simp only [Pi.sub_apply]; ring)
      _ = ∫ z, h z ∂ν + ∫ s in (0:ℝ)..δ, g s := by
          congr 1
          simp_rw [← hinner, ← hslice]
          exact hswap.symm
  have e : (fun δ : ℝ => ∫ z, h (z + δ • c) ∂ν) = fun δ => ∫ z, h z ∂ν + ∫ s in (0:ℝ)..δ, g s :=
    funext key
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
    (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt).const_add _

end GPhNGIDiffusion.OccupationCLT.GS


open MeasureTheory Filter Topology
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT.AdaptedWork

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Grid times `t_k = k t / N`. -/
noncomputable def tk (t : ℝ≥0) (N k : ℕ) : ℝ≥0 := (k : ℝ≥0) * t / (N : ℝ≥0)

/-- The Euler scheme on the grid `t_k = k t/N`. -/
noncomputable def euler (b : E d → E d) (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d)
    (x : E d) (t : ℝ≥0) (N : ℕ) : ℕ → Ω → E d
  | 0 => fun ω => x + mat σ (B 0 ω)
  | k + 1 => fun ω => euler b σ B x t N k ω + ((t : ℝ) / N) • b (euler b σ B x t N k ω)
      + mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω)

lemma tk_le (t : ℝ≥0) (N k : ℕ) (hk : k ≤ N) : tk t N k ≤ t := by
  unfold tk
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  · rw [div_le_iff₀ (by exact_mod_cast hN)]
    calc (k : ℝ≥0) * t ≤ (N : ℝ≥0) * t := by gcongr
      _ = t * N := mul_comm _ _

lemma coe_tk (t : ℝ≥0) (N k : ℕ) : ((tk t N k : ℝ≥0) : ℝ) = k * (t : ℝ) / N := by
  simp [tk]

/-- The natural past σ-algebra. -/
abbrev past (B : ℝ≥0 → Ω → E d) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ r : Set.Iic t, MeasurableSpace.comap (B r.1) inferInstance

lemma measurable_B_past (B : ℝ≥0 → Ω → E d) (t r : ℝ≥0) (hr : r ≤ t) :
    Measurable[past B t] (B r) := by
  rw [measurable_iff_comap_le]
  exact le_iSup (fun r : Set.Iic t => MeasurableSpace.comap (B r.1) inferInstance) ⟨r, hr⟩

lemma measurable_euler (b : E d → E d) (hb : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → E d) (x : E d) (t : ℝ≥0) (N : ℕ) :
    ∀ k, k ≤ N → Measurable[past B t] (euler b σ B x t N k) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact measurable_const.add ((mat σ).continuous.measurable.comp
      (measurable_B_past B t 0 (by positivity)))
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hB1 := measurable_B_past B t _ (tk_le t N (k + 1) hk)
    have hB0 := measurable_B_past B t _ (tk_le t N k (by omega))
    have hbm : Measurable b := hb.measurable
    have hσ : Measurable (mat σ) := (mat σ).continuous.measurable
    have h2 : Measurable[past B t] (fun ω => b (euler b σ B x t N k ω)) := hbm.comp h1
    have h3 : Measurable[past B t] (fun ω => ((t : ℝ) / N) • b (euler b σ B x t N k ω)) :=
      (continuous_const_smul ((t : ℝ) / N)).measurable.comp h2
    have h4 : Measurable[past B t] (fun ω => B (tk t N (k + 1)) ω - B (tk t N k) ω) :=
      hB1.sub hB0
    have h5 : Measurable[past B t] (fun ω => mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω)) :=
      hσ.comp h4
    have h6 := (h1.add h3).add h5
    exact h6

lemma lip_cont (b : E d → E d) (L : ℝ) (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖) :
    Continuous b := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => hb z y) ?_
  have : Tendsto (fun z : E d => L * ‖z - y‖) (𝓝 y) (𝓝 (L * ‖y - y‖)) :=
    (continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const))).tendsto y
  simpa using this

/-- Error bound for the Euler scheme in terms of the modulus of continuity of the path. -/
lemma euler_error (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsSolution b σ B X) (x : E d) (ω : Ω) (t : ℝ≥0) (N : ℕ) (hN : 0 < N) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hmod : ∀ r : ℝ, ∀ k : ℕ, k < N → (k : ℝ) * t / N ≤ r → r ≤ (k + 1) * t / N →
      ‖X x r.toNNReal ω - X x (tk t N k) ω‖ ≤ ε) :
    ∀ k, k ≤ N → ‖X x (tk t N k) ω - euler b σ B x t N k ω‖ ≤
      ε * ((1 + L * ((t : ℝ) / N)) ^ k - 1) := by
  obtain ⟨hXc, hXe⟩ := hX x ω
  have hbc : Continuous b := lip_cont b L hb
  have hgX : Continuous (fun s : ℝ => b (X x s.toNNReal ω)) :=
    hbc.comp (hXc.comp continuous_real_toNNReal)
  set h : ℝ := (t : ℝ) / N with hh
  have hh0 : 0 ≤ h := by positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : tk t N 0 = 0 := by simp [tk]
    have := hXe 0
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at this
    rw [h0, this]
    simp [euler]
  | succ k ih =>
    intro hk
    have hek := ih (by omega)
    set e := X x (tk t N k) ω - euler b σ B x t N k ω with he
    set Y := euler b σ B x t N k ω with hY
    have hτk : ((tk t N k : ℝ≥0) : ℝ) = k * t / N := coe_tk t N k
    have hτk1 : ((tk t N (k + 1) : ℝ≥0) : ℝ) = (k + 1) * t / N := by
      rw [coe_tk]; push_cast; ring
    have hlen : (k + 1 : ℝ) * t / N - k * t / N = h := by rw [hh]; field_simp; ring
    -- increment of X
    have hinc : X x (tk t N (k + 1)) ω - X x (tk t N k) ω =
        (∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b (X x r.toNNReal ω)) +
          mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω) := by
      have key := intervalIntegral.integral_interval_sub_left (μ := volume) (a := 0)
        (b := (k + 1 : ℝ) * t / N) (c := (k : ℝ) * t / N) (hgX.intervalIntegrable _ _)
        (hgX.intervalIntegrable _ _)
      rw [hXe (tk t N (k + 1)), hXe (tk t N k), hτk, hτk1, map_sub, ← key]
      abel
    have hconst : (∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b Y) = h • b Y := by
      rw [intervalIntegral.integral_const, hlen]
    have heq : X x (tk t N (k + 1)) ω - euler b σ B x t N (k + 1) ω =
        e + ∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (X x r.toNNReal ω) - b Y) := by
      rw [intervalIntegral.integral_sub (hgX.intervalIntegrable _ _) intervalIntegrable_const,
        hconst]
      have : X x (tk t N (k + 1)) ω = X x (tk t N k) ω +
          ((∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b (X x r.toNNReal ω)) +
            mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω)) := by rw [← hinc]; abel
      rw [this]
      simp only [euler, he, hY, hh]
      abel
    have hint : ‖∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (X x r.toNNReal ω) - b Y)‖
        ≤ L * (ε + ‖e‖) * |((k + 1 : ℝ) * t / N) - k * t / N| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      have hab : (k : ℝ) * t / N ≤ (k + 1) * t / N := by
        have : (k : ℝ) * t ≤ (k + 1) * t := by nlinarith [t.2]
        exact div_le_div_of_nonneg_right this hNr.le
      rw [Set.uIoc_of_le hab] at hr
      have hm := hmod r k (by omega) hr.1.le hr.2
      calc ‖b (X x r.toNNReal ω) - b Y‖ ≤ L * ‖X x r.toNNReal ω - Y‖ := hb _ _
        _ ≤ L * (ε + ‖e‖) := by
            gcongr
            calc ‖X x r.toNNReal ω - Y‖ = ‖(X x r.toNNReal ω - X x (tk t N k) ω) + e‖ := by
                  rw [he]; abel_nf
              _ ≤ ‖X x r.toNNReal ω - X x (tk t N k) ω‖ + ‖e‖ := norm_add_le _ _
              _ ≤ ε + ‖e‖ := by linarith
    rw [hlen, abs_of_nonneg hh0] at hint
    rw [heq]
    have hpow : (1 : ℝ) ≤ (1 + L * h) ^ k := one_le_pow₀ (by nlinarith)
    calc ‖e + ∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (X x r.toNNReal ω) - b Y)‖
        ≤ ‖e‖ + L * (ε + ‖e‖) * h := (norm_add_le _ _).trans (by linarith)
      _ = (1 + L * h) * ‖e‖ + L * h * ε := by ring
      _ ≤ (1 + L * h) * (ε * ((1 + L * h) ^ k - 1)) + L * h * ε := by
          gcongr
      _ = ε * ((1 + L * h) ^ (k + 1) - 1) := by ring

/-- The Euler scheme converges pathwise to the solution. -/
lemma euler_tendsto (b : E d → E d) (L : ℝ) (hL : 0 ≤ L)
    (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsSolution b σ B X) (x : E d) (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun N : ℕ => euler b σ B x t N N ω) atTop (𝓝 (X x t ω)) := by
  obtain ⟨hXc, -⟩ := hX x ω
  have hc : ContinuousOn (fun s : ℝ => X x s.toNNReal ω) (Set.Icc 0 (t : ℝ)) :=
    (hXc.comp continuous_real_toNNReal).continuousOn
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff_le] at huc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set K := Real.exp (L * t) with hK
  have hK1 : 1 ≤ K := Real.one_le_exp (by positivity)
  set ε := δ / (2 * K) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨η, hη, hηu⟩ := huc ε hε0
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((t : ℝ) / η)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hstep : (t : ℝ) / N ≤ η := by
    rw [div_le_iff₀ hNr]
    have : (t : ℝ) / η < N := lt_of_lt_of_le hN0 (by exact_mod_cast (by omega : N0 ≤ N))
    rw [div_lt_iff₀ hη] at this
    linarith
  have hmod : ∀ r : ℝ, ∀ k : ℕ, k < N → (k : ℝ) * t / N ≤ r → r ≤ (k + 1) * t / N →
      ‖X x r.toNNReal ω - X x (tk t N k) ω‖ ≤ ε := by
    intro r k hk h1 h2
    have hk0 : (0 : ℝ) ≤ k * t / N := by positivity
    have hk1 : (k + 1 : ℝ) * t / N ≤ t := by
      rw [div_le_iff₀ hNr]
      have : (k + 1 : ℝ) ≤ N := by exact_mod_cast hk
      nlinarith [t.2]
    have hτ : X x (tk t N k) ω = X x ((k * (t : ℝ) / N).toNNReal) ω := by
      congr 1; rw [← coe_tk, Real.toNNReal_coe]
    rw [hτ, ← dist_eq_norm]
    apply hηu
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨hk0, by linarith⟩
    · rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      calc r - k * t / N ≤ (k + 1) * t / N - k * t / N := by linarith
        _ = (t : ℝ) / N := by field_simp; ring
        _ ≤ η := hstep
  have herr := euler_error b L hL hb σ B X hX x ω t N hNpos ε hε0.le hmod N le_rfl
  have htN : tk t N N = t := by
    unfold tk; field_simp
  rw [htN] at herr
  have hpow : (1 + L * ((t : ℝ) / N)) ^ N ≤ K := by
    calc (1 + L * ((t : ℝ) / N)) ^ N ≤ (Real.exp (L * ((t : ℝ) / N))) ^ N := by
          apply pow_le_pow_left₀
          · have : (0:ℝ) ≤ L * ((t : ℝ) / N) := by positivity
            linarith
          · linarith [Real.add_one_le_exp (L * ((t : ℝ) / N))]
      _ = K := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
  calc ‖X x t ω - euler b σ B x t N N ω‖ ≤ ε * ((1 + L * ((t : ℝ) / N)) ^ N - 1) := herr
    _ ≤ ε * K := by gcongr; linarith
    _ = δ / 2 := by rw [hε]; field_simp
    _ < δ := by linarith

/-- Adaptedness: `X^x_t` is measurable with respect to the natural past `σ(B_r : r ≤ t)`. -/
theorem solution_adapted (b : E d → E d) (K : ℝ≥0) (hb : LipschitzWith K b)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsSolution b σ B X) (x : E d) (t : ℝ≥0) :
    Measurable[past B t] (X x t) := by
  have hb' : ∀ y z, ‖b y - b z‖ ≤ (K : ℝ) * ‖y - z‖ := fun y z => hb.norm_sub_le y z
  letI : MeasurableSpace Ω := past B t
  refine measurable_of_tendsto_metrizable (f := fun N => euler b σ B x t N N) (g := X x t)
    (fun N => ?_) ?_
  · exact measurable_euler b hb.continuous σ B x t N N le_rfl
  · rw [tendsto_pi_nhds]
    intro ω
    exact euler_tendsto b K K.2 hb' σ B X hX x ω t

end GPhNGIDiffusion.OccupationCLT.AdaptedWork


open MeasureTheory Filter Topology
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT.MK

open GPhNGIDiffusion.OccupationCLT GPhNGIDiffusion.OccupationCLT.AdaptedWork

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Error bound for the Euler scheme in terms of the modulus of continuity of the path. -/
lemma euler_error1 (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d) (x : E d) (ω : Ω) (z : ℝ≥0 → E d)
    (hzc : Continuous z)
    (hze : ∀ t : ℝ≥0, z t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (z s.toNNReal)) + mat σ (B t ω)) (t : ℝ≥0) (N : ℕ) (hN : 0 < N) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hmod : ∀ r : ℝ, ∀ k : ℕ, k < N → (k : ℝ) * t / N ≤ r → r ≤ (k + 1) * t / N →
      ‖z r.toNNReal - z (tk t N k)‖ ≤ ε) :
    ∀ k, k ≤ N → ‖z (tk t N k) - euler b σ B x t N k ω‖ ≤
      ε * ((1 + L * ((t : ℝ) / N)) ^ k - 1) := by
  have hXc := hzc
  have hXe := hze
  have hbc : Continuous b := lip_cont b L hb
  have hgX : Continuous (fun s : ℝ => b (z s.toNNReal)) :=
    hbc.comp (hXc.comp continuous_real_toNNReal)
  set h : ℝ := (t : ℝ) / N with hh
  have hh0 : 0 ≤ h := by positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : tk t N 0 = 0 := by simp [tk]
    have := hXe 0
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at this
    rw [h0, this]
    simp [euler]
  | succ k ih =>
    intro hk
    have hek := ih (by omega)
    set e := z (tk t N k) - euler b σ B x t N k ω with he
    set Y := euler b σ B x t N k ω with hY
    have hτk : ((tk t N k : ℝ≥0) : ℝ) = k * t / N := coe_tk t N k
    have hτk1 : ((tk t N (k + 1) : ℝ≥0) : ℝ) = (k + 1) * t / N := by
      rw [coe_tk]; push_cast; ring
    have hlen : (k + 1 : ℝ) * t / N - k * t / N = h := by rw [hh]; field_simp; ring
    -- increment of X
    have hinc : z (tk t N (k + 1)) - z (tk t N k) =
        (∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b (z r.toNNReal)) +
          mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω) := by
      have key := intervalIntegral.integral_interval_sub_left (μ := volume) (a := 0)
        (b := (k + 1 : ℝ) * t / N) (c := (k : ℝ) * t / N) (hgX.intervalIntegrable _ _)
        (hgX.intervalIntegrable _ _)
      rw [hXe (tk t N (k + 1)), hXe (tk t N k), hτk, hτk1, map_sub, ← key]
      abel
    have hconst : (∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b Y) = h • b Y := by
      rw [intervalIntegral.integral_const, hlen]
    have heq : z (tk t N (k + 1)) - euler b σ B x t N (k + 1) ω =
        e + ∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (z r.toNNReal) - b Y) := by
      rw [intervalIntegral.integral_sub (hgX.intervalIntegrable _ _) intervalIntegrable_const,
        hconst]
      have : z (tk t N (k + 1)) = z (tk t N k) +
          ((∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b (z r.toNNReal)) +
            mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω)) := by rw [← hinc]; abel
      rw [this]
      simp only [euler, he, hY, hh]
      abel
    have hint : ‖∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (z r.toNNReal) - b Y)‖
        ≤ L * (ε + ‖e‖) * |((k + 1 : ℝ) * t / N) - k * t / N| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      have hab : (k : ℝ) * t / N ≤ (k + 1) * t / N := by
        have : (k : ℝ) * t ≤ (k + 1) * t := by nlinarith [t.2]
        exact div_le_div_of_nonneg_right this hNr.le
      rw [Set.uIoc_of_le hab] at hr
      have hm := hmod r k (by omega) hr.1.le hr.2
      calc ‖b (z r.toNNReal) - b Y‖ ≤ L * ‖z r.toNNReal - Y‖ := hb _ _
        _ ≤ L * (ε + ‖e‖) := by
            gcongr
            calc ‖z r.toNNReal - Y‖ = ‖(z r.toNNReal - z (tk t N k)) + e‖ := by
                  rw [he]; abel_nf
              _ ≤ ‖z r.toNNReal - z (tk t N k)‖ + ‖e‖ := norm_add_le _ _
              _ ≤ ε + ‖e‖ := by linarith
    rw [hlen, abs_of_nonneg hh0] at hint
    rw [heq]
    have hpow : (1 : ℝ) ≤ (1 + L * h) ^ k := one_le_pow₀ (by nlinarith)
    calc ‖e + ∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (z r.toNNReal) - b Y)‖
        ≤ ‖e‖ + L * (ε + ‖e‖) * h := (norm_add_le _ _).trans (by linarith)
      _ = (1 + L * h) * ‖e‖ + L * h * ε := by ring
      _ ≤ (1 + L * h) * (ε * ((1 + L * h) ^ k - 1)) + L * h * ε := by
          gcongr
      _ = ε * ((1 + L * h) ^ (k + 1) - 1) := by ring

/-- The Euler scheme converges pathwise to the solution. -/
lemma euler_tendsto1 (b : E d → E d) (L : ℝ) (hL : 0 ≤ L)
    (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d) (x : E d) (ω : Ω) (z : ℝ≥0 → E d)
    (hzc : Continuous z)
    (hze : ∀ t : ℝ≥0, z t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (z s.toNNReal)) + mat σ (B t ω)) (t : ℝ≥0) :
    Tendsto (fun N : ℕ => euler b σ B x t N N ω) atTop (𝓝 (z t)) := by
  have hXc := hzc
  have hc : ContinuousOn (fun s : ℝ => z s.toNNReal) (Set.Icc 0 (t : ℝ)) :=
    (hXc.comp continuous_real_toNNReal).continuousOn
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff_le] at huc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set K := Real.exp (L * t) with hK
  have hK1 : 1 ≤ K := Real.one_le_exp (by positivity)
  set ε := δ / (2 * K) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨η, hη, hηu⟩ := huc ε hε0
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((t : ℝ) / η)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hstep : (t : ℝ) / N ≤ η := by
    rw [div_le_iff₀ hNr]
    have : (t : ℝ) / η < N := lt_of_lt_of_le hN0 (by exact_mod_cast (by omega : N0 ≤ N))
    rw [div_lt_iff₀ hη] at this
    linarith
  have hmod : ∀ r : ℝ, ∀ k : ℕ, k < N → (k : ℝ) * t / N ≤ r → r ≤ (k + 1) * t / N →
      ‖z r.toNNReal - z (tk t N k)‖ ≤ ε := by
    intro r k hk h1 h2
    have hk0 : (0 : ℝ) ≤ k * t / N := by positivity
    have hk1 : (k + 1 : ℝ) * t / N ≤ t := by
      rw [div_le_iff₀ hNr]
      have : (k + 1 : ℝ) ≤ N := by exact_mod_cast hk
      nlinarith [t.2]
    have hτ : z (tk t N k) = z ((k * (t : ℝ) / N).toNNReal) := by
      congr 1; rw [← coe_tk, Real.toNNReal_coe]
    rw [hτ, ← dist_eq_norm]
    apply hηu
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨hk0, by linarith⟩
    · rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      calc r - k * t / N ≤ (k + 1) * t / N - k * t / N := by linarith
        _ = (t : ℝ) / N := by field_simp; ring
        _ ≤ η := hstep
  have herr := euler_error1 b L hL hb σ B x ω z hzc hze t N hNpos ε hε0.le hmod N le_rfl
  have htN : tk t N N = t := by
    unfold tk; field_simp
  rw [htN] at herr
  have hpow : (1 + L * ((t : ℝ) / N)) ^ N ≤ K := by
    calc (1 + L * ((t : ℝ) / N)) ^ N ≤ (Real.exp (L * ((t : ℝ) / N))) ^ N := by
          apply pow_le_pow_left₀
          · have : (0:ℝ) ≤ L * ((t : ℝ) / N) := by positivity
            linarith
          · linarith [Real.add_one_le_exp (L * ((t : ℝ) / N))]
      _ = K := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
  calc ‖z t - euler b σ B x t N N ω‖ ≤ ε * ((1 + L * ((t : ℝ) / N)) ^ N - 1) := herr
    _ ≤ ε * K := by gcongr; linarith
    _ = δ / 2 := by rw [hε]; field_simp
    _ < δ := by linarith


/-! ### The solution map on path space -/

abbrev Path (d : ℕ) := ℝ≥0 → E d

/-- Evaluation process on `E d × Path d`. -/
def evB : ℝ≥0 → E d × Path d → E d := fun t p => p.2 t

lemma measurable_evB (t : ℝ≥0) : Measurable (evB (d := d) t) :=
  (measurable_pi_apply t).comp measurable_snd

lemma measurable_euler_joint (b : E d → E d) (hb : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ≥0) (N : ℕ) : ∀ k, Measurable (fun p : E d × Path d => euler b σ evB p.1 s N k p) := by
  intro k
  induction k with
  | zero =>
    show Measurable (fun p : E d × Path d => p.1 + mat σ (evB 0 p))
    exact measurable_fst.add ((mat σ).continuous.measurable.comp (measurable_evB 0))
  | succ k ih =>
    show Measurable (fun p : E d × Path d => euler b σ evB p.1 s N k p +
      ((s : ℝ) / N) • b (euler b σ evB p.1 s N k p) +
      mat σ (evB (tk s N (k + 1)) p - evB (tk s N k) p))
    exact (ih.add ((continuous_const_smul ((s : ℝ) / N)).measurable.comp
      (hb.measurable.comp ih))).add ((mat σ).continuous.measurable.comp
      ((measurable_evB _).sub (measurable_evB _)))

/-- The solution map `Φ_s(y, w)`: the limit of the Euler schemes driven by the path `w`. -/
noncomputable def Phi (b : E d → E d) (σ : Matrix (Fin d) (Fin d) ℝ) (s : ℝ≥0)
    (p : E d × Path d) : E d :=
  limUnder atTop (fun N : ℕ => euler b σ evB p.1 s N N p)

lemma measurable_Phi (b : E d → E d) (hb : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ≥0) : Measurable (Phi b σ s) :=
  (StronglyMeasurable.limUnder (l := atTop) (fun N =>
    (measurable_euler_joint b hb σ s N N).stronglyMeasurable)).measurable

lemma Phi_eq (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (y : E d) (w : Path d) (z : ℝ≥0 → E d) (hzc : Continuous z)
    (hze : ∀ t : ℝ≥0, z t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (z s.toNNReal)) + mat σ (w t))
    (s : ℝ≥0) : Phi b σ s (y, w) = z s :=
  (euler_tendsto1 b L hL hb σ evB y (y, w) z hzc hze s).limUnder_eq

end GPhNGIDiffusion.OccupationCLT.MK


open MeasureTheory Filter Topology
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT.MK

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma g_lip (M : Model d) : ∀ y z, ‖M.g y - M.g z‖ ≤ M.Cop * ‖y - z‖ := by
  intro y z
  have h := (drift_lipschitz M).1.norm_sub_le y z
  have hc : ((M.Cop.toNNReal : ℝ≥0) : ℝ) = M.Cop := Real.coe_toNNReal _ (by
    unfold Model.Cop; positivity)
  rw [hc] at h; exact h

lemma Cop_nonneg' (M : Model d) : 0 ≤ M.Cop := by unfold Model.Cop; positivity

/-- The path of `B` at `ω`. -/
def pathOf (B : ℝ≥0 → Ω → E d) (ω : Ω) : Path d := fun r => B r ω

/-- The shifted increment path `r ↦ B_{t+r} − B_t`. -/
def shiftPath (B : ℝ≥0 → Ω → E d) (t : ℝ≥0) (ω : Ω) : Path d := fun r => B (t + r) ω - B t ω

lemma Phi_flow (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (y : E d) (s : ℝ≥0) (ω : Ω) :
    Phi M.g M.σ s (y, pathOf B ω) = X y s ω :=
  Phi_eq M.g M.Cop (Cop_nonneg' M) (g_lip M) M.σ y (pathOf B ω) (fun r => X y r ω)
    (hsol y ω).1 (fun t => (hsol y ω).2 t) s

lemma shift_eq (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (x : E d) (t : ℝ≥0) (ω : Ω) (r : ℝ≥0) :
    X x (t + r) ω = X x t ω + (∫ u in (0 : ℝ)..(r : ℝ), M.g (X x (t + u.toNNReal) ω)) +
      mat M.σ (shiftPath B t ω r) := by
  obtain ⟨hc, he⟩ := hsol x ω
  have hgX : Continuous (fun u : ℝ => M.g (X x u.toNNReal ω)) :=
    (AdaptedWork.lip_cont M.g M.Cop (g_lip M)).comp (hc.comp continuous_real_toNNReal)
  have key := intervalIntegral.integral_interval_sub_left (μ := volume) (a := 0)
    (b := ((t + r : ℝ≥0) : ℝ)) (c := (t : ℝ)) (hgX.intervalIntegrable _ _)
    (hgX.intervalIntegrable _ _)
  have hcv : (∫ u in (0 : ℝ)..(r : ℝ), M.g (X x (t + u.toNNReal) ω)) =
      ∫ u in (t : ℝ)..((t + r : ℝ≥0) : ℝ), M.g (X x u.toNNReal ω) := by
    have h1 : (∫ u in (0 : ℝ)..(r : ℝ), M.g (X x (t + u.toNNReal) ω)) =
        ∫ u in (0 : ℝ)..(r : ℝ), M.g (X x ((t : ℝ) + u).toNNReal ω) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hu0 : 0 ≤ u := by
        rw [Set.uIcc_of_le (NNReal.coe_nonneg r)] at hu; exact hu.1
      congr 2
      show t + u.toNNReal = ((t : ℝ) + u).toNNReal
      apply NNReal.coe_injective
      rw [NNReal.coe_add, Real.coe_toNNReal _ hu0]
      exact (Real.coe_toNNReal _ (add_nonneg (NNReal.coe_nonneg t) hu0)).symm
    rw [h1, intervalIntegral.integral_comp_add_left (fun u => M.g (X x u.toNNReal ω)) (t : ℝ)]
    simp
  rw [hcv, he (t + r), he t, shiftPath, map_sub, ← key]
  abel

lemma Phi_shift (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (x : E d) (t s : ℝ≥0) (ω : Ω) :
    Phi M.g M.σ s (X x t ω, shiftPath B t ω) = X x (t + s) ω := by
  refine Phi_eq M.g M.Cop (Cop_nonneg' M) (g_lip M) M.σ (X x t ω) (shiftPath B t ω)
    (fun r => X x (t + r) ω) ?_ (fun r => shift_eq M B X hsol x t ω r) s
  exact (hsol x ω).1.comp (continuous_const.add continuous_id)

end GPhNGIDiffusion.OccupationCLT.MK


open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.MN

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

/-- Picard iterates for `u t = y + ∫₀ᵗ b(u s + F s) ds`. -/
noncomputable def pic (b : E d → E d) (F : ℝ → E d) (y : E d) : ℕ → ℝ → E d
  | 0 => fun _ => y
  | k + 1 => fun t => y + ∫ s in (0:ℝ)..t, b (pic b F y k s + F s)

lemma pic_cont (b : E d → E d) (hb : Continuous b) (F : ℝ → E d) (hF : Continuous F) (y : E d) :
    ∀ k, Continuous (pic b F y k) := by
  intro k
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact continuous_const.add (intervalIntegral.continuous_primitive
      (fun a c => (hb.comp (ih.add hF)).intervalIntegrable a c) 0)

lemma pic_diff (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖)
    (F : ℝ → E d) (hF : Continuous F) (y : E d) (n M₀ : ℝ)
    (hM : ∀ s ∈ Icc 0 n, ‖b (y + F s)‖ ≤ M₀) :
    ∀ k : ℕ, ∀ t ∈ Icc 0 n,
      ‖pic b F y (k + 1) t - pic b F y k t‖ ≤ M₀ * L ^ k * t ^ (k + 1) / (k + 1).factorial := by
  have hb : Continuous b := (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun u v => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]; exact hbL u v).continuous
  have hpc := pic_cont b hb F hF y
  intro k
  induction k with
  | zero =>
    intro t ht
    simp only [pic, add_sub_cancel_left, pow_zero, mul_one, zero_add, pow_one,
      Nat.factorial_one, Nat.cast_one, div_one]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun s => b (y + F s)) (C := M₀) (fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact hM s ⟨hs.1.le, hs.2.trans ht.2⟩)
    rwa [sub_zero, abs_of_nonneg ht.1] at this
  | succ k ih =>
    intro t ht
    have e : pic b F y (k + 1 + 1) t - pic b F y (k + 1) t =
        ∫ s in (0:ℝ)..t, (b (pic b F y (k + 1) s + F s) - b (pic b F y k s + F s)) := by
      have i1 : IntervalIntegrable (fun s => b (pic b F y (k + 1) s + F s)) volume 0 t :=
        (hb.comp ((hpc (k + 1)).add hF)).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun s => b (pic b F y k s + F s)) volume 0 t :=
        (hb.comp ((hpc k).add hF)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub i1 i2]
      show (y + ∫ s in (0:ℝ)..t, b (pic b F y (k + 1) s + F s)) -
        (y + ∫ s in (0:ℝ)..t, b (pic b F y k s + F s)) = _
      abel
    rw [e]
    have hbound : ∀ s ∈ Ioc (0:ℝ) t,
        ‖b (pic b F y (k + 1) s + F s) - b (pic b F y k s + F s)‖ ≤
          L * (M₀ * L ^ k * s ^ (k + 1) / (k + 1).factorial) := by
      intro s hs
      refine (hbL _ _).trans ?_
      rw [add_sub_add_right_eq_sub]
      exact mul_le_mul_of_nonneg_left (ih s ⟨hs.1.le, hs.2.trans ht.2⟩) hL
    have hgi : IntervalIntegrable
        (fun s : ℝ => L * (M₀ * L ^ k * s ^ (k + 1) / (k + 1).factorial)) volume 0 t :=
      (continuous_const.mul ((continuous_const.mul (continuous_pow (k + 1))).div_const
        _)).intervalIntegrable 0 t
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht.1
      (Eventually.of_forall fun s hs => hbound s hs) hgi
    refine h1.trans (le_of_eq ?_)
    have e2 : ∫ s in (0:ℝ)..t, L * (M₀ * L ^ k * s ^ (k + 1) / (k + 1).factorial) =
        L * M₀ * L ^ k / (k + 1).factorial * ∫ s in (0:ℝ)..t, s ^ (k + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext s; ring
    rw [e2, integral_pow]
    have hf : ((k + 1 + 1).factorial : ℝ) = (k + 2) * (k + 1).factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hf]
    have : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring

/-- Existence of a global solution of `u t = y + ∫₀ᵗ b(u s + F s) ds` on `[0, ∞)`. -/
lemma exists_fixed (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖)
    (F : ℝ → E d) (hF : Continuous F) (y : E d) :
    ∃ u : ℝ → E d, (∀ n : ℝ, ContinuousOn u (Icc 0 n)) ∧
      ∀ t : ℝ, 0 ≤ t → u t = y + ∫ s in (0:ℝ)..t, b (u s + F s) := by
  have hb : Continuous b := (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun u v => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]; exact hbL u v).continuous
  have hpc := pic_cont b hb F hF y
  -- uniform bounds on `[0, n]`
  have key : ∀ n : ℝ, 0 ≤ n → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ t ∈ Icc 0 n, ∃ v : E d, Tendsto (fun k => pic b F y k t) atTop (𝓝 v) ∧
        ∀ k, dist (pic b F y k t) v ≤ δ k := by
    intro n hn
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0:ℝ)) (b := n)).exists_bound_of_continuousOn
      ((hb.comp (continuous_const.add hF)).continuousOn)
    set M₀ := max M₁ 0 with hM₀
    have hM : ∀ s ∈ Icc 0 n, ‖b (y + F s)‖ ≤ M₀ := fun s hs => (hM₁ s hs).trans (le_max_left _ _)
    have hM0 : 0 ≤ M₀ := le_max_right _ _
    set D : ℕ → ℝ := fun k => M₀ * n * ((L * n) ^ k / k.factorial) with hD
    have hDs : Summable D := (Real.summable_pow_div_factorial (L * n)).mul_left (M₀ * n)
    have hstep : ∀ t ∈ Icc 0 n, ∀ k, dist (pic b F y k t) (pic b F y (k + 1) t) ≤ D k := by
      intro t ht k
      rw [dist_comm, dist_eq_norm]
      refine (pic_diff b L hL hbL F hF y n M₀ hM k t ht).trans ?_
      simp only [hD]
      have h1 : t ^ (k + 1) ≤ n ^ (k + 1) := pow_le_pow_left₀ ht.1 ht.2 _
      have h2 : (k.factorial : ℝ) ≤ (k + 1).factorial := by exact_mod_cast Nat.factorial_le (by omega)
      have h3 : (0:ℝ) < k.factorial := by positivity
      rw [mul_pow, div_le_iff₀ (by positivity)]
      calc M₀ * L ^ k * t ^ (k + 1) ≤ M₀ * L ^ k * n ^ (k + 1) := by
            apply mul_le_mul_of_nonneg_left h1; positivity
        _ = M₀ * n * (L ^ k * n ^ k / k.factorial) * k.factorial := by
            field_simp; ring
        _ ≤ M₀ * n * (L ^ k * n ^ k / k.factorial) * (k + 1).factorial := by
            apply mul_le_mul_of_nonneg_left h2; positivity
    refine ⟨fun k => ∑' m, D (k + m), ?_, fun t ht => ?_⟩
    · have := tendsto_sum_nat_add D
      simpa only [add_comm] using this
    · have hc : CauchySeq (fun k => pic b F y k t) := cauchySeq_of_dist_le_of_summable D (hstep t ht) hDs
      obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨v, hv, fun k => dist_le_tsum_of_dist_le_of_tendsto D (hstep t ht) hDs hv k⟩
  -- the limit
  have hlim : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => pic b F y k t) atTop
      (𝓝 (limUnder atTop (fun k => pic b F y k t))) := by
    intro t ht
    obtain ⟨δ, -, hδ⟩ := key t ht
    obtain ⟨v, hv, -⟩ := hδ t ⟨ht, le_rfl⟩
    exact tendsto_nhds_limUnder ⟨v, hv⟩
  set u : ℝ → E d := fun t => limUnder atTop (fun k => pic b F y k t) with hu
  have hunif : ∀ n : ℝ, 0 ≤ n → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ t ∈ Icc 0 n, ∀ k, dist (pic b F y k t) (u t) ≤ δ k := by
    intro n hn
    obtain ⟨δ, hδ0, hδ⟩ := key n hn
    refine ⟨δ, hδ0, fun t ht k => ?_⟩
    obtain ⟨v, hv, hvk⟩ := hδ t ht
    have : u t = v := tendsto_nhds_unique (hlim t ht.1) hv
    rw [this]; exact hvk k
  have hcont : ∀ n : ℝ, ContinuousOn u (Icc 0 n) := by
    intro n
    rcases lt_or_ge n 0 with hn | hn
    · rw [Icc_eq_empty (by linarith)]; exact continuousOn_empty _
    obtain ⟨δ, hδ0, hδ⟩ := hunif n hn
    have hU : TendstoUniformlyOn (fun k => pic b F y k) u atTop (Icc 0 n) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [(tendsto_order.1 hδ0).2 ε hε] with k hk t ht
      rw [dist_comm]; exact lt_of_le_of_lt (hδ t ht k) hk
    exact hU.continuousOn (Frequently.of_forall fun k => (hpc k).continuousOn)
  refine ⟨u, hcont, fun t ht => ?_⟩
  obtain ⟨δ, hδ0, hδ⟩ := hunif t ht
  have hA : Tendsto (fun k => pic b F y (k + 1) t) atTop (𝓝 (u t)) :=
    (hlim t ht).comp (tendsto_add_atTop_nat 1)
  have hint_u : IntervalIntegrable (fun s => b (u s + F s)) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact hb.comp_continuousOn ((hcont t).add hF.continuousOn)
  have hB : Tendsto (fun k => pic b F y (k + 1) t) atTop
      (𝓝 (y + ∫ s in (0:ℝ)..t, b (u s + F s))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ k, ‖pic b F y (k + 1) t - (y + ∫ s in (0:ℝ)..t, b (u s + F s))‖ ≤
        L * δ k * t := by
      intro k
      have e : pic b F y (k + 1) t - (y + ∫ s in (0:ℝ)..t, b (u s + F s)) =
          ∫ s in (0:ℝ)..t, (b (pic b F y k s + F s) - b (u s + F s)) := by
        have i1 : IntervalIntegrable (fun s => b (pic b F y k s + F s)) volume 0 t :=
          (hb.comp ((hpc k).add hF)).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub i1 hint_u]
        show (y + ∫ s in (0:ℝ)..t, b (pic b F y k s + F s)) - _ = _
        abel
      rw [e]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (f := fun s => b (pic b F y k s + F s) - b (u s + F s)) (C := L * δ k) (fun s hs => by
          rw [uIoc_of_le ht] at hs
          refine (hbL _ _).trans ?_
          rw [add_sub_add_right_eq_sub, ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (hδ s ⟨hs.1.le, hs.2⟩ k) hL)
      rwa [sub_zero, abs_of_nonneg ht] at this
    refine squeeze_zero (fun k => norm_nonneg _) hle ?_
    have := (hδ0.const_mul L).mul_const t
    simpa using this
  exact tendsto_nhds_unique hA hB

/-- Global existence of a continuous solution of `z t = y + ∫₀ᵗ b(z s) ds + σ w t` for every
continuous driving path `w`. -/
theorem exists_sol (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (w : ℝ≥0 → E d) (hw : Continuous w) (y : E d) :
    ∃ z : ℝ≥0 → E d, Continuous z ∧
      ∀ t : ℝ≥0, z t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (z s.toNNReal)) + mat σ (w t) := by
  set F : ℝ → E d := fun s => mat σ (w s.toNNReal) with hF
  have hFc : Continuous F := (mat σ).continuous.comp (hw.comp continuous_real_toNNReal)
  obtain ⟨u, hu, hue⟩ := exists_fixed b L hL hbL F hFc y
  refine ⟨fun t => u t + mat σ (w t), ?_, fun t => ?_⟩
  · refine Continuous.add ?_ ((mat σ).continuous.comp hw)
    rw [continuous_iff_continuousAt]
    intro t₀
    have h1 : ContinuousOn (fun t : ℝ≥0 => u t) (Iic (t₀ + 1)) := by
      refine (hu ((t₀ : ℝ) + 1)).comp NNReal.continuous_coe.continuousOn ?_
      intro t ht
      exact ⟨t.2, by have : t ≤ t₀ + 1 := ht; exact_mod_cast this⟩
    exact h1.continuousAt (Iic_mem_nhds (lt_add_one t₀))
  · simp only
    rw [hue t t.2]
    congr 2
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    have hs0 : 0 ≤ s := by rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs; exact hs.1
    simp only [hF, Real.coe_toNNReal _ hs0]

end GPhNGIDiffusion.OccupationCLT.MN


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.IM4

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Integral Grönwall. -/
lemma gronwall_int {u α : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hu : Continuous u)
    (hα : MonotoneOn α (Set.Ici 0))
    (h : ∀ t, 0 ≤ t → u t ≤ α t + L * ∫ s in (0:ℝ)..t, u s)
    (T : ℝ) (hT : 0 ≤ T) : u T ≤ α T * Real.exp (L * T) := by
  set f : ℝ → ℝ := fun t => α T + L * ∫ s in (0:ℝ)..t, u s with hf
  have hderiv : ∀ t, HasDerivAt f (L * u t) t := by
    intro t
    have := intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 t)
      (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt
    exact (this.const_mul L).const_add _
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := fun t => L * u t)
    (δ := α T) (K := L) (ε := 0) (a := 0) (b := T) hfc.continuousOn
    (fun x _ r hr => (hderiv x).hasDerivWithinAt.liminf_right_slope_le hr)
    (by simp [hf]) (by
      intro x hx
      have h1 := h x hx.1
      have h2 : α x ≤ α T := hα hx.1 hT hx.2.le
      simp only [hf, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left (show u x ≤ α T + L * ∫ s in (0:ℝ)..x, u s by linarith) hL])
    T ⟨hT, le_rfl⟩
  rw [sub_zero, gronwallBound_ε0] at key
  have := h T hT
  simp only [hf] at key
  linarith

lemma Cop_nonneg (M : Model d) : 0 ≤ M.Cop := by unfold Model.Cop; positivity

/-- The solution flow is Lipschitz in the initial condition: `|X^x_t − X^y_t| ≤ |x−y| e^{C_op t}`. -/
lemma flow_lip (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (x y : E d) (ω : Ω) (T : ℝ) (hT : 0 ≤ T) :
    ‖X x T.toNNReal ω - X y T.toNNReal ω‖ ≤ ‖x - y‖ * Real.exp (M.Cop * T) := by
  have hlip := (drift_lipschitz M).1
  have hL := Cop_nonneg M
  set u : ℝ → ℝ := fun s => ‖X x s.toNNReal ω - X y s.toNNReal ω‖ with hu
  have hcx : Continuous fun s : ℝ => X x s.toNNReal ω := (hsol x ω).1.comp continuous_real_toNNReal
  have hcy : Continuous fun s : ℝ => X y s.toNNReal ω := (hsol y ω).1.comp continuous_real_toNNReal
  have huc : Continuous u := continuous_norm.comp (hcx.sub hcy)
  have hgc : Continuous M.g := hlip.continuous
  refine gronwall_int (α := fun _ => ‖x - y‖) hL huc (fun _ _ _ _ _ => le_rfl) ?_ T hT
  intro s hs
  have hsx := (hsol x ω).2 s.toNNReal
  have hsy := (hsol y ω).2 s.toNNReal
  rw [Real.coe_toNNReal s hs] at hsx hsy
  have hix : IntervalIntegrable (fun r : ℝ => M.g (X x r.toNNReal ω)) volume 0 s :=
    (hgc.comp hcx).intervalIntegrable _ _
  have hiy : IntervalIntegrable (fun r : ℝ => M.g (X y r.toNNReal ω)) volume 0 s :=
    (hgc.comp hcy).intervalIntegrable _ _
  have hdiff : X x s.toNNReal ω - X y s.toNNReal ω = (x - y) +
      ∫ r in (0 : ℝ)..s, (M.g (X x r.toNNReal ω) - M.g (X y r.toNNReal ω)) := by
    rw [hsx, hsy, intervalIntegral.integral_sub hix hiy]; abel
  have hbound : ‖∫ r in (0 : ℝ)..s, (M.g (X x r.toNNReal ω) - M.g (X y r.toNNReal ω))‖ ≤
      M.Cop * ∫ r in (0 : ℝ)..s, u r := by
    refine (intervalIntegral.norm_integral_le_integral_norm hs).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs
      ((continuous_norm.comp ((hgc.comp hcx).sub (hgc.comp hcy))).intervalIntegrable _ _)
      ((continuous_const.mul huc).intervalIntegrable _ _) fun r _ => ?_
    have := hlip.norm_sub_le (X x r.toNNReal ω) (X y r.toNNReal ω)
    rwa [Real.coe_toNNReal _ hL] at this
  show u s ≤ ‖x - y‖ + M.Cop * ∫ r in (0 : ℝ)..s, u r
  simp only [hu]
  rw [hdiff]
  exact (norm_add_le _ _).trans (by linarith)

lemma flow_cont (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (t : ℝ≥0) (ω : Ω) : Continuous fun x => X x t ω := by
  have h : ∀ x y, dist (X x t ω) (X y t ω) ≤ (Real.exp (M.Cop * t)).toNNReal * dist x y := by
    intro x y
    have := flow_lip M B X hsol x y ω t t.2
    rw [Real.toNNReal_coe] at this
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le]
    linarith
  exact (LipschitzWith.of_dist_le_mul h).continuous

lemma joint_meas (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (hXm : ∀ x s, Measurable (X x s)) (t : ℝ≥0) :
    Measurable (fun p : E d × Ω => X p.1 t p.2) := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun x ω => X x t ω)
    (fun ω => flow_cont M B X hsol t ω) (fun x => hXm x t)
  exact h

/-- Function-level invariance: `∫ E h(X^y_t) μ(dy) = ∫ h dμ` for measurable `h ≥ 0`. -/
lemma invariant_lintegral (P : Measure Ω) [IsProbabilityMeasure P] (X : E d → ℝ≥0 → Ω → E d)
    (t : ℝ≥0) (hjoint : Measurable (fun p : E d × Ω => X p.1 t p.2))
    (μ : Measure (E d)) (hμ : IsInvariant P X μ) (h : E d → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ y, ∫⁻ ω, h (X y t ω) ∂P ∂μ = ∫⁻ y, h y ∂μ := by
  have hXm : ∀ y, Measurable (X y t) := fun y => hjoint.comp measurable_prodMk_left
  set κ : E d → Measure (E d) := fun y => P.map (X y t) with hκdef
  have hκ : Measurable κ := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hS : MeasurableSet {p : E d × Ω | X p.1 t p.2 ∈ A} := hjoint hA
    have h1 : Measurable fun y => P (Prod.mk y ⁻¹' {p : E d × Ω | X p.1 t p.2 ∈ A}) :=
      measurable_measure_prodMk_left hS
    have h2 : (fun y => κ y A) = fun y => P (Prod.mk y ⁻¹' {p : E d × Ω | X p.1 t p.2 ∈ A}) := by
      funext y
      simp only [hκdef]
      rw [Measure.map_apply (hXm y) hA]
      rfl
    rw [h2]; exact h1
  have hbind : μ.bind κ = μ := by
    ext A hA
    rw [Measure.bind_apply hA hκ.aemeasurable]
    simp only [hκdef]
    simp_rw [Measure.map_apply (hXm _) hA]
    exact hμ t A hA
  calc ∫⁻ y, ∫⁻ ω, h (X y t ω) ∂P ∂μ = ∫⁻ y, ∫⁻ z, h z ∂(κ y) ∂μ := by
        refine lintegral_congr fun y => ?_
        simp only [hκdef]
        rw [lintegral_map hh (hXm y)]
    _ = ∫⁻ z, h z ∂(μ.bind κ) := (Measure.lintegral_bind hκ.aemeasurable hh.aemeasurable).symm
    _ = ∫⁻ y, h y ∂μ := by rw [hbind]

end GPhNGIDiffusion.OccupationCLT.IM4


open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.MN

open GPhNGIDiffusion.OccupationCLT GPhNGIDiffusion.OccupationCLT.AdaptedWork
  GPhNGIDiffusion.OccupationCLT.MK

variable {d : ℕ}

/-- The Euler scheme up to time `T` only sees the path on `[0, T]`. -/
lemma euler_local (b : E d → E d) (σ : Matrix (Fin d) (Fin d) ℝ) (y : E d) (T : ℝ≥0) (N : ℕ)
    (p q : Path d) (h : ∀ t ≤ T, p t = q t) :
    ∀ k ≤ N, euler b σ evB y T N k (y, p) = euler b σ evB y T N k (y, q) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [euler, evB]
    rw [h 0 (by positivity)]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    simp only [euler, evB] at ih' ⊢
    rw [ih', h _ (tk_le T N (k + 1) hk), h _ (tk_le T N k (by omega))]

lemma Phi_local (b : E d → E d) (σ : Matrix (Fin d) (Fin d) ℝ) (y : E d) (T : ℝ≥0)
    (p q : Path d) (h : ∀ t ≤ T, p t = q t) : Phi b σ T (y, p) = Phi b σ T (y, q) := by
  unfold Phi
  congr 1
  funext N
  exact euler_local b σ y T N p q h N le_rfl

/-- For a continuous driving path, `Phi` is the solution map. -/
lemma Phi_spec (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (p : Path d) (hp : Continuous p) (y : E d) :
    ∃ z : ℝ≥0 → E d, Continuous z ∧
      (∀ t : ℝ≥0, z t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (z s.toNNReal)) + mat σ (p t)) ∧
      ∀ s, Phi b σ s (y, p) = z s := by
  obtain ⟨z, hz, hze⟩ := exists_sol b L hL hbL σ p hp y
  exact ⟨z, hz, hze, fun s => Phi_eq b L hL hbL σ y p z hz hze s⟩

/-- Grönwall perturbation estimate for two driving paths. -/
lemma pert (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (p q : Path d) (y : E d) (S : ℝ)
    (z₁ z₂ : ℝ≥0 → E d) (hz₁ : Continuous z₁) (hz₂ : Continuous z₂)
    (he₁ : ∀ t : ℝ≥0, z₁ t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (z₁ s.toNNReal)) + mat σ (p t))
    (he₂ : ∀ t : ℝ≥0, z₂ t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (z₂ s.toNNReal)) + mat σ (q t))
    (hS : ∀ t, ‖p t - q t‖ ≤ S) (T : ℝ≥0) :
    ‖z₁ T - z₂ T - mat σ (p T - q T)‖ ≤ L * T * (‖mat σ‖ * S * Real.exp (L * T)) := by
  have hb : Continuous b := (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun u v => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]; exact hbL u v).continuous
  have hS0 : 0 ≤ S := le_trans (norm_nonneg _) (hS 0)
  set u : ℝ → ℝ := fun s => ‖z₁ s.toNNReal - z₂ s.toNNReal‖ with hu
  have hc₁ : Continuous fun s : ℝ => z₁ s.toNNReal := hz₁.comp continuous_real_toNNReal
  have hc₂ : Continuous fun s : ℝ => z₂ s.toNNReal := hz₂.comp continuous_real_toNNReal
  have huc : Continuous u := continuous_norm.comp (hc₁.sub hc₂)
  have hdiff : ∀ s : ℝ, 0 ≤ s → z₁ s.toNNReal - z₂ s.toNNReal - mat σ (p s.toNNReal - q s.toNNReal) =
      ∫ r in (0 : ℝ)..s, (b (z₁ r.toNNReal) - b (z₂ r.toNNReal)) := by
    intro s hs
    have h1 := he₁ s.toNNReal
    have h2 := he₂ s.toNNReal
    rw [Real.coe_toNNReal s hs] at h1 h2
    have i1 : IntervalIntegrable (fun r : ℝ => b (z₁ r.toNNReal)) volume 0 s :=
      (hb.comp hc₁).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun r : ℝ => b (z₂ r.toNNReal)) volume 0 s :=
      (hb.comp hc₂).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i1 i2, map_sub]
    rw [h1, h2]
    abel
  have hint : ∀ s : ℝ, 0 ≤ s → ‖∫ r in (0 : ℝ)..s, (b (z₁ r.toNNReal) - b (z₂ r.toNNReal))‖ ≤
      L * ∫ r in (0 : ℝ)..s, u r := by
    intro s hs
    refine (intervalIntegral.norm_integral_le_integral_norm hs).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hs
      ((continuous_norm.comp ((hb.comp hc₁).sub (hb.comp hc₂))).intervalIntegrable _ _)
      ((continuous_const.mul huc).intervalIntegrable _ _) fun r _ => hbL _ _
  have hσ : ∀ t : ℝ≥0, ‖mat σ (p t - q t)‖ ≤ ‖mat σ‖ * S := fun t =>
    ((mat σ).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hS t) (norm_nonneg _))
  have hgr : ∀ s : ℝ, 0 ≤ s → u s ≤ ‖mat σ‖ * S * Real.exp (L * s) := by
    intro s hs
    refine IM4.gronwall_int (α := fun _ => ‖mat σ‖ * S) hL huc (fun _ _ _ _ _ => le_rfl) ?_ s hs
    intro r hr
    have e : z₁ r.toNNReal - z₂ r.toNNReal = mat σ (p r.toNNReal - q r.toNNReal) +
        ∫ v in (0 : ℝ)..r, (b (z₁ v.toNNReal) - b (z₂ v.toNNReal)) := by
      rw [← hdiff r hr]; abel
    show ‖z₁ r.toNNReal - z₂ r.toNNReal‖ ≤ _
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (hσ _) (hint r hr))
  have hT := hdiff T T.2
  rw [Real.toNNReal_coe] at hT
  rw [hT]
  refine (hint T T.2).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL
  have hmono : ∀ r ∈ Icc (0:ℝ) T, u r ≤ ‖mat σ‖ * S * Real.exp (L * T) := by
    intro r hr
    refine (hgr r hr.1).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr.2 hL)
  calc ∫ r in (0:ℝ)..T, u r ≤ ∫ r in (0:ℝ)..T, ‖mat σ‖ * S * Real.exp (L * T) :=
        intervalIntegral.integral_mono_on T.2 (huc.intervalIntegrable _ _)
          intervalIntegrable_const hmono
    _ = T * (‖mat σ‖ * S * Real.exp (L * T)) := by simp; ring

/-- A Lipschitz perturbation of a linear isomorphism is a bi-Lipschitz bijection. -/
lemma bilip (A : E d ≃L[ℝ] E d) (ψ : E d → E d) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ε * ‖(A.symm : E d →L[ℝ] E d)‖ ≤ 1 / 2)
    (hψ : ∀ z z', ‖ψ z - ψ z' - A (z - z')‖ ≤ ε * ‖z - z'‖) :
    (∀ z z', ‖ψ z - ψ z'‖ ≤ (‖(A : E d →L[ℝ] E d)‖ + ε) * ‖z - z'‖) ∧
    (∀ z z', ‖z - z'‖ ≤ 2 * ‖(A.symm : E d →L[ℝ] E d)‖ * ‖ψ z - ψ z'‖) ∧
    Function.Surjective ψ := by
  set κ := ‖(A.symm : E d →L[ℝ] E d)‖ with hκ
  have hκ0 : 0 ≤ κ := norm_nonneg _
  refine ⟨fun z z' => ?_, fun z z' => ?_, fun y => ?_⟩
  · have h1 : ‖A (z - z')‖ ≤ ‖(A : E d →L[ℝ] E d)‖ * ‖z - z'‖ :=
      (A : E d →L[ℝ] E d).le_opNorm _
    calc ‖ψ z - ψ z'‖ = ‖(ψ z - ψ z' - A (z - z')) + A (z - z')‖ := by abel_nf
      _ ≤ ε * ‖z - z'‖ + ‖(A : E d →L[ℝ] E d)‖ * ‖z - z'‖ :=
          (norm_add_le _ _).trans (add_le_add (hψ z z') h1)
      _ = (‖(A : E d →L[ℝ] E d)‖ + ε) * ‖z - z'‖ := by ring
  · have h1 : ‖z - z'‖ ≤ κ * ‖A (z - z')‖ := by
      have := (A.symm : E d →L[ℝ] E d).le_opNorm (A (z - z'))
      simpa using this
    have h2 : ‖A (z - z')‖ ≤ ‖ψ z - ψ z'‖ + ε * ‖z - z'‖ := by
      have : A (z - z') = (ψ z - ψ z') - (ψ z - ψ z' - A (z - z')) := by abel
      rw [this]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (hψ z z'))
    have h3 : ‖z - z'‖ ≤ κ * ‖ψ z - ψ z'‖ + 1 / 2 * ‖z - z'‖ := by
      calc ‖z - z'‖ ≤ κ * (‖ψ z - ψ z'‖ + ε * ‖z - z'‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hκ0)
        _ = κ * ‖ψ z - ψ z'‖ + ε * κ * ‖z - z'‖ := by ring
        _ ≤ κ * ‖ψ z - ψ z'‖ + 1 / 2 * ‖z - z'‖ := by
            gcongr
    linarith
  · -- contraction `Φ z = z − A⁻¹ (ψ z − y)`
    set Φ : E d → E d := fun z => z - A.symm (ψ z - y) with hΦ
    have hcon : ContractingWith (1 / 2 : ℝ≥0) Φ := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      have e : Φ z - Φ z' = -(A.symm (ψ z - ψ z' - A (z - z'))) := by
        simp only [hΦ, map_sub, ContinuousLinearEquiv.symm_apply_apply]; abel
      rw [e, norm_neg]
      calc ‖A.symm (ψ z - ψ z' - A (z - z'))‖ ≤ κ * ‖ψ z - ψ z' - A (z - z')‖ :=
            (A.symm : E d →L[ℝ] E d).le_opNorm _
        _ ≤ κ * (ε * ‖z - z'‖) := mul_le_mul_of_nonneg_left (hψ z z') hκ0
        _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖z - z'‖ := by
            push_cast
            nlinarith [norm_nonneg (z - z')]
    have hfix := ContractingWith.fixedPoint_isFixedPt (f := Φ) hcon
    set z₀ := ContractingWith.fixedPoint Φ hcon
    refine ⟨z₀, ?_⟩
    have : A.symm (ψ z₀ - y) = 0 := by
      have h := hfix
      unfold Function.IsFixedPt at h
      simp only [hΦ] at h
      have := congrArg (fun v => z₀ - v) h
      simpa using this
    have := congrArg A this
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero] at this
    exact sub_eq_zero.1 this

/-- Lipschitz maps of `ℝᵈ` scale Lebesgue measure by at most `K^d`. -/
lemma vol_image_le (f : E d → E d) (K : ℝ≥0) (hf : LipschitzWith K f) (s : Set (E d)) :
    volume (f '' s) ≤ (K : ℝ≥0∞) ^ d * volume s := by
  have h := Measure.isAddLeftInvariant_eq_smul (volume : Measure (E d)) (μH[(d : ℝ)])
  have hH := hf.hausdorffMeasure_image_le (d := (d : ℝ)) (Nat.cast_nonneg d) s
  rw [ENNReal.rpow_natCast] at hH
  rw [h]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  calc _ ≤ ((volume.addHaarScalarFactor μH[(d : ℝ)] : ℝ≥0) : ℝ≥0∞) *
        ((K : ℝ≥0∞) ^ d * μH[(d : ℝ)] s) := by gcongr
    _ = _ := by ring

open Matrix in
/-- Uniform ellipticity makes `σ` invertible. -/
lemma sigma_equiv (M : Model d) : ∃ A : E d ≃L[ℝ] E d, ∀ v, A v = mat M.σ v := by
  obtain ⟨c, hc, hell⟩ := M.elliptic
  have hinj : Function.Injective (M.σᵀ).mulVec := by
    intro ξ η h
    have h0 : (M.σᵀ).mulVec (ξ - η) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    have := hell (ξ - η)
    have e : (ξ - η) ⬝ᵥ ((M.σ * M.σᵀ) *ᵥ (ξ - η)) =
        ((M.σᵀ) *ᵥ (ξ - η)) ⬝ᵥ ((M.σᵀ) *ᵥ (ξ - η)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [e, h0, dotProduct_zero] at this
    have hpos : 0 ≤ (ξ - η) ⬝ᵥ (ξ - η) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hz : (ξ - η) ⬝ᵥ (ξ - η) = 0 := by nlinarith
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 hz)
  have hu : IsUnit M.σ := (Matrix.isUnit_transpose M.σ).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  have h1 : M.σ * M.σ⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  have h2 : M.σ⁻¹ * M.σ = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  refine ⟨ContinuousLinearEquiv.equivOfInverse (mat M.σ) (mat M.σ⁻¹) (fun v => ?_)
    (fun v => ?_), fun v => rfl⟩
  · have := congrArg (fun A => (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) v) h2
    simpa [map_mul] using this
  · have := congrArg (fun A => (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) v) h1
    simpa [map_mul] using this

end GPhNGIDiffusion.OccupationCLT.MN


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.MN

open GPhNGIDiffusion.OccupationCLT

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite linear combinations of a Gaussian process form a Gaussian process. -/
lemma isGP_lincomb {U K : Type*} (P : Measure Ω) (Y : U → Ω → ℝ) (hY : IsGaussianProcess Y P)
    (Z : K → Ω → ℝ)
    (hZ : ∀ k, ∃ (n : ℕ) (u : Fin n → U) (c : Fin n → ℝ), ∀ ω, Z k ω = ∑ m, c m * Y (u m) ω) :
    IsGaussianProcess Z P := by
  classical
  choose n u c hc using hZ
  refine ⟨fun I => ?_⟩
  set G : Finset U := I.biUnion (fun k => Finset.univ.image (u k)) with hG
  have hmem : ∀ k ∈ I, ∀ m, u k m ∈ G := fun k hk m =>
    Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩
  let L : (G → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi (fun k : I =>
    ∑ m : Fin (n k.1), c k.1 m • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G => ℝ)
      ⟨u k.1 m, hmem k.1 k.2 m⟩)
  have h := (hY.hasGaussianLaw G).map_fun L
  have e : (fun ω => I.restrict (Z · ω)) = fun ω => L (G.restrict (Y · ω)) := by
    funext ω
    funext k
    simp only [Finset.restrict, L, ContinuousLinearMap.pi_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact hc k.1 ω
  rw [e]; exact h

variable {d : ℕ}

/-- The coordinates `(i, t) ↦ B^i_t` of a standard Brownian motion form a Gaussian process. -/
lemma isGP_coords (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B) :
    IsGaussianProcess (fun (j : Fin d × ℝ≥0) ω => B j.2 ω j.1) P := by
  classical
  refine ⟨fun I => ?_⟩
  set τ : Finset ℝ≥0 := I.image Prod.snd with hτ
  set V : Fin d → Ω → (τ → ℝ) := fun i ω => τ.restrict (fun t => B t ω i) with hV
  have hVi : ∀ i, HasGaussianLaw (V i) P := fun i =>
    ((hB.2.2.1 i).toIsPreBrownianReal.isGaussianProcess).hasGaussianLaw τ
  have hrm : Measurable (fun p : ℝ≥0 → ℝ => τ.restrict p) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply _)
  have hind : iIndepFun V P := hB.2.2.2.comp (fun _ p => τ.restrict p) (fun _ => hrm)
  have hjoint := iIndepFun.hasGaussianLaw hVi hind
  have hmem : ∀ j : I, j.1.2 ∈ τ := fun j => Finset.mem_image_of_mem _ j.2
  let L : (Fin d → τ → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi (fun j : I =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : τ => ℝ) ⟨j.1.2, hmem j⟩).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => τ → ℝ) j.1.1))
  have h := hjoint.map_fun L
  have e : (fun ω => I.restrict ((fun (j : Fin d × ℝ≥0) ω => B j.2 ω j.1) · ω)) =
      fun ω => L (fun i => V i ω) := by
    funext ω; funext j; rfl
  rw [e]; exact h

/-- Covariance of Brownian coordinates. -/
lemma cov_coords (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B) (i j : Fin d) (s t : ℝ≥0) :
    cov[fun ω => B s ω i, fun ω => B t ω j; P] = if i = j then ((min s t : ℝ≥0) : ℝ) else 0 := by
  split_ifs with hij
  · subst hij
    exact (hB.2.2.1 i).toIsPreBrownianReal.covariance_fun_eval s t
  · have hind := (hB.2.2.2.indepFun hij).comp (measurable_pi_apply s) (measurable_pi_apply t)
    exact hind.covariance_eq_zero
      (((hB.2.2.1 i).toIsPreBrownianReal.isGaussianProcess).hasGaussianLaw_eval s).memLp_two
      (((hB.2.2.1 j).toIsPreBrownianReal.isGaussianProcess).hasGaussianLaw_eval t).memLp_two

/-- The Brownian bridge on `[0, T]` is independent of the endpoint `B_T`. -/
theorem bridge_indep (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B) (T : ℝ≥0) (hT : 0 < T) :
    IndepFun (fun ω (t : ℝ≥0) => B (min t T) ω - (((min t T : ℝ≥0) : ℝ) / T) • B T ω)
      (B T) P := by
  classical
  set Y₀ : Fin d × ℝ≥0 → Ω → ℝ := fun j ω => B j.2 ω j.1 with hY₀def
  set Xs : Fin d × ℝ≥0 → Ω → ℝ := fun j ω =>
    B (min j.2 T) ω j.1 - (((min j.2 T : ℝ≥0) : ℝ) / T) * B T ω j.1 with hXs
  set Ys : Fin d → Ω → ℝ := fun j ω => B T ω j with hYs
  have hY₀ : IsGaussianProcess Y₀ P := isGP_coords P B hB
  have hGP : IsGaussianProcess (Sum.elim Xs Ys) P := by
    refine isGP_lincomb P Y₀ hY₀ _ (fun k => ?_)
    rcases k with ⟨i, t⟩ | j
    · refine ⟨2, ![(i, min t T), (i, T)], ![1, -(((min t T : ℝ≥0) : ℝ) / T)], fun ω => ?_⟩
      simp [Fin.sum_univ_two, hXs, hY₀def, sub_eq_add_neg]
    · refine ⟨1, ![(j, T)], ![1], fun ω => ?_⟩
      simp [hYs, hY₀def]
  have hmem : ∀ j : Fin d × ℝ≥0, MemLp (Y₀ j) 2 P := fun j =>
    (hY₀.hasGaussianLaw_eval j).memLp_two
  have hmX : ∀ s, AEMeasurable (Xs s) P := fun s => (hGP.aemeasurable (Sum.inl s))
  have hmY : ∀ t, AEMeasurable (Ys t) P := fun t => (hGP.aemeasurable (Sum.inr t))
  have hcov : ∀ s t, cov[Xs s, Ys t; P] = 0 := by
    rintro ⟨i, t⟩ j
    have e : Xs (i, t) = fun ω => Y₀ (i, min t T) ω - (((min t T : ℝ≥0) : ℝ) / T) * Y₀ (i, T) ω :=
      rfl
    rw [e, covariance_fun_sub_left (hmem _) ((hmem _).const_mul _) (hmem (j, T)),
      covariance_const_mul_left]
    have c1 := cov_coords P B hB i j (min t T) T
    have c2 := cov_coords P B hB i j T T
    change cov[Y₀ (i, min t T), Y₀ (j, T); P] = _ at c1
    change cov[Y₀ (i, T), Y₀ (j, T); P] = _ at c2
    show cov[Y₀ (i, min t T), Y₀ (j, T); P] -
      (((min t T : ℝ≥0) : ℝ) / T) * cov[Y₀ (i, T), Y₀ (j, T); P] = 0
    rw [c1, c2]
    split_ifs
    · simp only [min_self, min_le_right, min_eq_left]
      have : (T : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · simp
  have hind := hGP.indepFun_of_covariance_eq_zero hmX hmY hcov
  -- push forward to paths and to `E d`
  set φ₁ : (Fin d × ℝ≥0 → ℝ) → (ℝ≥0 → E d) := fun f t => WithLp.toLp 2 (fun i => f (i, t))
    with hφ₁
  set φ₂ : (Fin d → ℝ) → E d := fun f => WithLp.toLp 2 f with hφ₂
  have hφ₁m : Measurable φ₁ := by
    refine measurable_pi_lambda _ (fun t => ?_)
    exact (PiLp.volume_preserving_toLp (Fin d)).measurable.comp
      (measurable_pi_lambda _ (fun i => measurable_pi_apply _))
  have hφ₂m : Measurable φ₂ := (PiLp.volume_preserving_toLp (Fin d)).measurable
  have h2 := hind.comp hφ₁m hφ₂m
  convert h2 using 1
  · funext ω t
    simp only [Function.comp_apply, hφ₁, hXs]
    ext i
    simp
  · funext ω
    simp only [Function.comp_apply, hφ₂, hYs]

end GPhNGIDiffusion.OccupationCLT.MN


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.MN

open GPhNGIDiffusion.OccupationCLT GPhNGIDiffusion.OccupationCLT.MK

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The path `t ↦ w t + (t ∧ T)/T · z`. -/
noncomputable def pz (T : ℝ≥0) (w : Path d) (z : E d) : Path d :=
  fun t => w t + (((min t T : ℝ≥0) : ℝ) / T) • z

lemma pz_cont (T : ℝ≥0) (w : Path d) (hw : Continuous w) (z : E d) : Continuous (pz T w z) :=
  hw.add (((NNReal.continuous_coe.comp (continuous_id.min continuous_const)).div_const _).smul
    continuous_const)

lemma pz_diff (T : ℝ≥0) (hT : 0 < T) (w : Path d) (z z' : E d) (t : ℝ≥0) :
    ‖pz T w z t - pz T w z' t‖ ≤ ‖z - z'‖ := by
  have e : pz T w z t - pz T w z' t = (((min t T : ℝ≥0) : ℝ) / T) • (z - z') := by
    simp only [pz, smul_sub]; abel
  rw [e, norm_smul]
  have hT' : (0:ℝ) < T := hT
  have h1 : ‖(((min t T : ℝ≥0) : ℝ) / T)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one hT']
    exact_mod_cast min_le_right t T
  calc _ ≤ 1 * ‖z - z'‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = _ := one_mul _

lemma pz_T (T : ℝ≥0) (hT : 0 < T) (w : Path d) (z z' : E d) :
    pz T w z T - pz T w z' T = z - z' := by
  have hT' : (T : ℝ) ≠ 0 := by have : (0:ℝ) < T := hT; positivity
  simp only [pz, min_self, div_self hT', one_smul]; abel

/-- The solution map at time `T`, driven by `w + (·∧T)/T · z`, is a bi-Lipschitz bijection
in `z` for small `T`. -/
lemma psi_props (M : Model d) (T : ℝ≥0) (hT : 0 < T) (A : E d ≃L[ℝ] E d)
    (hA : ∀ v, A v = mat M.σ v)
    (hsmall : M.Cop * T * ‖mat M.σ‖ * Real.exp (M.Cop * T) *
      ‖(A.symm : E d →L[ℝ] E d)‖ ≤ 1 / 2)
    (w : Path d) (hw : Continuous w) (x : E d) :
    (∀ z z', ‖Phi M.g M.σ T (x, pz T w z) - Phi M.g M.σ T (x, pz T w z')‖ ≤
      (‖(A : E d →L[ℝ] E d)‖ + M.Cop * T * ‖mat M.σ‖ * Real.exp (M.Cop * T)) * ‖z - z'‖) ∧
    (∀ z z', ‖z - z'‖ ≤ 2 * ‖(A.symm : E d →L[ℝ] E d)‖ *
      ‖Phi M.g M.σ T (x, pz T w z) - Phi M.g M.σ T (x, pz T w z')‖) ∧
    Function.Surjective (fun z => Phi M.g M.σ T (x, pz T w z)) := by
  have hL := IM4.Cop_nonneg M
  have hgl := g_lip M
  set ε := M.Cop * T * ‖mat M.σ‖ * Real.exp (M.Cop * T) with hε
  have hε0 : 0 ≤ ε := by positivity
  refine bilip A (fun z => Phi M.g M.σ T (x, pz T w z)) ε hε0 (by rw [mul_comm]; linarith) ?_
  intro z z'
  obtain ⟨z₁, hz₁, he₁, hP₁⟩ := Phi_spec M.g M.Cop hL hgl M.σ (pz T w z) (pz_cont T w hw z) x
  obtain ⟨z₂, hz₂, he₂, hP₂⟩ := Phi_spec M.g M.Cop hL hgl M.σ (pz T w z') (pz_cont T w hw z') x
  have hp := pert M.g M.Cop hL hgl M.σ (pz T w z) (pz T w z') x ‖z - z'‖ z₁ z₂ hz₁ hz₂ he₁ he₂
    (pz_diff T hT w z z') T
  rw [hP₁, hP₂, hA, ← pz_T T hT w z z']
  calc _ ≤ _ := hp
    _ = ε * ‖pz T w z T - pz T w z' T‖ := by rw [pz_T T hT w z z', hε]; ring

/-- The Brownian bridge path. -/
noncomputable def bridge (B : ℝ≥0 → Ω → E d) (T : ℝ≥0) (ω : Ω) : Path d :=
  fun t => B (min t T) ω - (((min t T : ℝ≥0) : ℝ) / T) • B T ω

lemma bridge_cont (B : ℝ≥0 → Ω → E d) (hBc : ∀ ω, Continuous (fun t => B t ω)) (T : ℝ≥0)
    (ω : Ω) : Continuous (bridge B T ω) :=
  ((hBc ω).comp (continuous_id.min continuous_const)).sub
    (((NNReal.continuous_coe.comp (continuous_id.min continuous_const)).div_const _).smul
      continuous_const)

lemma bridge_meas (B : ℝ≥0 → Ω → E d) (hBm : ∀ t, Measurable (B t)) (T : ℝ≥0) :
    Measurable (bridge B T) :=
  measurable_pi_lambda _ (fun t => (hBm _).sub ((hBm T).const_smul (((min t T : ℝ≥0) : ℝ) / T)))

lemma X_eq_Phi (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (x : E d) (T : ℝ≥0) (ω : Ω) :
    X x T ω = Phi M.g M.σ T (x, pz T (bridge B T ω) (B T ω)) := by
  have hL := IM4.Cop_nonneg M
  have h1 := Phi_eq M.g M.Cop hL (g_lip M) M.σ x (pathOf B ω) (fun t => X x t ω)
    ((hX.2.2 x ω).1) ((hX.2.2 x ω).2) T
  rw [← h1]
  apply Phi_local
  intro t ht
  simp only [pathOf, pz, bridge, min_eq_left ht]
  abel

lemma meas_Psi (M : Model d) (T : ℝ≥0) (x : E d) :
    Measurable (fun q : Path d × E d => Phi M.g M.σ T (x, pz T q.1 q.2)) := by
  have hgc : Continuous M.g := (drift_lipschitz M).1.continuous
  refine (measurable_Phi M.g hgc M.σ T).comp (measurable_const.prodMk ?_)
  exact measurable_pi_lambda _ (fun t =>
    ((measurable_pi_apply t).comp measurable_fst).add (measurable_snd.const_smul (((min t T : ℝ≥0) : ℝ) / T)))

/-- Law identity via the independence of the bridge and the endpoint. -/
lemma law_eq (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (x : E d) (T : ℝ≥0) (hT : 0 < T) (S : Set (E d))
    (hS : MeasurableSet S) :
    P.map (X x T) S =
      ∫⁻ ω, (P.map (B T)) {z | Phi M.g M.σ T (x, pz T (bridge B T ω) z) ∈ S} ∂P := by
  haveI : IsProbabilityMeasure P := hX.1
  have hB := hX.2.1
  have hWm := bridge_meas B hB.1 T
  have hZm : Measurable (B T) := hB.1 T
  have hind : IndepFun (bridge B T) (B T) P := by
    have := bridge_indep P B hB T hT
    exact this
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hWm.aemeasurable hZm.aemeasurable).1 hind
  set Ψ := fun q : Path d × E d => Phi M.g M.σ T (x, pz T q.1 q.2) with hΨ
  have hΨm : Measurable Ψ := meas_Psi M T x
  have e1 : X x T = Ψ ∘ (fun ω => (bridge B T ω, B T ω)) :=
    funext fun ω => X_eq_Phi M P B X hX x T ω
  have hXm : Measurable (X x T) := by rw [e1]; exact hΨm.comp (hWm.prodMk hZm)
  rw [Measure.map_apply hXm hS, e1, preimage_comp,
    ← Measure.map_apply (hWm.prodMk hZm) (hΨm hS), hprod,
    Measure.prod_apply (hΨm hS), lintegral_map (measurable_measure_prodMk_left (hΨm hS)) hWm]
  rfl

end GPhNGIDiffusion.OccupationCLT.MN


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.GS

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma law_B (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B) (ε : ℝ≥0) : P.map (B ε) = gnu ε := by
  have h := MN.law_coords P B hB ε
  have hm : Measurable (fun ω => (B ε ω).ofLp) :=
    (PiLp.volume_preserving_ofLp (Fin d)).measurable.comp (hB.1 ε)
  rw [gnu, gpi, ← h, Measure.map_map toLp_meas hm]
  rfl

/-- The path `w + (t ∧ ε)/ε · z`. -/
lemma pz_meas (ε : ℝ≥0) : Measurable (fun q : MK.Path d × E d => MN.pz ε q.1 q.2) :=
  measurable_pi_lambda _ (fun t =>
    ((measurable_pi_apply t).comp measurable_fst).add
      (measurable_snd.const_smul (((min t ε : ℝ≥0) : ℝ) / ε)))

lemma path_eq (B : ℝ≥0 → Ω → E d) (ε : ℝ≥0) (c : E d) (δ : ℝ) (ω : Ω) :
    (fun t => B (min t ε) ω + (δ * ((min t ε : ℝ≥0) : ℝ) / ε) • c) =
      MN.pz ε (MN.bridge B ε ω) (B ε ω + δ • c) := by
  funext t
  simp only [MN.pz, MN.bridge, smul_add, smul_smul]
  rw [show (((min t ε : ℝ≥0) : ℝ) / ε * δ) = δ * ((min t ε : ℝ≥0) : ℝ) / ε by ring]
  abel

theorem bismut_det_proof (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B)
    (ε : ℝ≥0) (hε : 0 < ε) (c : E d) (F : (ℝ≥0 → E d) → ℝ) (hF : Measurable F) (K : ℝ)
    (hK : ∀ w, |F w| ≤ K)
    (hFc : ∀ w : ℝ≥0 → E d, Continuous w →
      Continuous fun δ : ℝ => F (fun t => w t + (δ * ((min t ε : ℝ≥0) : ℝ) / ε) • c))
    (δ₀ : ℝ) :
    HasDerivAt
      (fun δ : ℝ => ∫ ω, F (fun t => B (min t ε) ω + (δ * ((min t ε : ℝ≥0) : ℝ) / ε) • c) ∂P)
      ((∫ ω, F (fun t => B (min t ε) ω + (δ₀ * ((min t ε : ℝ≥0) : ℝ) / ε) • c) *
        inner ℝ c (B ε ω) ∂P) / ε) δ₀ ∧
    |(∫ ω, F (fun t => B (min t ε) ω + (δ₀ * ((min t ε : ℝ≥0) : ℝ) / ε) • c) *
        inner ℝ c (B ε ω) ∂P) / ε| ≤ K * ‖c‖ / Real.sqrt ε := by
  have hε0 : ε ≠ 0 := hε.ne'
  have hε' : (0:ℝ) < ε := hε
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  set W := MN.bridge B ε with hW
  set Z := B ε with hZ
  have hWm : Measurable W := MN.bridge_meas B hB.1 ε
  have hZm : Measurable Z := hB.1 ε
  have hind : IndepFun W Z P := MN.bridge_indep P B hB ε hε
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hWm.aemeasurable hZm.aemeasurable).1 hind
  rw [law_B P B hB ε] at hprod
  set μW := P.map W
  haveI : IsProbabilityMeasure μW := Measure.isProbabilityMeasure_map hWm.aemeasurable
  set Ft : MK.Path d × E d → ℝ := fun q => F (MN.pz ε q.1 q.2) with hFt
  have hFtm : Measurable Ft := hF.comp (pz_meas ε)
  have hFtK : ∀ q, |Ft q| ≤ K := fun q => hK _
  -- transfer an integral over `P` to the product law
  have transfer : ∀ Φ : MK.Path d × E d → ℝ, Measurable Φ →
      ∫ ω, Φ (W ω, Z ω) ∂P = ∫ q, Φ q ∂(μW.prod (gnu ε)) := by
    intro Φ hΦ
    rw [← hprod, integral_map (hWm.prodMk hZm).aemeasurable hΦ.aestronglyMeasurable]
  set H : E d → ℝ := fun z => ∫ ω, Ft (W ω, z) ∂P with hH
  have hHm : Measurable H := by
    have : StronglyMeasurable (fun q : E d × Ω => Ft (W q.2, q.1)) :=
      (hFtm.comp ((hWm.comp measurable_snd).prodMk measurable_fst)).stronglyMeasurable
    exact this.integral_prod_right'.measurable
  have hHK : ∀ z, |H z| ≤ K := by
    intro z
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := K) (Eventually.of_forall fun ω => ?_)).trans ?_
    · rw [Real.norm_eq_abs]; exact hFtK _
    · simp
  have hHc : ∀ z, Continuous fun δ : ℝ => H (z + δ • c) := by
    intro z
    refine continuous_of_dominated (bound := fun _ => K) (fun δ => ?_) (fun δ => ?_) ?_ ?_
    · exact (hFtm.comp (hWm.prodMk measurable_const)).aestronglyMeasurable
    · exact Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hFtK _
    · exact integrable_const K
    · refine Eventually.of_forall fun ω => ?_
      have hc := hFc (MN.pz ε (W ω) z) (MN.pz_cont ε _ (MN.bridge_cont B hB.2.1 ε ω) z)
      refine hc.congr fun δ => ?_
      simp only [hFt]
      congr 1
      funext t
      simp only [MN.pz, smul_add, smul_smul]
      rw [show (((min t ε : ℝ≥0) : ℝ) / ε * δ) = δ * ((min t ε : ℝ≥0) : ℝ) / ε by ring]
      abel
  -- `G(δ) = ∫ H(z + δ c) dν`
  have hG : ∀ δ : ℝ, ∫ ω, F (fun t => B (min t ε) ω + (δ * ((min t ε : ℝ≥0) : ℝ) / ε) • c) ∂P =
      ∫ z, H (z + δ • c) ∂(gnu ε) := by
    intro δ
    have hΦ : Measurable (fun q : MK.Path d × E d => Ft (q.1, q.2 + δ • c)) :=
      hFtm.comp (measurable_fst.prodMk (measurable_snd.add_const _))
    simp_rw [path_eq B ε c δ]
    rw [show (fun ω => F (MN.pz ε (MN.bridge B ε ω) (B ε ω + δ • c))) =
        fun ω => (fun q : MK.Path d × E d => Ft (q.1, q.2 + δ • c)) (W ω, Z ω) from rfl,
      transfer _ hΦ, integral_prod_symm _ ((integrable_const K).mono' hΦ.aestronglyMeasurable
        (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hFtK _))]
    congr 1; funext z
    dsimp only
    rw [hH]
    exact integral_map hWm.aemeasurable (f := fun x => Ft (x, z + δ • c))
      (hFtm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  -- the derivative expression
  have hD : ∀ δ : ℝ, ∫ ω, F (fun t => B (min t ε) ω + (δ * ((min t ε : ℝ≥0) : ℝ) / ε) • c) *
      inner ℝ c (B ε ω) ∂P = ∫ z, H (z + δ • c) * inner ℝ c z ∂(gnu ε) := by
    intro δ
    have hΦ : Measurable (fun q : MK.Path d × E d => Ft (q.1, q.2 + δ • c) * inner ℝ c q.2) :=
      (hFtm.comp (measurable_fst.prodMk (measurable_snd.add_const _))).mul
        ((inner_meas c).comp measurable_snd)
    simp_rw [path_eq B ε c δ]
    rw [show (fun ω => F (MN.pz ε (MN.bridge B ε ω) (B ε ω + δ • c)) * inner ℝ c (B ε ω)) =
        fun ω => (fun q : MK.Path d × E d => Ft (q.1, q.2 + δ • c) * inner ℝ c q.2) (W ω, Z ω)
        from rfl, transfer _ hΦ]
    have hint : Integrable (fun q : MK.Path d × E d => Ft (q.1, q.2 + δ • c) * inner ℝ c q.2)
        (μW.prod (gnu ε)) := by
      have h1 : Integrable (fun q : MK.Path d × E d => (1:ℝ) * inner ℝ c q.2) (μW.prod (gnu ε)) :=
        (integrable_const (1:ℝ)).mul_prod (inner_integrable ε c)
      have hm2 : Measurable (fun q : MK.Path d × E d => Ft (q.1, q.2 + δ • c)) :=
        hFtm.comp (measurable_fst.prodMk (measurable_snd.add_const _))
      refine (h1.bdd_mul (c := K) hm2.aestronglyMeasurable
        (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hFtK _)).congr ?_
      exact Eventually.of_forall fun q => by simp
    rw [integral_prod_symm _ hint]
    congr 1; funext z
    dsimp only
    rw [integral_mul_const, hH]
    congr 1
    exact integral_map hWm.aemeasurable (f := fun x => Ft (x, z + δ • c))
      (hFtm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · have e : (fun δ : ℝ => ∫ ω, F (fun t => B (min t ε) ω +
        (δ * ((min t ε : ℝ≥0) : ℝ) / ε) • c) ∂P) = fun δ => ∫ z, H (z + δ • c) ∂(gnu ε) :=
      funext hG
    rw [e, hD]
    exact gauss_bismut ε hε0 c H hHm K hHK hHc δ₀
  · rw [hD, abs_div, abs_of_pos hε']
    have h1 : |∫ z, H (z + δ₀ • c) * inner ℝ c z ∂(gnu ε)| ≤ K * ∫ z, |inner ℝ c z| ∂(gnu ε) := by
      rw [← integral_const_mul]
      refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
        (Eventually.of_forall fun z => abs_nonneg _) ((inner_integrable ε c).abs.const_mul K)
        (Eventually.of_forall fun z => ?_))
      dsimp only
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hHK _) (abs_nonneg _)
    have h2 := inner_abs_le ε c
    have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε'
    rw [div_le_iff₀ hε']
    calc |∫ z, H (z + δ₀ • c) * inner ℝ c z ∂(gnu ε)| ≤ K * (Real.sqrt ε * ‖c‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hK0)
      _ = K * ‖c‖ / Real.sqrt ε * ε := by
          rw [div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]; ring

end GPhNGIDiffusion.OccupationCLT.GS


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.EE

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma X_meas (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (x : E d) (t : ℝ≥0) : Measurable (X x t) :=
  (solution_adapted M.g M.Cop.toNNReal (drift_lipschitz M).1 M.σ B hX.2.1.1 X hX.2.2 x).2.1 t

lemma sg_meas (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (φ : E d → ℝ) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ 1)
    (t : ℝ≥0) : Measurable (semigroup P X t φ) :=
  (markov_property M P B X hX φ hφ ⟨1, hb⟩ 0 0 t (fun _ => 1) measurable_const
    ⟨1, fun _ => by simp⟩).1

/-- Semigroup property `P_{t+s} φ = P_t (P_s φ)`. -/
lemma sg_add (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (φ : E d → ℝ) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ 1)
    (x : E d) (t s : ℝ≥0) :
    semigroup P X (t + s) φ x = semigroup P X t (semigroup P X s φ) x := by
  have h := (markov_property M P B X hX φ hφ ⟨1, hb⟩ x t s (fun _ => 1) measurable_const
    ⟨1, fun _ => by simp⟩).2
  simp only [one_mul] at h
  exact h

lemma sg_bound (P : Measure Ω) [IsProbabilityMeasure P] (X : E d → ℝ≥0 → Ω → E d)
    (φ : E d → ℝ) (hb : ∀ y, |φ y| ≤ 1) (t : ℝ≥0) (x : E d) : |semigroup P X t φ x| ≤ 1 := by
  unfold semigroup
  have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => φ (X x t ω)) (C := 1)
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb _)
  simpa [Real.norm_eq_abs] using this

lemma sg_smul (P : Measure Ω) (X : E d → ℝ≥0 → Ω → E d) (φ : E d → ℝ) (K : ℝ) (t : ℝ≥0)
    (x : E d) : semigroup P X t (fun y => K * φ y) x = K * semigroup P X t φ x := by
  unfold semigroup; rw [integral_const_mul]

/-- Invariance at the level of bounded functions: `∫ P_t φ dμ = ∫ φ dμ`. -/
lemma inv_integral (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (μ : Measure (E d))
    [IsProbabilityMeasure μ] (hμ : IsInvariant P X μ) (φ : E d → ℝ) (hφ : Measurable φ)
    (hb : ∀ y, |φ y| ≤ 1) (t : ℝ≥0) :
    ∫ y, semigroup P X t φ y ∂μ = ∫ y, φ y ∂μ := by
  have hP : IsProbabilityMeasure P := hX.1
  have hXm : ∀ y s, Measurable (X y s) := fun y s => X_meas M P B X hX y s
  have hj := IM4.joint_meas M B X hX.2.2 hXm t
  set ψ : E d → ℝ := fun y => φ y + 1 with hψ
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y => by have := (abs_le.1 (hb y)).1; simp only [hψ]; linarith
  have hψm : Measurable ψ := hφ.add measurable_const
  have hψb : ∀ y, ψ y ≤ 2 := fun y => by have := (abs_le.1 (hb y)).2; simp only [hψ]; linarith
  have hinv := IM4.invariant_lintegral P X t hj μ hμ (fun y => ENNReal.ofReal (ψ y))
    (ENNReal.measurable_ofReal.comp hψm)
  have hint : ∀ y, Integrable (fun ω => ψ (X y t ω)) P := fun y =>
    Integrable.of_bound (hψm.comp (hXm y t)).aestronglyMeasurable 2
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 _)]; exact hψb _)
  have hinner : ∀ y, ∫⁻ ω, ENNReal.ofReal (ψ (X y t ω)) ∂P =
      ENNReal.ofReal (semigroup P X t ψ y) := fun y =>
    (ofReal_integral_eq_lintegral_ofReal (hint y) (Eventually.of_forall fun ω => hψ0 _)).symm
  simp_rw [hinner] at hinv
  have hSψ : ∀ y, semigroup P X t ψ y = semigroup P X t φ y + 1 := by
    intro y; unfold semigroup
    have hφi : Integrable (fun ω => φ (X y t ω)) P := by
      have := (hint y).sub (integrable_const (1 : ℝ))
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp [hψ]
    simp only [hψ]; rw [integral_add hφi (integrable_const 1)]; simp
  have hSm := sg_meas M P B X hX φ hφ hb t
  have hSb := sg_bound P X φ hb t
  have hSψ0 : ∀ y, 0 ≤ semigroup P X t ψ y := fun y => by
    rw [hSψ]; have := (abs_le.1 (hSb y)).1; linarith
  have hiS : Integrable (fun y => semigroup P X t ψ y) μ :=
    Integrable.of_bound (by
      have : Measurable (fun y => semigroup P X t ψ y) := by
        simp_rw [hSψ]; exact hSm.add measurable_const
      exact this.aestronglyMeasurable) 2
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hSψ0 y), hSψ]
        have := (abs_le.1 (hSb y)).2; linarith)
  have hiψ : Integrable ψ μ := Integrable.of_bound hψm.aestronglyMeasurable 2
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 y)]; exact hψb y)
  rw [← ofReal_integral_eq_lintegral_ofReal hiS (Eventually.of_forall hSψ0),
    ← ofReal_integral_eq_lintegral_ofReal hiψ (Eventually.of_forall hψ0)] at hinv
  have heq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hSψ0) (integral_nonneg hψ0)).1 hinv
  have hφμ : Integrable φ μ := Integrable.of_bound hφ.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
  have hSμ : Integrable (semigroup P X t φ) μ := Integrable.of_bound hSm.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hSb y)
  simp_rw [hSψ] at heq
  simp only [hψ] at heq
  rw [integral_add hSμ (integrable_const 1), integral_add hφμ (integrable_const 1)] at heq
  linarith

end GPhNGIDiffusion.OccupationCLT.EE


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.GB

open GPhNGIDiffusion.OccupationCLT GPhNGIDiffusion.OccupationCLT.MK

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Shifting the initial point is shifting the driving path by `σ⁻¹ u`. -/
lemma Phi_shift_init (M : Model d) (A : E d ≃L[ℝ] E d) (hA : ∀ v, A v = mat M.σ v)
    (x u : E d) (w : Path d) (hw : Continuous w) (T : ℝ≥0) :
    Phi M.g M.σ T (x + u, w) = Phi M.g M.σ T (x, fun t => w t + A.symm u) := by
  have hL := IM4.Cop_nonneg M
  obtain ⟨z, hz, hze, hzP⟩ := MN.Phi_spec M.g M.Cop hL (g_lip M) M.σ w hw (x + u)
  rw [hzP]
  refine (Phi_eq M.g M.Cop hL (g_lip M) M.σ x _ z hz (fun t => ?_) T).symm
  rw [hze t, map_add, show mat M.σ (A.symm u) = u by rw [← hA]; exact A.apply_symm_apply u]
  abel

/-- Lipschitz dependence of the solution map on the driving path. -/
lemma Phi_path_lip (M : Model d) (x : E d) (p q : Path d) (hp : Continuous p)
    (hq : Continuous q) (S : ℝ) (hS : ∀ t, ‖p t - q t‖ ≤ S) (T : ℝ≥0) :
    ‖Phi M.g M.σ T (x, p) - Phi M.g M.σ T (x, q)‖ ≤
      (‖mat M.σ‖ + M.Cop * T * ‖mat M.σ‖ * Real.exp (M.Cop * T)) * S := by
  have hL := IM4.Cop_nonneg M
  obtain ⟨z₁, hz₁, he₁, hP₁⟩ := MN.Phi_spec M.g M.Cop hL (g_lip M) M.σ p hp x
  obtain ⟨z₂, hz₂, he₂, hP₂⟩ := MN.Phi_spec M.g M.Cop hL (g_lip M) M.σ q hq x
  have h := MN.pert M.g M.Cop hL (g_lip M) M.σ p q x S z₁ z₂ hz₁ hz₂ he₁ he₂ hS T
  rw [hP₁, hP₂]
  have h2 : ‖mat M.σ (p T - q T)‖ ≤ ‖mat M.σ‖ * S :=
    ((mat M.σ).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hS T) (norm_nonneg _))
  calc ‖z₁ T - z₂ T‖ = ‖(z₁ T - z₂ T - mat M.σ (p T - q T)) + mat M.σ (p T - q T)‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖z₁ T - z₂ T - mat M.σ (p T - q T)‖ + ‖mat M.σ (p T - q T)‖ := norm_add_le _ _
    _ ≤ M.Cop * T * (‖mat M.σ‖ * S * Real.exp (M.Cop * T)) + ‖mat M.σ‖ * S := add_le_add h h2
    _ = _ := by ring

/-- The pathwise comparison: initial shift `u` versus the noise shift `(t∧ε)/ε · σ⁻¹u`. -/
lemma compare (M : Model d) (A : E d ≃L[ℝ] E d) (hA : ∀ v, A v = mat M.σ v)
    (x u : E d) (w : Path d) (hw : Continuous w) (ε : ℝ≥0) (hε : 0 < ε) :
    ‖Phi M.g M.σ ε (x + u, w) -
      Phi M.g M.σ ε (x, fun t => w t + (((min t ε : ℝ≥0) : ℝ) / ε) • A.symm u)‖ ≤
      M.Cop * ε * (‖mat M.σ‖ * ‖A.symm u‖ * Real.exp (M.Cop * ε)) := by
  have hL := IM4.Cop_nonneg M
  set c := A.symm u
  rw [Phi_shift_init M A hA x u w hw ε]
  set p : Path d := fun t => w t + c
  set q : Path d := fun t => w t + (((min t ε : ℝ≥0) : ℝ) / ε) • c
  have hp : Continuous p := hw.add continuous_const
  have hq : Continuous q := (MN.pz_cont ε w hw c)
  obtain ⟨z₁, hz₁, he₁, hP₁⟩ := MN.Phi_spec M.g M.Cop hL (g_lip M) M.σ p hp x
  obtain ⟨z₂, hz₂, he₂, hP₂⟩ := MN.Phi_spec M.g M.Cop hL (g_lip M) M.σ q hq x
  have hε' : (0:ℝ) < ε := hε
  have hS : ∀ t, ‖p t - q t‖ ≤ ‖c‖ := by
    intro t
    have e : p t - q t = (1 - ((min t ε : ℝ≥0) : ℝ) / ε) • c := by
      simp only [p, q, sub_smul, one_smul]; abel
    rw [e, norm_smul]
    have h1 : ((min t ε : ℝ≥0) : ℝ) / ε ≤ 1 := by
      rw [div_le_one hε']; exact_mod_cast min_le_right t ε
    have h0 : 0 ≤ ((min t ε : ℝ≥0) : ℝ) / ε := by positivity
    have : ‖(1 - ((min t ε : ℝ≥0) : ℝ) / ε)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    calc _ ≤ 1 * ‖c‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = ‖c‖ := one_mul _
  have h := MN.pert M.g M.Cop hL (g_lip M) M.σ p q x ‖c‖ z₁ z₂ hz₁ hz₂ he₁ he₂ hS ε
  have e0 : p ε - q ε = 0 := by
    simp only [p, q, min_self, div_self hε'.ne', one_smul]; abel
  rw [e0, map_zero, sub_zero] at h
  show ‖Phi M.g M.σ ε (x, p) - Phi M.g M.σ ε (x, q)‖ ≤ _
  rw [hP₁, hP₂]; exact h

end GPhNGIDiffusion.OccupationCLT.GB


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.GB

open GPhNGIDiffusion.OccupationCLT GPhNGIDiffusion.OccupationCLT.MK

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma phi_meas_x (M : Model d) (ε : ℝ≥0) (x : E d) :
    Measurable (fun w : Path d => Phi M.g M.σ ε (x, w)) :=
  (measurable_Phi M.g (drift_lipschitz M).1.continuous M.σ ε).comp
    (measurable_const.prodMk measurable_id)

/-- One-step Lipschitz estimate: `Lip(P_ε k) ≤ ‖k‖∞‖σ⁻¹‖/√ε + C ε Lip(k)`. -/
theorem onestep (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (A : E d ≃L[ℝ] E d) (hA : ∀ v, A v = mat M.σ v)
    (ε : ℝ≥0) (hε : 0 < ε) (k : E d → ℝ) (hkm : Measurable k) (K : ℝ) (hkK : ∀ y, |k y| ≤ K)
    (Lk : ℝ) (hLk : 0 ≤ Lk) (hkL : ∀ y z, |k y - k z| ≤ Lk * ‖y - z‖) (x u : E d) :
    |semigroup P X ε k (x + u) - semigroup P X ε k x| ≤
      K * ‖A.symm u‖ / Real.sqrt ε +
        Lk * (M.Cop * ε * (‖mat M.σ‖ * ‖A.symm u‖ * Real.exp (M.Cop * ε))) := by
  haveI hP : IsProbabilityMeasure P := hX.1
  have hB := hX.2.1
  have hsol := hX.2.2
  have hL := IM4.Cop_nonneg M
  have hε' : (0:ℝ) < ε := hε
  set c := A.symm u with hc
  set F : (ℝ≥0 → E d) → ℝ := fun w => k (Phi M.g M.σ ε (x, w)) with hF
  have hFm : Measurable F := hkm.comp (phi_meas_x M ε x)
  have hFK : ∀ w, |F w| ≤ K := fun w => hkK _
  set Cp := ‖mat M.σ‖ + M.Cop * ε * ‖mat M.σ‖ * Real.exp (M.Cop * ε) with hCp
  have hCp0 : 0 ≤ Cp := by positivity
  have hFc : ∀ w : ℝ≥0 → E d, Continuous w →
      Continuous fun δ : ℝ => F (fun t => w t + (δ * ((min t ε : ℝ≥0) : ℝ) / ε) • c) := by
    intro w hw
    have hpc : ∀ δ : ℝ, Continuous (fun t => w t + (δ * ((min t ε : ℝ≥0) : ℝ) / ε) • c) := by
      intro δ
      have e : (fun t => w t + (δ * ((min t ε : ℝ≥0) : ℝ) / ε) • c) =
          MN.pz ε w (δ • c) := by
        funext t; simp only [MN.pz, smul_smul]
        rw [show ((min t ε : ℝ≥0) : ℝ) / ε * δ = δ * ((min t ε : ℝ≥0) : ℝ) / ε by ring]
      rw [e]; exact MN.pz_cont ε w hw _
    refine (LipschitzWith.of_dist_le_mul (K := (Lk * Cp * ‖c‖).toNNReal) fun δ δ' => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have hS : ∀ t, ‖(w t + (δ * ((min t ε : ℝ≥0) : ℝ) / ε) • c) -
        (w t + (δ' * ((min t ε : ℝ≥0) : ℝ) / ε) • c)‖ ≤ |δ - δ'| * ‖c‖ := by
      intro t
      have e : (w t + (δ * ((min t ε : ℝ≥0) : ℝ) / ε) • c) -
          (w t + (δ' * ((min t ε : ℝ≥0) : ℝ) / ε) • c) =
          ((δ - δ') * (((min t ε : ℝ≥0) : ℝ) / ε)) • c := by
        rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
      rw [e, norm_smul, Real.norm_eq_abs, abs_mul]
      have h1 : |((min t ε : ℝ≥0) : ℝ) / ε| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_le_one hε']; exact_mod_cast min_le_right t ε
      calc |δ - δ'| * |((min t ε : ℝ≥0) : ℝ) / ε| * ‖c‖ ≤ |δ - δ'| * 1 * ‖c‖ := by gcongr
        _ = _ := by ring
    have h := Phi_path_lip M x _ _ (hpc δ) (hpc δ') _ hS ε
    calc |F _ - F _| ≤ Lk * ‖Phi M.g M.σ ε (x, _) - Phi M.g M.σ ε (x, _)‖ := hkL _ _
      _ ≤ Lk * (Cp * (|δ - δ'| * ‖c‖)) := mul_le_mul_of_nonneg_left h hLk
      _ = Lk * Cp * ‖c‖ * |δ - δ'| := by ring
  have hbis := GS.bismut_det_proof P B hB ε hε c F hFm K hFK hFc
  set G : ℝ → ℝ := fun δ => ∫ ω, F (fun t => B (min t ε) ω +
    (δ * ((min t ε : ℝ≥0) : ℝ) / ε) • c) ∂P with hG
  have hGd : ∀ δ, HasDerivAt G ((∫ ω, F (fun t => B (min t ε) ω +
      (δ * ((min t ε : ℝ≥0) : ℝ) / ε) • c) * inner ℝ c (B ε ω) ∂P) / ε) δ := fun δ => (hbis δ).1
  obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope G _ zero_lt_one
    (fun δ _ => (hGd δ).continuousAt.continuousWithinAt) (fun δ _ => hGd δ)
  have hG10 : |G 1 - G 0| ≤ K * ‖c‖ / Real.sqrt ε := by
    have := (hbis ξ).2
    rw [hξ, sub_zero, div_one] at this
    exact this
  -- identify `G 0` and `G 1`
  have hpath : ∀ ω, Continuous fun t => B t ω := hB.2.1
  have hG0 : G 0 = semigroup P X ε k x := by
    simp only [hG, hF, semigroup]
    congr 1; funext ω
    congr 1
    rw [← Phi_flow M B X hsol x ε ω]
    apply MN.Phi_local
    intro t ht
    simp [min_eq_left ht, pathOf]
  have hG1 : G 1 = ∫ ω, k (Phi M.g M.σ ε (x, fun t => B t ω +
      (((min t ε : ℝ≥0) : ℝ) / ε) • c)) ∂P := by
    simp only [hG, hF]
    congr 1; funext ω
    congr 1
    apply MN.Phi_local
    intro t ht
    simp [min_eq_left ht]
  -- measurability
  have hm1 : Measurable fun ω => k (X (x + u) ε ω) := hkm.comp (EE.X_meas M P B X hX _ ε)
  have hpm : Measurable fun ω => (fun t => B t ω + (((min t ε : ℝ≥0) : ℝ) / ε) • c) :=
    measurable_pi_lambda _ fun t => (hB.1 t).add_const _
  have hm2 : Measurable fun ω => k (Phi M.g M.σ ε (x, fun t => B t ω +
      (((min t ε : ℝ≥0) : ℝ) / ε) • c)) := hkm.comp ((phi_meas_x M ε x).comp hpm)
  have hbd : ∀ f : Ω → ℝ, Measurable f → (∀ ω, |f ω| ≤ K) → Integrable f P := fun f hf hb =>
    Integrable.mono' (integrable_const K) hf.aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb ω)
  have hcmp : |semigroup P X ε k (x + u) - G 1| ≤
      Lk * (M.Cop * ε * (‖mat M.σ‖ * ‖c‖ * Real.exp (M.Cop * ε))) := by
    rw [hG1, semigroup, ← integral_sub (hbd _ hm1 fun _ => hkK _) (hbd _ hm2 fun _ => hkK _)]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _)
      (integrable_const (Lk * (M.Cop * ε * (‖mat M.σ‖ * ‖c‖ * Real.exp (M.Cop * ε)))))
      (Eventually.of_forall fun ω => ?_)).trans (by simp)
    dsimp only
    rw [← Phi_flow M B X hsol (x + u) ε ω]
    refine (hkL _ _).trans (mul_le_mul_of_nonneg_left ?_ hLk)
    exact compare M A hA x u (pathOf B ω) (hpath ω) ε hε
  calc |semigroup P X ε k (x + u) - semigroup P X ε k x|
      = |(semigroup P X ε k (x + u) - G 1) + (G 1 - G 0)| := by rw [hG0]; ring_nf
    _ ≤ |semigroup P X ε k (x + u) - G 1| + |G 1 - G 0| := abs_add_le _ _
    _ ≤ _ := by rw [add_comm (K * ‖c‖ / Real.sqrt ε)]; exact add_le_add hcmp hG10

end GPhNGIDiffusion.OccupationCLT.GB


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.GB

open GPhNGIDiffusion.OccupationCLT GPhNGIDiffusion.OccupationCLT.MK

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma scale_eq (k : E d → ℝ) (K : ℝ) (hK : ∀ y, |k y| ≤ K) :
    k = (fun y => (K + 1) * (k y / (K + 1))) ∧ ∀ y, |k y / (K + 1)| ≤ 1 := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  refine ⟨funext fun y => by field_simp, fun y => ?_⟩
  rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < K + 1), div_le_one (by linarith)]
  linarith [hK y]

lemma sg_add_K (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (k : E d → ℝ) (hk : Measurable k) (K : ℝ) (hK : ∀ y, |k y| ≤ K)
    (x : E d) (t s : ℝ≥0) :
    semigroup P X (t + s) k x = semigroup P X t (semigroup P X s k) x := by
  obtain ⟨e, hb⟩ := scale_eq k K hK
  have hφ : Measurable fun y => k y / (K + 1) := hk.div_const _
  have h := EE.sg_add M P B X hX _ hφ hb x t s
  have e2 : semigroup P X s k = fun y => (K + 1) * semigroup P X s (fun y => k y / (K + 1)) y := by
    funext y; conv_lhs => rw [e]
    exact EE.sg_smul P X _ _ s y
  rw [e2, EE.sg_smul, ← h]
  conv_lhs => rw [e]
  exact EE.sg_smul P X _ _ _ x

lemma sg_meas_K (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (k : E d → ℝ) (hk : Measurable k) (K : ℝ) (hK : ∀ y, |k y| ≤ K)
    (t : ℝ≥0) : Measurable (semigroup P X t k) := by
  obtain ⟨e, hb⟩ := scale_eq k K hK
  have h := EE.sg_meas M P B X hX _ (hk.div_const (K + 1)) hb t
  have e2 : semigroup P X t k = fun y => (K + 1) * semigroup P X t (fun y => k y / (K + 1)) y := by
    funext y; conv_lhs => rw [e]
    exact EE.sg_smul P X _ _ t y
  rw [e2]; exact h.const_mul _

lemma sg_bound_K (P : Measure Ω) [IsProbabilityMeasure P] (X : E d → ℝ≥0 → Ω → E d)
    (k : E d → ℝ) (K : ℝ) (hK : ∀ y, |k y| ≤ K) (t : ℝ≥0) (x : E d) :
    |semigroup P X t k x| ≤ K := by
  unfold semigroup
  have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => k (X x t ω)) (C := K)
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hK _)
  simpa [Real.norm_eq_abs] using this

lemma sg_lip (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (k : E d → ℝ) (hk : Measurable k) (K : ℝ) (hK : ∀ y, |k y| ≤ K)
    (Lk : ℝ) (hLk : 0 ≤ Lk) (hkL : ∀ y z, |k y - k z| ≤ Lk * ‖y - z‖) (s : ℝ≥0) (x y : E d) :
    |semigroup P X s k x - semigroup P X s k y| ≤ Lk * Real.exp (M.Cop * s) * ‖x - y‖ := by
  haveI : IsProbabilityMeasure P := hX.1
  have hm : ∀ z, Measurable fun ω => k (X z s ω) := fun z => hk.comp (EE.X_meas M P B X hX z s)
  have hi : ∀ z, Integrable (fun ω => k (X z s ω)) P := fun z =>
    Integrable.mono' (integrable_const K) (hm z).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hK _)
  unfold semigroup
  rw [← integral_sub (hi x) (hi y)]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _)
    (integrable_const (Lk * Real.exp (M.Cop * s) * ‖x - y‖))
    (Eventually.of_forall fun ω => ?_)).trans (by simp)
  dsimp only
  have hf := IM4.flow_lip M B X hX.2.2 x y ω s s.2
  rw [Real.toNNReal_coe] at hf
  calc |k (X x s ω) - k (X y s ω)| ≤ Lk * ‖X x s ω - X y s ω‖ := hkL _ _
    _ ≤ Lk * (‖x - y‖ * Real.exp (M.Cop * s)) := mul_le_mul_of_nonneg_left hf hLk
    _ = _ := by ring

/-- Choice of the small time `T₀`. -/
lemma T0_exists (C₂ L : ℝ) (hC : 0 ≤ C₂) (hL : 0 ≤ L) :
    ∃ T₀ : ℝ≥0, 0 < T₀ ∧ T₀ ≤ 1 ∧ C₂ * T₀ * Real.exp (L * T₀) ≤ 1 / 2 := by
  set T : ℝ := min 1 (1 / (2 * (C₂ + 1) * Real.exp L)) with hT
  have hT0 : 0 < T := lt_min one_pos (by positivity)
  refine ⟨⟨T, hT0.le⟩, hT0, ?_, ?_⟩
  · show T ≤ 1; exact min_le_left _ _
  show C₂ * T * Real.exp (L * T) ≤ 1 / 2
  have h1 : Real.exp (L * T) ≤ Real.exp L :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left (1:ℝ) (1 / (2 * (C₂ + 1) * Real.exp L))])
  have h2 : T ≤ 1 / (2 * (C₂ + 1) * Real.exp L) := min_le_right _ _
  have he : 0 < Real.exp L := Real.exp_pos _
  calc C₂ * T * Real.exp (L * T) ≤ (C₂ + 1) * (1 / (2 * (C₂ + 1) * Real.exp L)) * Real.exp L := by
        gcongr; linarith
    _ = 1 / 2 := by field_simp

end GPhNGIDiffusion.OccupationCLT.GB


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.GB

open GPhNGIDiffusion.OccupationCLT GPhNGIDiffusion.OccupationCLT.MK

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Small-time Lipschitz bound `Lip(P_s k) ≤ 4 ‖k‖∞ ‖σ⁻¹‖ / √s` for bounded Lipschitz `k`
(doubling bootstrap). -/
theorem lip_bootstrap (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (A : E d ≃L[ℝ] E d)
    (hA : ∀ v, A v = mat M.σ v) :
    ∃ T₀ : ℝ≥0, 0 < T₀ ∧ ∀ k : E d → ℝ, Measurable k → ∀ K : ℝ, (∀ y, |k y| ≤ K) →
      ∀ Lk : ℝ, 0 ≤ Lk → (∀ y z, |k y - k z| ≤ Lk * ‖y - z‖) →
      ∀ s : ℝ≥0, 0 < s → s ≤ T₀ → ∀ x y : E d,
        |semigroup P X s k x - semigroup P X s k y| ≤
          4 * K * ‖(A.symm : E d →L[ℝ] E d)‖ / Real.sqrt s * ‖x - y‖ := by
  haveI : IsProbabilityMeasure P := hX.1
  have hL := IM4.Cop_nonneg M
  set C₁ := ‖(A.symm : E d →L[ℝ] E d)‖ with hC₁
  set C₂ := M.Cop * ‖mat M.σ‖ * C₁ with hC₂
  have hC₁0 : 0 ≤ C₁ := norm_nonneg _
  have hC₂0 : 0 ≤ C₂ := by positivity
  obtain ⟨T₀, hT₀, hT₀1, hT₀s⟩ := T0_exists C₂ M.Cop hC₂0 hL
  refine ⟨T₀, hT₀, fun k hk K hK Lk hLk hkL => ?_⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  set β := Lk * Real.exp (M.Cop * T₀) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have claim : ∀ n : ℕ, ∀ s : ℝ≥0, 0 < s → s ≤ T₀ → ∀ x y : E d,
      |semigroup P X s k x - semigroup P X s k y| ≤
        (4 * K * C₁ / Real.sqrt s + (1 / 4 : ℝ) ^ n * β) * ‖x - y‖ := by
    intro n
    induction n with
    | zero =>
      intro s hs hsT x y
      refine (sg_lip M P B X hX k hk K hK Lk hLk hkL s x y).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [pow_zero, one_mul]
      have : Lk * Real.exp (M.Cop * s) ≤ β := by
        rw [hβ]; gcongr
      have h0 : 0 ≤ 4 * K * C₁ / Real.sqrt s := by positivity
      linarith
    | succ n ih =>
      intro s hs hsT x y
      set h : ℝ≥0 := s / 2 with hh
      have hh0 : 0 < h := by positivity
      have hhT : h ≤ T₀ := by
        rw [hh]; exact (div_le_self zero_le (by norm_num)).trans hsT
      have hhs : h + h = s := by rw [hh]; exact add_halves s
      set k' := semigroup P X h k with hk'
      have hk'm : Measurable k' := sg_meas_K M P B X hX k hk K hK h
      have hk'K : ∀ y, |k' y| ≤ K := fun y => sg_bound_K P X k K hK h y
      set L' := 4 * K * C₁ / Real.sqrt h + (1 / 4 : ℝ) ^ n * β with hL'
      have hL'0 : 0 ≤ L' := by positivity
      have hk'L : ∀ y z, |k' y - k' z| ≤ L' * ‖y - z‖ := ih h hh0 hhT
      have e : ∀ z, semigroup P X s k z = semigroup P X h k' z := by
        intro z; rw [← hhs]; exact sg_add_K M P B X hX k hk K hK z h h
      rw [e x, e y]
      have h1 := onestep M P B X hX A hA h hh0 k' hk'm K hk'K L' hL'0 hk'L y (x - y)
      rw [add_sub_cancel] at h1
      refine h1.trans ?_
      have hAu : ‖A.symm (x - y)‖ ≤ C₁ * ‖x - y‖ := (A.symm : E d →L[ℝ] E d).le_opNorm _
      have hhr : (h : ℝ) = s / 2 := by rw [hh]; push_cast; ring
      have hs' : (0:ℝ) < s := hs
      have hsq : Real.sqrt h = Real.sqrt s / Real.sqrt 2 := by
        rw [hhr, Real.sqrt_div hs'.le]
      have hsq2 : (1:ℝ) < Real.sqrt 2 := by
        rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hsq2' : Real.sqrt 2 ≤ 2 := by
        rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] ]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs'
      have hsmall : C₂ * h * Real.exp (M.Cop * h) ≤ 1 / 4 := by
        have h2 : (h : ℝ) ≤ T₀ / 2 := by rw [hhr]; have : (s:ℝ) ≤ T₀ := hsT; linarith
        have h3 : Real.exp (M.Cop * h) ≤ Real.exp (M.Cop * T₀) := by
          gcongr
        calc C₂ * h * Real.exp (M.Cop * h) ≤ C₂ * (T₀ / 2) * Real.exp (M.Cop * T₀) := by gcongr
          _ = (C₂ * T₀ * Real.exp (M.Cop * T₀)) / 2 := by ring
          _ ≤ (1 / 2) / 2 := by gcongr
          _ = 1 / 4 := by norm_num
      have hterm2 : L' * (M.Cop * h * (‖mat M.σ‖ * ‖A.symm (x - y)‖ * Real.exp (M.Cop * h))) ≤
          L' / 4 * ‖x - y‖ := by
        have : M.Cop * h * (‖mat M.σ‖ * ‖A.symm (x - y)‖ * Real.exp (M.Cop * h)) ≤
            (C₂ * h * Real.exp (M.Cop * h)) * ‖x - y‖ := by
          rw [hC₂]
          have hmono : ‖A.symm (x - y)‖ ≤ C₁ * ‖x - y‖ := hAu
          calc M.Cop * h * (‖mat M.σ‖ * ‖A.symm (x - y)‖ * Real.exp (M.Cop * h))
              ≤ M.Cop * h * (‖mat M.σ‖ * (C₁ * ‖x - y‖) * Real.exp (M.Cop * h)) := by gcongr
            _ = _ := by ring
        calc _ ≤ L' * ((C₂ * h * Real.exp (M.Cop * h)) * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left this hL'0
          _ ≤ L' * ((1 / 4) * ‖x - y‖) := by gcongr
          _ = _ := by ring
      have hterm1 : K * ‖A.symm (x - y)‖ / Real.sqrt h ≤
          Real.sqrt 2 * K * C₁ / Real.sqrt s * ‖x - y‖ := by
        rw [hsq]
        rw [div_div_eq_mul_div]
        calc K * ‖A.symm (x - y)‖ * Real.sqrt 2 / Real.sqrt s
            ≤ K * (C₁ * ‖x - y‖) * Real.sqrt 2 / Real.sqrt s := by gcongr
          _ = _ := by ring
      have hL'e : L' / 4 = Real.sqrt 2 * K * C₁ / Real.sqrt s + (1 / 4 : ℝ) ^ (n + 1) * β := by
        rw [hL', hsq, pow_succ]
        field_simp
      calc K * ‖A.symm (x - y)‖ / Real.sqrt h +
            L' * (M.Cop * h * (‖mat M.σ‖ * ‖A.symm (x - y)‖ * Real.exp (M.Cop * h)))
          ≤ Real.sqrt 2 * K * C₁ / Real.sqrt s * ‖x - y‖ + L' / 4 * ‖x - y‖ :=
            add_le_add hterm1 hterm2
        _ = (2 * Real.sqrt 2 * K * C₁ / Real.sqrt s + (1 / 4 : ℝ) ^ (n + 1) * β) * ‖x - y‖ := by
            rw [hL'e]; ring
        _ ≤ (4 * K * C₁ / Real.sqrt s + (1 / 4 : ℝ) ^ (n + 1) * β) * ‖x - y‖ := by
            gcongr
            nlinarith
  intro s hs hsT x y
  have ht : Tendsto (fun n : ℕ => (4 * K * C₁ / Real.sqrt s + (1 / 4 : ℝ) ^ n * β) * ‖x - y‖)
      atTop (𝓝 ((4 * K * C₁ / Real.sqrt s + 0 * β) * ‖x - y‖)) :=
    ((tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)).mul_const β)).mul_const _)
  rw [zero_mul, add_zero] at ht
  exact ge_of_tendsto' ht fun n => claim n s hs hsT x y

end GPhNGIDiffusion.OccupationCLT.GB


open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal Convolution

namespace GPhNGIDiffusion.OccupationCLT.MO

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

/-- The mollifier bumps with radii `1/(n+1) < 2/(n+1)`. -/
noncomputable def bump (n : ℕ) : ContDiffBump (0 : E d) :=
  ⟨1 / (n + 1), 2 / (n + 1), by positivity, by
    apply div_lt_div_of_pos_right (by norm_num) (by positivity)⟩

noncomputable def moll (h : E d → ℝ) (n : ℕ) : E d → ℝ :=
  ((bump (d := d) n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h

lemma loc_int (h : E d → ℝ) (hm : Measurable h) (K : ℝ) (hK : ∀ y, |h y| ≤ K) :
    LocallyIntegrable h volume :=
  (locallyIntegrable_const K).mono hm.aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hK y).trans (le_abs_self K))

lemma moll_tendsto (h : E d → ℝ) (hm : Measurable h) (K : ℝ) (hK : ∀ y, |h y| ≤ K) :
    ∀ᵐ y ∂(volume : Measure (E d)), Tendsto (fun n => moll h n y) atTop (𝓝 (h y)) := by
  refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) ?_ ?_
    (loc_int h hm K hK)
  · show Tendsto (fun n : ℕ => (2:ℝ) / (n + 1)) atTop (𝓝 0)
    have h2 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
    rw [mul_zero] at h2
    exact h2.congr fun n => by ring
  · exact Eventually.of_forall fun n => by
      show (2:ℝ) / (n + 1) ≤ 2 * (1 / (n + 1)); rw [mul_one_div]

lemma moll_bound (h : E d → ℝ) (hm : Measurable h) (K : ℝ) (hK : ∀ y, |h y| ≤ K) (n : ℕ)
    (y : E d) : |moll h n y| ≤ K := by
  set φ := (bump (d := d) n).normed volume with hφ
  have hφi : Integrable φ volume := (bump n).integrable_normed
  have hφ0 : ∀ t, 0 ≤ φ t := fun t => (bump n).nonneg_normed t
  rw [moll, convolution_lsmul]
  have hint : Integrable (fun t => K * φ t) volume := hφi.const_mul K
  calc |∫ t, φ t • h (y - t)| ≤ ∫ t, |φ t • h (y - t)| := abs_integral_le_integral_abs
    _ ≤ ∫ t, K * φ t := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun t => abs_nonneg _) hint
          (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [smul_eq_mul, abs_mul, abs_of_nonneg (hφ0 t), mul_comm]
        exact mul_le_mul_of_nonneg_right (hK _) (hφ0 t)
    _ = K := by rw [integral_const_mul, hφ, (bump n).integral_normed, mul_one]

lemma moll_lip (h : E d → ℝ) (hm : Measurable h) (K : ℝ) (hK : ∀ y, |h y| ≤ K) (n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y z, |moll h n y - moll h n z| ≤ L * ‖y - z‖ := by
  set φ := (bump (d := d) n).normed volume with hφ
  have hcs : HasCompactSupport φ := (bump n).hasCompactSupport_normed
  have hcd : ContDiff ℝ 1 φ := (bump n).contDiff_normed
  have hli := loc_int h hm K hK
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  set D := fderiv ℝ φ with hD
  have hDc : Continuous D := hcd.continuous_fderiv (by norm_num)
  have hDs : HasCompactSupport D := hcs.fderiv (𝕜 := ℝ)
  have hDi : Integrable (fun t => ‖D t‖) volume :=
    (hDc.norm.integrable_of_hasCompactSupport hDs.norm)
  refine ⟨K * ∫ t, ‖D t‖, by positivity, fun y z => ?_⟩
  have hder : ∀ x, HasFDerivAt (moll h n)
      ((D ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL (E d), volume] h) x) x := fun x =>
    hcs.hasFDerivAt_convolution_left _ hcd hli x
  have hbd : ∀ x, ‖fderiv ℝ (moll h n) x‖ ≤ K * ∫ t, ‖D t‖ := by
    intro x
    rw [(hder x).fderiv, convolution_def]
    have hpt : ∀ t, ‖((ContinuousLinearMap.lsmul ℝ ℝ).precompL (E d)) (D t) (h (x - t))‖ ≤
        K * ‖D t‖ := by
      intro t
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      have h1 := (ContinuousLinearMap.norm_precompL_le (E d)
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)).trans
        (ContinuousLinearMap.opNorm_lsmul_le (𝕜 := ℝ) (R := ℝ) (E := ℝ))
      have h2 : ‖h (x - t)‖ ≤ K := by rw [Real.norm_eq_abs]; exact hK _
      calc _ ≤ 1 * ‖D t‖ * K := by gcongr
        _ = K * ‖D t‖ := by ring
    calc ‖∫ t, ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (E d)) (D t) (h (x - t))‖
        ≤ ∫ t, K * ‖D t‖ := norm_integral_le_of_norm_le (hDi.const_mul K)
          (Eventually.of_forall hpt)
      _ = K * ∫ t, ‖D t‖ := integral_const_mul _ _
  have hdiff : ∀ x ∈ (univ : Set (E d)), DifferentiableAt ℝ (moll h n) x := fun x _ =>
    (hder x).differentiableAt
  have := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff (fun x _ => hbd x) convex_univ
    (mem_univ z) (mem_univ y)
  rw [Real.norm_eq_abs] at this
  exact this

lemma moll_meas (h : E d → ℝ) (hm : Measurable h) (K : ℝ) (hK : ∀ y, |h y| ≤ K) (n : ℕ) :
    Measurable (moll h n) := by
  obtain ⟨L, -, hL⟩ := moll_lip h hm K hK n
  have : Continuous (moll h n) := by
    refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun y z => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    exact (hL y z).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (norm_nonneg _))
  exact this.measurable

end GPhNGIDiffusion.OccupationCLT.MO


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.GB

open GPhNGIDiffusion.OccupationCLT GPhNGIDiffusion.OccupationCLT.MK

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- `P_s h_n → P_s h` pointwise, for mollified `h_n` (uses the density bound). -/
lemma sg_moll_tendsto (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (h : E d → ℝ) (hm : Measurable h)
    (K : ℝ) (hK : ∀ y, |h y| ≤ K) (s : ℝ≥0) (hs : 0 < s) (z : E d) :
    Tendsto (fun n => semigroup P X s (MO.moll h n) z) atTop (𝓝 (semigroup P X s h z)) := by
  haveI : IsProbabilityMeasure P := hX.1
  have hXm : Measurable (X z s) := EE.X_meas M P B X hX z s
  obtain ⟨C, -, hC⟩ := law_density_bound M P B X hX s hs
  have hac : P.map (X z s) ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
    have := hC z S hS
    rw [h0, mul_zero] at this
    exact le_antisymm this (zero_le)
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => MO.moll h n (X z s ω)) atTop (𝓝 (h (X z s ω))) :=
    ae_of_ae_map hXm.aemeasurable (hac.ae_le (MO.moll_tendsto h hm K hK))
  unfold semigroup
  refine tendsto_integral_of_dominated_convergence (fun _ => K) (fun n => ?_)
    (integrable_const K) (fun n => Eventually.of_forall fun ω => ?_) hae
  · exact ((MO.moll_meas h hm K hK n).comp hXm).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact MO.moll_bound h hm K hK n _

theorem semigroup_lipschitz_proof (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) :
    ∃ C T₀ : ℝ, 0 < C ∧ 0 < T₀ ∧ ∀ h : E d → ℝ, Measurable h → ∀ K : ℝ, (∀ y, |h y| ≤ K) →
      ∀ t : ℝ≥0, 0 < t → ∀ x y : E d,
        |semigroup P X t h x - semigroup P X t h y| ≤
          C * K / Real.sqrt (min (t : ℝ) T₀) * ‖x - y‖ := by
  haveI : IsProbabilityMeasure P := hX.1
  obtain ⟨A, hA⟩ := MN.sigma_equiv M
  obtain ⟨T₀, hT₀, hboot⟩ := lip_bootstrap M P B X hX A hA
  set C₁ := ‖(A.symm : E d →L[ℝ] E d)‖ with hC₁
  have hC₁0 : 0 ≤ C₁ := norm_nonneg _
  -- small times, bounded measurable `h`
  have small : ∀ h : E d → ℝ, Measurable h → ∀ K : ℝ, (∀ y, |h y| ≤ K) →
      ∀ s : ℝ≥0, 0 < s → s ≤ T₀ → ∀ x y : E d,
        |semigroup P X s h x - semigroup P X s h y| ≤ 4 * K * C₁ / Real.sqrt s * ‖x - y‖ := by
    intro h hm K hK s hs hsT x y
    have hn : ∀ n, |semigroup P X s (MO.moll h n) x - semigroup P X s (MO.moll h n) y| ≤
        4 * K * C₁ / Real.sqrt s * ‖x - y‖ := by
      intro n
      obtain ⟨L, hL0, hL⟩ := MO.moll_lip h hm K hK n
      exact hboot _ (MO.moll_meas h hm K hK n) K (MO.moll_bound h hm K hK n) L hL0 hL s hs hsT x y
    have ht := ((sg_moll_tendsto M P B X hX h hm K hK s hs x).sub
      (sg_moll_tendsto M P B X hX h hm K hK s hs y)).abs
    exact le_of_tendsto' ht hn
  refine ⟨4 * C₁ + 1, T₀, by positivity, hT₀, fun h hm K hK t ht x y => ?_⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hcoef : ∀ r : ℝ, 0 < r → 4 * K * C₁ / Real.sqrt r ≤ (4 * C₁ + 1) * K / Real.sqrt r := by
    intro r hr
    have : 4 * K * C₁ ≤ (4 * C₁ + 1) * K := by nlinarith
    exact div_le_div_of_nonneg_right this (Real.sqrt_nonneg r)
  rcases le_or_gt t T₀ with htT | htT
  · have hmin : min (t : ℝ) T₀ = t := min_eq_left (by exact_mod_cast htT)
    rw [hmin]
    exact (small h hm K hK t ht htT x y).trans
      (mul_le_mul_of_nonneg_right (hcoef t ht) (norm_nonneg _))
  · have hmin : min (t : ℝ) T₀ = T₀ := min_eq_right (by exact_mod_cast htT.le)
    rw [hmin]
    have hsplit : t = T₀ + (t - T₀) := (add_tsub_cancel_of_le htT.le).symm
    set k := semigroup P X (t - T₀) h with hk
    have hkm : Measurable k := sg_meas_K M P B X hX h hm K hK _
    have hkK : ∀ y, |k y| ≤ K := fun y => sg_bound_K P X h K hK _ y
    have e : ∀ z, semigroup P X t h z = semigroup P X T₀ k z := by
      intro z; rw [hsplit]; exact sg_add_K M P B X hX h hm K hK z T₀ (t - T₀)
    rw [e x, e y]
    exact (small k hkm K hkK T₀ hT₀ le_rfl x y).trans
      (mul_le_mul_of_nonneg_right (hcoef T₀ hT₀) (norm_nonneg _))

end GPhNGIDiffusion.OccupationCLT.GB

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem solution {d : ℕ} (M : GPhNGIDiffusion.OccupationCLT.Model d) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → GPhNGIDiffusion.OccupationCLT.E d)
    (X : GPhNGIDiffusion.OccupationCLT.E d → ℝ≥0 → Ω → GPhNGIDiffusion.OccupationCLT.E d)
    (hX : GPhNGIDiffusion.OccupationCLT.IsDiffusion M P B X) :
    ∃ C T₀ : ℝ, 0 < C ∧ 0 < T₀ ∧ ∀ h : GPhNGIDiffusion.OccupationCLT.E d → ℝ, Measurable h →
      ∀ K : ℝ, (∀ y, |h y| ≤ K) →
      ∀ t : ℝ≥0, 0 < t → ∀ x y : GPhNGIDiffusion.OccupationCLT.E d,
        |GPhNGIDiffusion.OccupationCLT.semigroup P X t h x -
          GPhNGIDiffusion.OccupationCLT.semigroup P X t h y| ≤
          C * K / Real.sqrt (min (t : ℝ) T₀) * ‖x - y‖ :=
  GPhNGIDiffusion.OccupationCLT.GB.semigroup_lipschitz_proof M P B X hX
