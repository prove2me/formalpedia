-- Prove2me | solution 1 for AMPLowDeg.RankOne.vanish_aux
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:46:38.838771+00:00
-- url     : https://prove2.me/submissions/3ae035bb-4f04-4d45-ba03-6a4ac29d61d5

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib
import Theorems.hex_20.hex_7c.Thm_AMPLowDeg_RankOne_post_regular
import Theorems.hex_e3.hex_b6.Thm_AMPLowDeg_RankOne_fcum_indep
import Theorems.hex_df.hex_2a.Thm_AMPLowDeg_RankOne_aaux_chan
open MeasureTheory ProbabilityTheory
open Classical
namespace AMPLD_FA
open AMPLowDeg.RankOne

theorem lintegral_pi_prod {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → ℝ → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc _ = ∫⁻ x : ℝ × (Fin n → ℝ), f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i)
            ∂((μ 0).prod (Measure.pi (fun i ↦ μ i.succ))) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
            (MeasurableEquiv.measurableEmbedding _)]
          simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
            Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      _ = (∫⁻ x, f 0 x ∂μ 0) * ∏ i : Fin n, ∫⁻ x, f (Fin.succ i) x ∂(μ i.succ) := by
          rw [lintegral_prod_mul (f := f 0) (g := fun y : Fin n → ℝ => ∏ i, f i.succ (y i))
            (hf 0).aemeasurable
            (Finset.measurable_prod _ (fun i _ => (hf _).comp (measurable_pi_apply i))).aemeasurable,
            ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf _)]
      _ = _ := by rw [Fin.prod_univ_succ]

theorem pi_withDensity {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → ℝ → ENNReal) (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x => ∏ i, f i (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have : ((Set.univ.pi s).indicator fun x => ∏ i, f i (x i)) =
      fun x => ∏ i, (s i).indicator (f i) (x i) := by
    ext x
    by_cases h : ∀ i, x i ∈ s i
    · rw [Set.indicator_of_mem (by simpa [Set.mem_univ_pi] using h)]
      exact Finset.prod_congr rfl (fun i _ => (Set.indicator_of_mem (h i) _).symm)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [Set.indicator_of_notMem (by simp; exact ⟨i, hi⟩)]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [this, lintegral_pi_prod μ _ (fun i => (hf i).indicator (hs i))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [withDensity_apply _ (hs i), lintegral_indicator (hs i)]

theorem gauss_shift (s : ℝ) (hs : 0 < s) (t : ℝ) :
    gaussianReal (s * t) s.toNNReal = (gaussianReal 0 s.toNNReal).withDensity
      (fun h => ENNReal.ofReal (Real.exp (h * t - s * t ^ 2 / 2))) := by
  have hv : s.toNNReal ≠ 0 := by simp [hs]
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  ext h
  simp only [Pi.mul_apply, gaussianPDF_def, gaussianPDFReal_def, Real.coe_toNNReal _ hs.le]
  rw [← ENNReal.ofReal_mul (by positivity)]
  rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
  congr 3
  field_simp
  ring

theorem gauss_affine (s : ℝ) (hs : 0 < s) (t : ℝ) :
    (gaussianReal 0 1).map (fun z => s * t + Real.sqrt s * z) = gaussianReal (s * t) s.toNNReal := by
  have : (fun z : ℝ => s * t + Real.sqrt s * z) = (fun y => s * t + y) ∘ (fun z => Real.sqrt s * z) := rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 1
  · ring
  · ext; simp [Real.sq_sqrt hs.le, hs.le]

theorem integrable_abs_pow_gauss (p : ℕ) :
    Integrable (fun x : ℝ => |x| ^ p) (gaussianReal 0 1) := by
  simpa [Real.norm_eq_abs] using
    (memLp_id_gaussianReal' (μ := 0) (v := 1) (p : ENNReal) (by simp)).integrable_norm_pow'

theorem integrable_one_add_abs_pow (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ p : ℕ, Integrable (fun x => |x| ^ p) μ) (M : ℕ) :
    Integrable (fun x : ℝ => (1 + |x|) ^ M) μ := by
  have : (fun x : ℝ => (1 + |x|) ^ M) =
      fun x => ∑ k ∈ Finset.range (M + 1), |x| ^ k * (M.choose k : ℝ) := by
    ext x; rw [add_comm, add_pow]; simp
  rw [this]
  exact integrable_finsetSum _ (fun k _ => (hμ k).mul_const _)

theorem one_le_prod_one_add {n : ℕ} (θ : Fin n → ℝ) (S : Finset (Fin n)) :
    1 ≤ ∏ i ∈ S, (1 + |θ i|) := by
  calc (1 : ℝ) = ∏ i ∈ S, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one)
        (fun i _ => by linarith [abs_nonneg (θ i)])

theorem one_add_norm_le_prod {n : ℕ} (θ : Fin n → ℝ) : 1 + ‖θ‖ ≤ ∏ i, (1 + |θ i|) := by
  have hP := one_le_prod_one_add θ Finset.univ
  have : ‖θ‖ ≤ ∏ i, (1 + |θ i|) - 1 := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 (fun i => ?_)
    rw [Real.norm_eq_abs, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have h2 := one_le_prod_one_add θ (Finset.univ.erase i)
    nlinarith [abs_nonneg (θ i)]
  linarith

theorem integrable_poly_pi {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ p : ℕ, Integrable (fun x => |x| ^ p) μ) (M : ℕ) :
    Integrable (fun θ : Fin n → ℝ => (1 + ‖θ‖) ^ M) (Measure.pi fun _ => μ) := by
  refine Integrable.mono' (Integrable.fintype_prod (f := fun _ x => (1 + |x|) ^ M)
    (fun _ => integrable_one_add_abs_pow μ hμ M))
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ (fun θ => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Finset.prod_pow]
  exact pow_le_pow_left₀ (by positivity) (one_add_norm_le_prod θ) M

noncomputable def rho {n : ℕ} (s : ℝ) (θ h : Fin n → ℝ) : ℝ :=
  ∏ i, Real.exp (h i * θ i - s * θ i ^ 2 / 2)

theorem rho_pos {n : ℕ} (s : ℝ) (θ h : Fin n → ℝ) : 0 < rho s θ h :=
  Finset.prod_pos (fun _ _ => Real.exp_pos _)

theorem measurable_rho {n : ℕ} (s : ℝ) :
    Measurable (fun x : (Fin n → ℝ) × (Fin n → ℝ) => rho s x.1 x.2) := by
  unfold rho
  exact Finset.measurable_prod _ (fun i _ => by fun_prop)

theorem map_gauss_shift {n : ℕ} (s : ℝ) (hs : 0 < s) (θ : Fin n → ℝ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun z i => s * θ i + Real.sqrt s * z i) =
      (Measure.pi fun _ : Fin n => gaussianReal 0 s.toNNReal).withDensity
        (fun h => ENNReal.ofReal (rho s θ h)) := by
  haveI : ∀ i : Fin n, SigmaFinite ((gaussianReal 0 1).map (fun z => s * θ i + Real.sqrt s * z)) :=
    fun i => by rw [gauss_affine s hs]; infer_instance
  rw [Measure.pi_map_pi (f := fun i z => s * θ i + Real.sqrt s * z) (fun i => by fun_prop)]
  simp_rw [gauss_affine s hs, gauss_shift s hs]
  haveI : ∀ i : Fin n, SigmaFinite ((gaussianReal 0 s.toNNReal).withDensity
      (fun h => ENNReal.ofReal (Real.exp (h * θ i - s * θ i ^ 2 / 2)))) :=
    fun i => by rw [← gauss_shift s hs]; infer_instance
  rw [pi_withDensity _ _ (fun i => by fun_prop)]
  congr 1
  ext h
  unfold rho
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]

theorem measurable_T {n : ℕ} (s : ℝ) :
    Measurable (fun w : (Fin n → ℝ) × (Fin n → ℝ) => (w.1, Hfield s w)) := by
  unfold Hfield; fun_prop

theorem chanLaw_map {n : ℕ} (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) :
    (chanLaw π n).map (fun w => (w.1, Hfield s w)) =
      ((Measure.pi fun _ : Fin n => π).prod
        (Measure.pi fun _ : Fin n => gaussianReal 0 s.toNNReal)).withDensity
        (fun x => ENNReal.ofReal (rho s x.1 x.2)) := by
  ext B hB
  rw [Measure.map_apply (measurable_T s) hB, withDensity_apply _ hB, chanLaw,
    Measure.prod_apply (measurable_T s hB), ← lintegral_indicator hB,
    lintegral_prod _ ((measurable_rho s).ennreal_ofReal.indicator hB).aemeasurable]
  refine lintegral_congr (fun θ => ?_)
  have hm : Measurable (fun z : Fin n → ℝ => fun i => s * θ i + Real.sqrt s * z i) := by fun_prop
  have : (Prod.mk θ ⁻¹' ((fun w => (w.1, Hfield s w)) ⁻¹' B)) =
      (fun z => fun i => s * θ i + Real.sqrt s * z i) ⁻¹' (Prod.mk θ ⁻¹' B) := rfl
  rw [this, ← Measure.map_apply hm (measurable_prodMk_left hB), map_gauss_shift s hs θ,
    withDensity_apply _ (measurable_prodMk_left hB),
    ← lintegral_indicator (measurable_prodMk_left hB)]
  rfl

theorem integral_chan {n : ℕ} (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s)
    (f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (hf : Measurable f) :
    ∫ w, f (w.1, Hfield s w) ∂(chanLaw π n) =
      ∫ x, rho s x.1 x.2 * f x ∂((Measure.pi fun _ : Fin n => π).prod
        (Measure.pi fun _ : Fin n => gaussianReal 0 s.toNNReal)) := by
  rw [← integral_map (measurable_T s).aemeasurable hf.aestronglyMeasurable, chanLaw_map π s hs,
    integral_withDensity_eq_integral_toReal_smul (measurable_rho s).ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (ae_of_all _ (fun x => ?_))
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (rho_pos s x.1 x.2).le]

theorem integrable_chan {n : ℕ} (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s)
    (f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (hf : Measurable f) :
    Integrable (fun w => f (w.1, Hfield s w)) (chanLaw π n) ↔
      Integrable (fun x => rho s x.1 x.2 * f x) ((Measure.pi fun _ : Fin n => π).prod
        (Measure.pi fun _ : Fin n => gaussianReal 0 s.toNNReal)) := by
  rw [show (fun w => f (w.1, Hfield s w)) = f ∘ (fun w => (w.1, Hfield s w)) from rfl,
    ← integrable_map_measure hf.aestronglyMeasurable (measurable_T s).aemeasurable,
    chanLaw_map π s hs, integrable_withDensity_iff (measurable_rho s).ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  refine integrable_congr (ae_of_all _ (fun x => ?_))
  simp only [ENNReal.toReal_ofReal (rho_pos s x.1 x.2).le, mul_comm]

theorem exp_le_bd (s : ℝ) (hs : 0 < s) (h x : ℝ) :
    Real.exp (h * x - s * x ^ 2 / 2) ≤ Real.exp (h ^ 2 / (2 * s)) := by
  apply Real.exp_le_exp.mpr
  have e : h ^ 2 / (2 * s) - (h * x - s * x ^ 2 / 2) = (h - s * x) ^ 2 / (2 * s) := by
    field_simp; ring
  have : 0 ≤ (h - s * x) ^ 2 / (2 * s) := by positivity
  linarith

theorem integrable_expw (π : Measure ℝ) [IsFiniteMeasure π] (s : ℝ) (hs : 0 < s) (h : ℝ) :
    Integrable (fun x => Real.exp (h * x - s * x ^ 2 / 2)) π :=
  (integrable_const (Real.exp (h ^ 2 / (2 * s)))).mono' (by fun_prop)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact exp_le_bd s hs h x)

theorem Zpart_pos (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (h : ℝ) :
    0 < Zpart π s h :=
  integral_exp_pos (integrable_expw π s hs h)

theorem post_prob (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (h : ℝ) :
    IsProbabilityMeasure (post π s h) := by
  constructor
  have h1 : ∫ x, Real.exp (h * x - s * x ^ 2 / 2) / Zpart π s h ∂π = 1 := by
    rw [integral_div]; exact div_self (Zpart_pos π s hs h).ne'
  rw [post, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_expw π s hs h).div_const _)
      (ae_of_all _ fun x => by
        simp only [Pi.zero_apply]; exact div_nonneg (Real.exp_pos _).le (Zpart_pos π s hs h).le),
    h1, ENNReal.ofReal_one]

theorem pi_post {n : ℕ} (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s)
    (h : Fin n → ℝ) :
    Measure.pi (fun i => post π s (h i)) = (Measure.pi fun _ : Fin n => π).withDensity
      (fun θ => ENNReal.ofReal (rho s θ h / ∏ i, Zpart π s (h i))) := by
  have : ∀ i, SigmaFinite (π.withDensity (fun x => ENNReal.ofReal
      (Real.exp (h i * x - s * x ^ 2 / 2) / Zpart π s (h i)))) := fun i => by
    have := post_prob π s hs (h i); unfold post at this; infer_instance
  rw [show (fun i => post π s (h i)) = fun i => π.withDensity (fun x => ENNReal.ofReal
      (Real.exp (h i * x - s * x ^ 2 / 2) / Zpart π s (h i))) from rfl,
    pi_withDensity _ _ (fun i => by fun_prop)]
  congr 1
  ext θ
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => div_nonneg (Real.exp_pos _).le
    (Zpart_pos π s hs (h i)).le), Finset.prod_div_distrib]
  rfl

theorem integral_rho {n : ℕ} (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (h : Fin n → ℝ) :
    ∫ θ, rho s θ h ∂(Measure.pi fun _ : Fin n => π) = ∏ i, Zpart π s (h i) := by
  unfold rho
  exact integral_fintype_prod_eq_prod (fun i x => Real.exp (h i * x - s * x ^ 2 / 2))

theorem measurable_rho_left {n : ℕ} (s : ℝ) (h : Fin n → ℝ) :
    Measurable (fun θ : Fin n → ℝ => rho s θ h) :=
  (measurable_rho s).comp (measurable_id.prodMk measurable_const)

theorem integral_pi_post {n : ℕ} (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s)
    (g : (Fin n → ℝ) → ℝ) (h : Fin n → ℝ) :
    ∫ θ, g θ ∂(Measure.pi fun i => post π s (h i)) =
      (∫ θ, rho s θ h * g θ ∂(Measure.pi fun _ : Fin n => π)) / ∏ i, Zpart π s (h i) := by
  have hZ : 0 < ∏ i, Zpart π s (h i) := Finset.prod_pos (fun i _ => Zpart_pos π s hs (h i))
  rw [pi_post π s hs h, integral_withDensity_eq_integral_toReal_smul
    ((measurable_rho_left s h).div_const _).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)), ← integral_div]
  refine integral_congr_ae (ae_of_all _ (fun θ => ?_))
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (rho_pos s θ h).le hZ.le)]
  ring

theorem norm_Hfield_le {n : ℕ} (s : ℝ) (hs : 0 < s) (w : (Fin n → ℝ) × (Fin n → ℝ)) :
    1 + ‖Hfield s w‖ ≤ (1 + s + Real.sqrt s) * ((1 + ‖w.1‖) * (1 + ‖w.2‖)) := by
  have hsq := Real.sqrt_nonneg s
  have h1 : ‖Hfield s w‖ ≤ s * ‖w.1‖ + Real.sqrt s * ‖w.2‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => ?_)
    unfold Hfield
    rw [Real.norm_eq_abs]
    calc |s * w.1 i + Real.sqrt s * w.2 i| ≤ |s * w.1 i| + |Real.sqrt s * w.2 i| := abs_add_le _ _
      _ = s * |w.1 i| + Real.sqrt s * |w.2 i| := by
          rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_nonneg hsq]
      _ ≤ s * ‖w.1‖ + Real.sqrt s * ‖w.2‖ := by
          gcongr
          · exact norm_le_pi_norm w.1 i
          · exact norm_le_pi_norm w.2 i
  have a := norm_nonneg w.1
  have b := norm_nonneg w.2
  nlinarith [mul_nonneg a b, mul_nonneg hs.le (mul_nonneg a b), mul_nonneg hsq (mul_nonneg a b),
    mul_nonneg hs.le b, mul_nonneg hsq a]

theorem integrable_gPhi {n : ℕ} (π : Measure ℝ) [IsProbabilityMeasure π]
    (hmom : AllMomentsFinite π) (s : ℝ) (hs : 0 < s) (g Φ : (Fin n → ℝ) → ℝ)
    (hg : Measurable g) (hΦ : Measurable Φ)
    (hgb : ∃ C : ℝ, ∃ L : ℕ, ∀ θ, |g θ| ≤ C * (1 + ‖θ‖) ^ L)
    (hΦb : ∃ C : ℝ, ∃ L : ℕ, ∀ h, |Φ h| ≤ C * (1 + ‖h‖) ^ L) :
    Integrable (fun w => g w.1 * Φ (Hfield s w)) (chanLaw π n) := by
  obtain ⟨C1, L1, h1⟩ := hgb
  obtain ⟨C2, L2, h2⟩ := hΦb
  have hgm : ∀ p : ℕ, Integrable (fun x : ℝ => |x| ^ p) (gaussianReal 0 1) :=
    integrable_abs_pow_gauss
  have I := ((integrable_poly_pi π hmom (L1 + L2) (n := n)).mul_prod
    (integrable_poly_pi (gaussianReal 0 1) hgm L2 (n := n))).const_mul
    (|C1| * |C2| * (1 + s + Real.sqrt s) ^ L2)
  refine I.mono' (by unfold Hfield; fun_prop) (ae_of_all _ (fun w => ?_))
  have hK : 0 ≤ 1 + s + Real.sqrt s := by positivity
  have e1 : |g w.1| ≤ |C1| * (1 + ‖w.1‖) ^ L1 :=
    (h1 w.1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have e2 : |Φ (Hfield s w)| ≤ |C2| * ((1 + s + Real.sqrt s) * ((1 + ‖w.1‖) * (1 + ‖w.2‖))) ^ L2 :=
    (h2 _).trans (mul_le_mul (le_abs_self _)
      (pow_le_pow_left₀ (by positivity) (norm_Hfield_le s hs w) _) (by positivity) (abs_nonneg _))
  rw [Real.norm_eq_abs, abs_mul]
  calc |g w.1| * |Φ (Hfield s w)| ≤ (|C1| * (1 + ‖w.1‖) ^ L1) *
        (|C2| * ((1 + s + Real.sqrt s) * ((1 + ‖w.1‖) * (1 + ‖w.2‖))) ^ L2) :=
        mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow, mul_pow, pow_add]; ring

theorem bayes_main (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n : ℕ) (s : ℝ) (hs : 0 < s) (g Φ : (Fin n → ℝ) → ℝ) (hg : Measurable g) (hΦ : Measurable Φ)
    (hgb : ∃ C : ℝ, ∃ L : ℕ, ∀ θ, |g θ| ≤ C * (1 + ‖θ‖) ^ L)
    (hΦb : ∃ C : ℝ, ∃ L : ℕ, ∀ h, |Φ h| ≤ C * (1 + ‖h‖) ^ L) :
    Integrable (fun w => (∫ θ, g θ ∂(Measure.pi fun i => post π s (Hfield s w i))) *
      Φ (Hfield s w)) (chanLaw π n) ∧
    ∫ w, g w.1 * Φ (Hfield s w) ∂(chanLaw π n) =
      ∫ w, (∫ θ, g θ ∂(Measure.pi fun i => post π s (Hfield s w i))) * Φ (Hfield s w)
        ∂(chanLaw π n) := by
  set P := Measure.pi fun _ : Fin n => π with hP
  set ν := Measure.pi fun _ : Fin n => gaussianReal 0 s.toNNReal with hν
  set G : (Fin n → ℝ) → ℝ := fun h => ∫ θ, g θ ∂(Measure.pi fun i => post π s (h i)) with hG
  have hZ : ∀ h : Fin n → ℝ, 0 < ∏ i, Zpart π s (h i) :=
    fun h => Finset.prod_pos (fun i _ => Zpart_pos π s hs (h i))
  have hGeq : ∀ h, G h = (∫ θ, rho s θ h * g θ ∂P) / ∏ i, Zpart π s (h i) :=
    fun h => integral_pi_post π s hs g h
  have hGm : Measurable G := by
    have e : G = fun h => (∫ θ, rho s θ h * g θ ∂P) / ∫ θ, rho s θ h ∂P := by
      ext h; rw [hGeq, integral_rho]
    rw [e]
    have m1 : Measurable (fun h : Fin n → ℝ => ∫ θ, rho s θ h * g θ ∂P) :=
      (StronglyMeasurable.integral_prod_left' (μ := P) (f := fun x : (Fin n → ℝ) × (Fin n → ℝ) =>
        rho s x.1 x.2 * g x.1) ((measurable_rho s).mul (hg.comp measurable_fst)).stronglyMeasurable).measurable
    have m2 : Measurable (fun h : Fin n → ℝ => ∫ θ, rho s θ h ∂P) :=
      (StronglyMeasurable.integral_prod_left' (μ := P) (f := fun x : (Fin n → ℝ) × (Fin n → ℝ) =>
        rho s x.1 x.2) (measurable_rho s).stronglyMeasurable).measurable
    exact m1.div m2
  have hF1m : Measurable (fun x : (Fin n → ℝ) × (Fin n → ℝ) => g x.1 * Φ x.2) := by fun_prop
  have hF2m : Measurable (fun x : (Fin n → ℝ) × (Fin n → ℝ) => G x.2 * Φ x.2) := by fun_prop
  have h1 := integral_chan π s hs _ hF1m
  have h2 := integral_chan π s hs _ hF2m
  simp only at h1 h2
  have hI1 : Integrable (fun x : (Fin n → ℝ) × (Fin n → ℝ) => rho s x.1 x.2 * (g x.1 * Φ x.2))
      (P.prod ν) :=
    (integrable_chan π s hs _ hF1m).1 (integrable_gPhi π hmom s hs g Φ hg hΦ hgb hΦb)
  have hrhoI : ∀ h : Fin n → ℝ, Integrable (fun θ => rho s θ h) P := by
    intro h
    refine (integrable_const (∏ i, Real.exp (h i ^ 2 / (2 * s)))).mono'
      (measurable_rho_left s h).aestronglyMeasurable (ae_of_all _ (fun θ => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (rho_pos s θ h)]
    exact Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) (fun i _ => exp_le_bd s hs _ _)
  have hinner2 : ∀ h : Fin n → ℝ, ∫ θ, ‖rho s θ h * (G h * Φ h)‖ ∂P =
      |G h * Φ h| * ∏ i, Zpart π s (h i) := by
    intro h
    simp_rw [norm_mul, Real.norm_eq_abs, abs_of_pos (rho_pos s _ h)]
    rw [integral_mul_const, integral_rho, mul_comm, abs_mul]
  have hI2 : Integrable (fun x : (Fin n → ℝ) × (Fin n → ℝ) => rho s x.1 x.2 * (G x.2 * Φ x.2))
      (P.prod ν) := by
    have hm2 : Measurable (fun x : (Fin n → ℝ) × (Fin n → ℝ) => rho s x.1 x.2 * (G x.2 * Φ x.2)) :=
      (measurable_rho s).mul hF2m
    refine (integrable_prod_iff' hm2.aestronglyMeasurable).2 ⟨ae_of_all _ (fun h =>
      (hrhoI h).mul_const (G h * Φ h)), ?_⟩
    refine ((integrable_prod_iff' hI1.aestronglyMeasurable).1 hI1).2.mono' ?_
      (ae_of_all _ (fun h => ?_))
    · have : (fun h => ∫ θ, ‖rho s θ h * (G h * Φ h)‖ ∂P) =
          fun h => |G h * Φ h| * ∏ i, Zpart π s (h i) := funext hinner2
      rw [this]
      refine (Measurable.mul ((hGm.mul hΦ).abs) ?_).aestronglyMeasurable
      have : (fun h : Fin n → ℝ => ∏ i, Zpart π s (h i)) = fun h => ∫ θ, rho s θ h ∂P := by
        ext h; rw [integral_rho]
      rw [this]
      exact (StronglyMeasurable.integral_prod_left' (μ := P) (f := fun x : (Fin n → ℝ) × (Fin n → ℝ) =>
        rho s x.1 x.2) (measurable_rho s).stronglyMeasurable).measurable
    · rw [hinner2, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hZ h).le), abs_mul, hGeq h, abs_div,
        abs_of_pos (hZ h)]
      have hZne := (hZ h).ne'
      have key : |∫ θ, rho s θ h * g θ ∂P| ≤ ∫ θ, rho s θ h * |g θ| ∂P := by
        refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
        refine integral_congr_ae (ae_of_all _ (fun θ => ?_))
        simp only [abs_mul, abs_of_pos (rho_pos s θ h)]
      have e3 : ∫ θ, ‖rho s θ h * (g θ * Φ h)‖ ∂P = (∫ θ, rho s θ h * |g θ| ∂P) * |Φ h| := by
        rw [← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ (fun θ => ?_))
        simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (rho_pos s θ h)]; ring
      rw [e3, div_mul_eq_mul_div, div_mul_cancel₀ _ hZne]
      exact mul_le_mul_of_nonneg_right key (abs_nonneg _)
  refine ⟨(integrable_chan π s hs _ hF2m).2 hI2, ?_⟩
  rw [h1, h2, integral_prod_symm _ hI1, integral_prod_symm _ hI2]
  refine integral_congr_ae (ae_of_all _ (fun h => ?_))
  simp only
  have e1 : ∫ θ, rho s θ h * (g θ * Φ h) ∂P = (∫ θ, rho s θ h * g θ ∂P) * Φ h := by
    rw [← integral_mul_const]; congr 1; ext θ; ring
  have e2 : ∫ θ, rho s θ h * (G h * Φ h) ∂P = (∫ θ, rho s θ h * g θ ∂P) * Φ h := by
    rw [integral_mul_const, integral_rho, hGeq h]
    field_simp [(hZ h).ne']
  rw [e1, e2]

theorem measurable_postInt {n : ℕ} (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s)
    (g : (Fin n → ℝ) → ℝ) (hg : Measurable g) :
    Measurable (fun h : Fin n → ℝ => ∫ θ, g θ ∂(Measure.pi fun i => post π s (h i))) := by
  have e : (fun h : Fin n → ℝ => ∫ θ, g θ ∂(Measure.pi fun i => post π s (h i))) =
      fun h => (∫ θ, rho s θ h * g θ ∂(Measure.pi fun _ : Fin n => π)) /
        ∫ θ, rho s θ h ∂(Measure.pi fun _ : Fin n => π) := by
    ext h; rw [integral_pi_post π s hs g h, integral_rho]
  rw [e]
  have m1 : Measurable (fun h : Fin n → ℝ => ∫ θ, rho s θ h * g θ ∂(Measure.pi fun _ : Fin n => π)) :=
    (StronglyMeasurable.integral_prod_left' (μ := Measure.pi fun _ : Fin n => π)
      (f := fun x : (Fin n → ℝ) × (Fin n → ℝ) => rho s x.1 x.2 * g x.1)
      ((measurable_rho s).mul (hg.comp measurable_fst)).stronglyMeasurable).measurable
  have m2 : Measurable (fun h : Fin n → ℝ => ∫ θ, rho s θ h ∂(Measure.pi fun _ : Fin n => π)) :=
    (StronglyMeasurable.integral_prod_left' (μ := Measure.pi fun _ : Fin n => π)
      (f := fun x : (Fin n → ℝ) × (Fin n → ℝ) => rho s x.1 x.2)
      (measurable_rho s).stronglyMeasurable).measurable
  exact m1.div m2

theorem chanObs_meas {n : ℕ} (s : ℝ) : Measurable (chanObs (n := n) s) := by
  unfold chanObs; fun_prop

theorem Hfield_eq {n : ℕ} (s : ℝ) (hs : 0 < s) (w : (Fin n → ℝ) × (Fin n → ℝ)) :
    Hfield s w = fun i => Real.sqrt s * chanObs s w i := by
  ext i; unfold Hfield chanObs; rw [mul_add, ← mul_assoc, Real.mul_self_sqrt hs.le]

theorem condexp_chan (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n : ℕ) (s : ℝ) (hs : 0 < s) (g : (Fin n → ℝ) → ℝ) (hg : Measurable g)
    (hgb : ∃ C : ℝ, ∃ L : ℕ, ∀ θ, |g θ| ≤ C * (1 + ‖θ‖) ^ L) :
    (chanLaw π n)[fun w => g w.1 | MeasurableSpace.comap (chanObs (n := n) s)
      (inferInstance : MeasurableSpace (Fin n → ℝ))]
      =ᵐ[chanLaw π n] fun w => ∫ θ, g θ ∂(Measure.pi fun i => post π s (Hfield s w i)) := by
  have hm : MeasurableSpace.comap (chanObs (n := n) s) (inferInstance : MeasurableSpace (Fin n → ℝ))
      ≤ (inferInstance : MeasurableSpace ((Fin n → ℝ) × (Fin n → ℝ))) :=
    (chanObs_meas s).comap_le
  have : IsProbabilityMeasure (chanLaw π n) := by unfold chanLaw; infer_instance
  have : SigmaFinite ((chanLaw π n).trim hm) := by infer_instance
  have hΦ1 : ∃ C : ℝ, ∃ L : ℕ, ∀ h : Fin n → ℝ, |(fun _ => (1:ℝ)) h| ≤ C * (1 + ‖h‖) ^ L :=
    ⟨1, 0, fun h => by simp⟩
  have hf : Integrable (fun w : (Fin n → ℝ) × (Fin n → ℝ) => g w.1) (chanLaw π n) := by
    simpa using integrable_gPhi π hmom s hs g (fun _ => 1) hg measurable_const hgb hΦ1
  have hGint : Integrable (fun w => ∫ θ, g θ ∂(Measure.pi fun i => post π s (Hfield s w i)))
      (chanLaw π n) := by
    simpa using (bayes_main π hmom n s hs g (fun _ => 1) hg measurable_const hgb hΦ1).1
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun S _ _ => hGint.integrableOn) ?_ ?_
  · rintro S ⟨B, hB, rfl⟩ _
    set Φ : (Fin n → ℝ) → ℝ := fun h => B.indicator (fun _ => (1:ℝ)) (fun i => h i / Real.sqrt s)
      with hΦdef
    have hΦ : Measurable Φ := (measurable_const.indicator hB).comp (by fun_prop)
    have hΦb : ∃ C : ℝ, ∃ L : ℕ, ∀ h, |Φ h| ≤ C * (1 + ‖h‖) ^ L := ⟨1, 0, fun h => by
      simp only [Φ, Set.indicator]; split_ifs <;> simp⟩
    have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    have hind : ∀ w : (Fin n → ℝ) × (Fin n → ℝ), (fun i => Hfield s w i / Real.sqrt s) = chanObs s w := by
      intro w; rw [Hfield_eq s hs w]; ext i; field_simp
    have hS : MeasurableSet (chanObs s ⁻¹' B) := chanObs_meas s hB
    rw [← integral_indicator hS, ← integral_indicator hS]
    have e1 : (chanObs s ⁻¹' B).indicator (fun w => g w.1) =
        fun w => g w.1 * Φ (Hfield s w) := by
      ext w; simp only [Set.indicator_apply, Set.mem_preimage, Φ, hind w]; split_ifs <;> simp
    have e2 : (chanObs s ⁻¹' B).indicator
        (fun w => ∫ θ, g θ ∂(Measure.pi fun i => post π s (Hfield s w i))) =
        fun w => (∫ θ, g θ ∂(Measure.pi fun i => post π s (Hfield s w i))) * Φ (Hfield s w) := by
      ext w; simp only [Set.indicator_apply, Set.mem_preimage, Φ, hind w]; split_ifs <;> simp
    rw [e1, e2]
    exact ((bayes_main π hmom n s hs g Φ hg hΦ hgb hΦb).2).symm
  · have e : (fun w => ∫ θ, g θ ∂(Measure.pi fun i => post π s (Hfield s w i))) =
        (fun r : Fin n → ℝ => ∫ θ, g θ ∂(Measure.pi fun i => post π s (Real.sqrt s * r i))) ∘
          chanObs s := by
      ext w; simp only [Function.comp, Hfield_eq s hs w]
    rw [e]
    exact (((measurable_postInt π s hs g hg).comp (by fun_prop)).comp
      (comap_measurable _)).aestronglyMeasurable

def PG {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ C : ℝ, ∃ L : ℕ, ∀ h, |f h| ≤ C * (1 + ‖h‖) ^ L

theorem PG_nonneg {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : PG f) :
    ∃ C : ℝ, ∃ L : ℕ, 0 ≤ C ∧ ∀ h, |f h| ≤ C * (1 + ‖h‖) ^ L := by
  obtain ⟨C, L, hC⟩ := hf
  refine ⟨|C|, L, abs_nonneg _, fun h => (hC h).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

theorem PG_const {n : ℕ} (c : ℝ) : PG (fun _ : Fin n → ℝ => c) := ⟨|c|, 0, fun h => by simp⟩

theorem PG_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : PG f) (hg : PG g) :
    PG (fun h => f h * g h) := by
  obtain ⟨C1, L1, h1, hC1⟩ := PG_nonneg hf
  obtain ⟨C2, L2, h2, hC2⟩ := PG_nonneg hg
  refine ⟨C1 * C2, L1 + L2, fun h => ?_⟩
  rw [abs_mul, pow_add]
  calc |f h| * |g h| ≤ (C1 * (1 + ‖h‖) ^ L1) * (C2 * (1 + ‖h‖) ^ L2) :=
        mul_le_mul (hC1 h) (hC2 h) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem pow_mono_base {n : ℕ} (h : Fin n → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (1 + ‖h‖) ^ a ≤ (1 + ‖h‖) ^ b :=
  pow_le_pow_right₀ (by linarith [norm_nonneg h]) hab

theorem PG_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : PG f) (hg : PG g) :
    PG (fun h => f h + g h) := by
  obtain ⟨C1, L1, h1, hC1⟩ := PG_nonneg hf
  obtain ⟨C2, L2, h2, hC2⟩ := PG_nonneg hg
  refine ⟨C1 + C2, L1 + L2, fun h => ?_⟩
  have a1 := pow_mono_base h (Nat.le_add_right L1 L2)
  have a2 := pow_mono_base h (Nat.le_add_left L2 L1)
  calc |f h + g h| ≤ |f h| + |g h| := abs_add_le _ _
    _ ≤ C1 * (1 + ‖h‖) ^ L1 + C2 * (1 + ‖h‖) ^ L2 := add_le_add (hC1 h) (hC2 h)
    _ ≤ C1 * (1 + ‖h‖) ^ (L1 + L2) + C2 * (1 + ‖h‖) ^ (L1 + L2) :=
        add_le_add (mul_le_mul_of_nonneg_left a1 h1) (mul_le_mul_of_nonneg_left a2 h2)
    _ = _ := by ring

theorem PG_sum {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ S, PG (f i)) : PG (fun h => ∑ i ∈ S, f i h) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using PG_const (n := n) 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact PG_add (hf a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem PG_prod {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ S, PG (f i)) : PG (fun h => ∏ i ∈ S, f i h) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using PG_const (n := n) 1
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact PG_mul (hf a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem PG_coord {n : ℕ} (k : ℝ → ℝ) (hk : ∃ C : ℝ, ∃ L : ℕ, ∀ x, |k x| ≤ C * (1 + |x|) ^ L)
    (i : Fin n) : PG (fun h : Fin n → ℝ => k (h i)) := by
  obtain ⟨C, L, hC⟩ := hk
  refine ⟨|C|, L, fun h => (hC (h i)).trans ?_⟩
  have : |h i| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h i
  exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) (by linarith) _)
    (by positivity) (abs_nonneg _)

theorem cumVars_meas {n : ℕ} (r : Fin n) (α : Edge n → ℕ) (j : CumIdx α) :
    Measurable (cumVars r α j) := by
  rcases j with _ | ⟨e, k⟩
  · exact measurable_pi_apply r
  · show Measurable (fun θ : Fin n → ℝ => edgeVar θ e)
    unfold edgeVar; fun_prop

theorem cumVars_bd {n : ℕ} (r : Fin n) (α : Edge n → ℕ) (j : CumIdx α) (θ : Fin n → ℝ) :
    |cumVars r α j θ| ≤ (1 + ‖θ‖) ^ 2 := by
  have h1 : ∀ i, |θ i| ≤ ‖θ‖ := fun i => by simpa [Real.norm_eq_abs] using norm_le_pi_norm θ i
  have hn := norm_nonneg θ
  rcases j with _ | ⟨e, k⟩
  · show |θ r| ≤ _
    nlinarith [h1 r]
  · show |edgeVar θ e| ≤ _
    unfold edgeVar
    rw [abs_mul]
    nlinarith [h1 e.1.1, h1 e.1.2, abs_nonneg (θ e.1.1), abs_nonneg (θ e.1.2),
      mul_le_mul (h1 e.1.1) (h1 e.1.2) (abs_nonneg _) hn]

theorem prod_cumVars_bd {n : ℕ} (r : Fin n) (α : Edge n → ℕ) (A : Finset (CumIdx α))
    (θ : Fin n → ℝ) : |∏ j ∈ A, cumVars r α j θ| ≤ 1 * (1 + ‖θ‖) ^ (2 * A.card) := by
  rw [Finset.abs_prod, one_mul, pow_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => cumVars_bd r α j θ)

theorem kcum_main (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n : ℕ) (s : ℝ) (hs : 0 < s) (r : Fin n) (α : Edge n → ℕ) :
    Kcum (chanLaw π n) Prod.fst (chanObs s) r α =ᵐ[chanLaw π n]
      fun w => Ccum π s r α (Hfield s w) := by
  have hA : ∀ A : Finset (CumIdx α),
      (chanLaw π n)[fun w' => ∏ j ∈ A, cumVars r α j w'.1 | MeasurableSpace.comap
        (chanObs (n := n) s) (inferInstance : MeasurableSpace (Fin n → ℝ))]
      =ᵐ[chanLaw π n] fun w => ∫ θ, ∏ j ∈ A, cumVars r α j θ
        ∂(Measure.pi fun i => post π s (Hfield s w i)) :=
    fun A => condexp_chan π hmom n s hs (fun θ => ∏ j ∈ A, cumVars r α j θ)
      (Finset.measurable_prod _ (fun j _ => cumVars_meas r α j))
      ⟨1, 2 * A.card, prod_cumVars_bd r α A⟩
  have hall := ae_all_iff.2 hA
  filter_upwards [hall] with w hw
  unfold Kcum condCum Ccum cum
  refine Finset.sum_congr rfl (fun P _ => ?_)
  congr 1
  exact Finset.prod_congr rfl (fun A _ => hw A)

theorem prod_cumVars_occ {n : ℕ} (r : Fin n) (α : Edge n → ℕ) (A : Finset (CumIdx α))
    (θ : Fin n → ℝ) : ∏ j ∈ A, cumVars r α j θ = ∏ i, θ i ^ occ r α A i := by
  induction A using Finset.induction_on with
  | empty => simp [occ]
  | insert a A ha ih =>
    rw [Finset.prod_insert ha, ih]
    unfold occ
    simp_rw [Finset.sum_insert ha, pow_add, Finset.prod_mul_distrib]
    congr 1
    rcases a with _ | ⟨e, k⟩
    · simp [cumVars, pow_ite]
    · show θ e.1.1 * θ e.1.2 = ∏ i, θ i ^ incid e i
      unfold incid
      simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
        Finset.prod_ite_eq, Finset.mem_univ, if_true]

theorem Ccum_eq (π : Measure ℝ) {n : ℕ} (s : ℝ) (r : Fin n) (α : Edge n → ℕ)
    (hprod : ∀ (k : Fin n → ℕ) (h : Fin n → ℝ),
      ∫ θ, ∏ i, θ i ^ k i ∂(Measure.pi fun i => post π s (h i)) = ∏ i, muPost π s (k i) (h i))
    (h : Fin n → ℝ) :
    Ccum π s r α h = ∑ P : Finpartition (Finset.univ : Finset (CumIdx α)),
      cumCoeff P.parts.card * ∏ A ∈ P.parts, ∏ i, muPost π s (occ r α A i) (h i) := by
  unfold Ccum cum
  refine Finset.sum_congr rfl (fun P _ => ?_)
  congr 1
  refine Finset.prod_congr rfl (fun A _ => ?_)
  simp_rw [prod_cumVars_occ]
  exact hprod _ h

theorem Ccum_PG (π : Measure ℝ) {n : ℕ} (s : ℝ) (r : Fin n) (α : Edge n → ℕ)
    (hprod : ∀ (k : Fin n → ℕ) (h : Fin n → ℝ),
      ∫ θ, ∏ i, θ i ^ k i ∂(Measure.pi fun i => post π s (h i)) = ∏ i, muPost π s (k i) (h i))
    (hPG : ∀ k : ℕ, ∃ C : ℝ, ∃ L : ℕ, ∀ x, |muPost π s k x| ≤ C * (1 + |x|) ^ L) :
    PG (Ccum π s r α) := by
  have e : Ccum π s r α = fun h => ∑ P : Finpartition (Finset.univ : Finset (CumIdx α)),
      cumCoeff P.parts.card * ∏ A ∈ P.parts, ∏ i, muPost π s (occ r α A i) (h i) :=
    funext (Ccum_eq π s r α hprod)
  rw [e]
  exact PG_sum _ _ (fun P _ => PG_mul (PG_const _) (PG_prod _ _ (fun A _ =>
    PG_prod _ _ (fun i _ => PG_coord _ (hPG _) i))))

theorem Ccum_meas (π : Measure ℝ) [IsProbabilityMeasure π] {n : ℕ} (s : ℝ) (hs : 0 < s)
    (r : Fin n) (α : Edge n → ℕ) : Measurable (Ccum π s r α) := by
  unfold Ccum cum
  exact Finset.measurable_sum _ (fun P _ => measurable_const.mul (Finset.measurable_prod _
    (fun A _ => measurable_postInt π s hs _
      (Finset.measurable_prod _ (fun j _ => cumVars_meas r α j)))))

theorem condexp_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (P : Measure α)
    (γ : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure γ] (f : α × β → ℝ)
    (hfm : StronglyMeasurable f) (hf : Integrable f (P.prod γ)) :
    (P.prod γ)[f | MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace α)]
      =ᵐ[P.prod γ] fun w => ∫ z, f (w.1, z) ∂γ := by
  have hm : MeasurableSpace.comap (Prod.fst : α × β → α) (inferInstance : MeasurableSpace α)
      ≤ (inferInstance : MeasurableSpace (α × β)) := measurable_fst.comap_le
  have : SigmaFinite ((P.prod γ).trim hm) := by infer_instance
  have hGm : StronglyMeasurable (fun x => ∫ z, f (x, z) ∂γ) := hfm.integral_prod_right'
  have hGi : Integrable (fun x => ∫ z, f (x, z) ∂γ) P := hf.integral_prod_left
  have hGi2 : Integrable (fun w : α × β => ∫ z, f (w.1, z) ∂γ) (P.prod γ) := by
    simpa using hGi.mul_prod (integrable_const (1:ℝ) : Integrable (fun _ : β => (1:ℝ)) γ)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun S _ _ => hGi2.integrableOn) ?_ ?_
  · rintro S ⟨B, hB, rfl⟩ _
    have e : (Prod.fst ⁻¹' B : Set (α × β)) = B ×ˢ Set.univ := by ext; simp
    rw [e, setIntegral_prod _ hGi2.integrableOn, setIntegral_prod _ hf.integrableOn]
    simp
  · exact (hGm.measurable.comp (comap_measurable _)).aestronglyMeasurable

theorem aaux_main (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n : ℕ) (s : ℝ) (hs : 0 < s) (r : Fin n) (α : Edge n → ℕ)
    (hprod : ∀ (k : Fin n → ℕ) (h : Fin n → ℝ),
      ∫ θ, ∏ i, θ i ^ k i ∂(Measure.pi fun i => post π s (h i)) = ∏ i, muPost π s (k i) (h i))
    (hPG : ∀ k : ℕ, ∃ C : ℝ, ∃ L : ℕ, ∀ x, |muPost π s k x| ≤ C * (1 + |x|) ^ L) :
    Aaux π s r α =ᵐ[chanLaw π n] fun w => ∫ z, Ccum π s r α
      (fun i => s * w.1 i + Real.sqrt s * z i) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have hK := kcum_main π hmom n s hs r α
  have hCm := Ccum_meas π s hs r α
  have hint : Integrable (fun w => Ccum π s r α (Hfield s w)) (chanLaw π n) := by
    obtain ⟨C, L, hC⟩ := Ccum_PG π s r α hprod hPG
    simpa using integrable_gPhi π hmom s hs (fun _ => (1:ℝ)) (Ccum π s r α) measurable_const hCm
      ⟨1, 0, fun _ => by simp⟩ ⟨C, L, hC⟩
  unfold Aaux Acum
  refine (condExp_congr_ae hK).trans ?_
  unfold chanLaw at hint ⊢
  exact condexp_fst _ _ (fun w => Ccum π s r α (Hfield s w))
    (hCm.comp (by unfold Hfield; fun_prop)).stronglyMeasurable hint

theorem occ_zero_in {n : ℕ} (r : Fin n) (α : Edge n → ℕ) (U : Set (Fin n))
    (hcomp : ∀ e, 0 < α e → (e.1.1 ∈ U ↔ e.1.2 ∈ U)) (A : Finset (CumIdx α))
    (hA : ∀ j ∈ A, Option.elim j r (fun p => p.1.1.1) ∉ U) (i : Fin n) (hi : i ∈ U) :
    occ r α A i = 0 := by
  unfold occ
  refine Finset.sum_eq_zero (fun j hj => ?_)
  have := hA j hj
  rcases j with _ | ⟨e, k⟩
  · simp only [Option.elim] at this
    show (if r = i then 1 else 0) = 0
    rw [if_neg]; rintro rfl; exact this hi
  · simp only [Option.elim] at this
    have h2 : e.1.2 ∉ U := fun h => this ((hcomp e k.pos).2 h)
    show incid e i = 0
    unfold incid
    rw [if_neg (fun (h : e.1.1 = i) => this (h ▸ hi)), if_neg (fun (h : e.1.2 = i) => h2 (h ▸ hi))]

theorem occ_zero_out {n : ℕ} (r : Fin n) (α : Edge n → ℕ) (U : Set (Fin n))
    (hcomp : ∀ e, 0 < α e → (e.1.1 ∈ U ↔ e.1.2 ∈ U)) (A : Finset (CumIdx α))
    (hA : ∀ j ∈ A, Option.elim j r (fun p => p.1.1.1) ∈ U) (i : Fin n) (hi : i ∉ U) :
    occ r α A i = 0 := by
  unfold occ
  refine Finset.sum_eq_zero (fun j hj => ?_)
  have := hA j hj
  rcases j with _ | ⟨e, k⟩
  · simp only [Option.elim] at this
    show (if r = i then 1 else 0) = 0
    rw [if_neg]; rintro rfl; exact hi this
  · simp only [Option.elim] at this
    have h2 : e.1.2 ∈ U := (hcomp e k.pos).1 this
    show incid e i = 0
    unfold incid
    rw [if_neg (fun (h : e.1.1 = i) => hi (h ▸ this)), if_neg (fun (h : e.1.2 = i) => hi (h ▸ h2))]

theorem Ccum_zero_of_split (π : Measure ℝ) [IsProbabilityMeasure π] {n : ℕ} (s : ℝ) (hs : 0 < s)
    (r : Fin n) (α : Edge n → ℕ)
    (hprod : ∀ (k : Fin n → ℕ) (h : Fin n → ℝ),
      ∫ θ, ∏ i, θ i ^ k i ∂(Measure.pi fun i => post π s (h i)) = ∏ i, muPost π s (k i) (h i))
    (findep : ∀ (m : Finset (CumIdx α) → ℝ), m ∅ = 1 → ∀ X : Finset (CumIdx α),
      X ⊆ Finset.univ → X.Nonempty → (Finset.univ \ X).Nonempty →
      (∀ A ⊆ Finset.univ, m A = m (A ∩ X) * m (A \ X)) → fcum m Finset.univ = 0)
    (U : Set (Fin n)) (hcomp : ∀ e, 0 < α e → (e.1.1 ∈ U ↔ e.1.2 ∈ U))
    (hX1 : ∃ j : CumIdx α, Option.elim j r (fun p => p.1.1.1) ∈ U)
    (hX2 : ∃ j : CumIdx α, Option.elim j r (fun p => p.1.1.1) ∉ U) (h : Fin n → ℝ) :
    Ccum π s r α h = 0 := by
  set X : Finset (CumIdx α) :=
    Finset.univ.filter (fun j => Option.elim j r (fun p => p.1.1.1) ∈ U) with hXdef
  rw [Ccum_eq π s r α hprod h]
  have hm0 : ∀ x, muPost π s 0 x = 1 := by
    intro x; have := post_prob π s hs x; simp [muPost]
  have key := findep (fun A => ∏ i, muPost π s (occ r α A i) (h i)) (by simp [occ, hm0]) X
    (Finset.subset_univ _) ?_ ?_ ?_
  · unfold fcum at key; exact key
  · obtain ⟨j, hj⟩ := hX1; exact ⟨j, by simp [X, hj]⟩
  · obtain ⟨j, hj⟩ := hX2; exact ⟨j, by simp [X, hj]⟩
  · intro A _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have hsplit : occ r α A i = occ r α (A ∩ X) i + occ r α (A \ X) i := by
      unfold occ; rw [Finset.sum_inter_add_sum_sdiff]
    by_cases hi : i ∈ U
    · have : occ r α (A \ X) i = 0 := occ_zero_in r α U hcomp _ (fun j hj => by
        simp only [Finset.mem_sdiff, X, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hj.2) i hi
      rw [hsplit, this, add_zero, hm0, mul_one]
    · have : occ r α (A ∩ X) i = 0 := occ_zero_out r α U hcomp _ (fun j hj => by
        simp only [Finset.mem_inter, X, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hj.2) i hi
      rw [hsplit, this, zero_add, hm0, one_mul]

theorem Ccum_vanish (π : Measure ℝ) [IsProbabilityMeasure π] {n : ℕ} (s : ℝ) (hs : 0 < s)
    (r : Fin n) (α : Edge n → ℕ) (h1 : 1 ≤ absIdx α)
    (hv : r ∉ vertexSet α ∨ ¬ AMPLowDeg.RankOne.IsConnected α)
    (hprod : ∀ (k : Fin n → ℕ) (h : Fin n → ℝ),
      ∫ θ, ∏ i, θ i ^ k i ∂(Measure.pi fun i => post π s (h i)) = ∏ i, muPost π s (k i) (h i))
    (findep : ∀ (m : Finset (CumIdx α) → ℝ), m ∅ = 1 → ∀ X : Finset (CumIdx α),
      X ⊆ Finset.univ → X.Nonempty → (Finset.univ \ X).Nonempty →
      (∀ A ⊆ Finset.univ, m A = m (A ∩ X) * m (A \ X)) → fcum m Finset.univ = 0)
    (h : Fin n → ℝ) : Ccum π s r α h = 0 := by
  rcases hv with hr | hc
  · have hne : ∀ e, 0 < α e → e.1.1 ≠ r ∧ e.1.2 ≠ r := by
      intro e he
      constructor
      · intro heq; apply hr; simp only [vertexSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨e, he, Or.inl heq⟩
      · intro heq; apply hr; simp only [vertexSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨e, he, Or.inr heq⟩
    obtain ⟨e, he⟩ : ∃ e, 0 < α e := by
      by_contra hne'
      push Not at hne'
      have : absIdx α = 0 := by
        unfold absIdx; exact Finset.sum_eq_zero (fun e _ => Nat.le_zero.mp (hne' e))
      omega
    refine Ccum_zero_of_split π s hs r α hprod findep {r} (fun e he => ?_) ⟨none, rfl⟩
      ⟨some ⟨e, ⟨0, he⟩⟩, (hne e he).1⟩ h
    simp only [Set.mem_singleton_iff, (hne e he).1, (hne e he).2]
  · unfold AMPLowDeg.RankOne.IsConnected at hc
    push Not at hc
    obtain ⟨i, hi, j, hj, hij⟩ := hc
    have hcomp : ∀ e, 0 < α e → (e.1.1 ∈ {k | Relation.ReflTransGen (adj α) i k} ↔
        e.1.2 ∈ {k | Relation.ReflTransGen (adj α) i k}) := by
      intro e he
      constructor
      · intro h1; exact Relation.ReflTransGen.tail h1 ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
      · intro h2; exact Relation.ReflTransGen.tail h2 ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
    simp only [vertexSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    obtain ⟨e, he, hei⟩ := hi
    obtain ⟨e', he', hej⟩ := hj
    refine Ccum_zero_of_split π s hs r α hprod findep {k | Relation.ReflTransGen (adj α) i k}
      hcomp ⟨some ⟨e, ⟨0, he⟩⟩, ?_⟩ ⟨some ⟨e', ⟨0, he'⟩⟩, ?_⟩ h
    · show Relation.ReflTransGen (adj α) i e.1.1
      rcases hei with h' | h'
      · rw [h']
      · exact (hcomp e he).2 (show Relation.ReflTransGen (adj α) i e.1.2 by rw [h'])
    · show ¬ Relation.ReflTransGen (adj α) i e'.1.1
      rcases hej with h' | h'
      · rw [h']; exact hij
      · intro hR; apply hij; rw [← h']; exact (hcomp e' he').1 hR

theorem vanish_main (π : Measure ℝ) [IsProbabilityMeasure π]
    (n : ℕ) (r : Fin n) (s : ℝ) (hs : 0 < s) (α : Edge n → ℕ) (h1 : 1 ≤ absIdx α)
    (hv : r ∉ vertexSet α ∨ ¬ AMPLowDeg.RankOne.IsConnected α)
    (hprod : ∀ (k : Fin n → ℕ) (h : Fin n → ℝ),
      ∫ θ, ∏ i, θ i ^ k i ∂(Measure.pi fun i => post π s (h i)) = ∏ i, muPost π s (k i) (h i))
    (findep : ∀ (m : Finset (CumIdx α) → ℝ), m ∅ = 1 → ∀ X : Finset (CumIdx α),
      X ⊆ Finset.univ → X.Nonempty → (Finset.univ \ X).Nonempty →
      (∀ A ⊆ Finset.univ, m A = m (A ∩ X) * m (A \ X)) → fcum m Finset.univ = 0)
    (haux : Aaux π s r α =ᵐ[chanLaw π n] fun w => ∫ z, Ccum π s r α
      (fun i => s * w.1 i + Real.sqrt s * z i) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) :
    Aaux π s r α =ᵐ[chanLaw π n] 0 := by
  filter_upwards [haux] with w hw
  rw [hw]
  simp [Ccum_vanish π s hs r α h1 hv hprod findep]

end AMPLD_FA

open AMPLowDeg.RankOne AMPLD_FA

theorem solution (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n : ℕ) (r : Fin n) (s : ℝ) (hs : 0 < s) (α : Edge n → ℕ) (h1 : 1 ≤ absIdx α)
    (h : r ∉ vertexSet α ∨ ¬ AMPLowDeg.RankOne.IsConnected α) :
    Aaux π s r α =ᵐ[chanLaw π n] 0 :=
  vanish_main π n r s hs α h1 h (fun k h => (post_regular π s hs).2.2.2.2.2 n k h)
    (fun m hm X hX hX1 hX2 hfac => fcum_indep m hm Finset.univ X hX hX1 hX2 hfac)
    (aaux_chan π hmom n s hs r α)
