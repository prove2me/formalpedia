-- Prove2me | solution 1 for Auto.twistedAverageAtScale_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:10.21+00:00
-- url     : https://prove2.me/submissions/83c9b08d-5000-4130-8e7f-f12cec3cc304

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_2f.hex_e9.Thm_Auto_scaleKernel_hasDerivAt
public import Theorems.hex_52.hex_48.Thm_Auto_tBump_eq_schwartz
public import Theorems.hex_9a.hex_dc.Thm_Auto_rescaled_schwartz_local_bound
public import Theorems.hex_21.hex_47.Thm_Auto_twistedProduct_abs_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (phi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ht : 0 < t) :
    HasDerivAt
      (fun r ↦ twistedAverageAtScale r (fun u ↦ phi u) (fun i y ↦ f i y) x)
      (-t⁻¹ * twistedAverageAtScale t (aux_tBump phi) (fun i y ↦ f i y) x) t := by
  obtain ⟨tau, htau⟩ := tBump_eq_schwartz phi
  let P : ℝ → ℝ := fun s ↦
    ∏ i, f i (x + s • WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  let B : ℝ := ∏ i, SchwartzMap.seminorm ℝ 0 0 (f i)
  have hPcont : Continuous P := by
    dsimp [P]
    fun_prop
  have hPbound : ∀ s : ℝ, ‖P s‖ ≤ B := by
    intro s
    change |∏ i, f i (x + s • WithLp.toLp 2 (Pi.single i (1 : ℝ)))| ≤ B
    simpa [B] using twistedProduct_abs_le n f x s
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    positivity
  let C : ℝ := (2 / t) ^ 2 *
    (SchwartzMap.seminorm ℝ 0 0 tau + SchwartzMap.seminorm ℝ 2 0 tau) *
      (1 + (3 * t / 2) ^ 2)
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  let F : ℝ → ℝ → ℝ := fun r s ↦ aux_oneRescaled r (fun u ↦ phi u) s * P s
  let F' : ℝ → ℝ → ℝ := fun r s ↦ -r⁻¹ * aux_oneRescaled r tau s * P s
  have hFmeas : ∀ r : ℝ, AEStronglyMeasurable (F r) volume := by
    intro r
    apply ((continuous_const.mul
      (phi.continuous.comp (continuous_const.mul continuous_id))).mul hPcont).aestronglyMeasurable
  have hFint : Integrable (F t) := by
    have hscale : Integrable (fun s : ℝ ↦ aux_oneRescaled t (fun u ↦ phi u) s) := by
      unfold aux_oneRescaled
      convert (phi.integrable.comp_mul_left' (inv_ne_zero ht.ne')).const_mul t⁻¹ using 1
    simpa [F, mul_comm] using
      hscale.bdd_mul hPcont.aestronglyMeasurable (ae_of_all _ hPbound)
  have hF'derivMeas : AEStronglyMeasurable (F' t) volume := by
    apply ((continuous_const.mul
      (continuous_const.mul (tau.continuous.comp (continuous_const.mul continuous_id)))).mul
        hPcont).aestronglyMeasurable
  have hboundInt : Integrable (fun s : ℝ ↦ (C * B) * (1 + s ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (C * B)
  have hbound : ∀ᵐ s : ℝ ∂volume, ∀ r ∈ Set.Ioo (t / 2) (3 * t / 2),
      ‖F' r s‖ ≤ (C * B) * (1 + s ^ 2)⁻¹ := by
    filter_upwards [] with s r hr
    have hscale := rescaled_schwartz_local_bound tau t r s ht hr
    have hweightnonneg : 0 ≤ (1 + s ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
    have hfac : -r⁻¹ * (r⁻¹ * tau (r⁻¹ * s)) =
        -r⁻¹ ^ 2 * tau (r⁻¹ * s) := by ring
    calc
      ‖F' r s‖ = |-(r⁻¹ ^ 2) * tau (r⁻¹ * s)| * ‖P s‖ := by
        change |(-r⁻¹ * (r⁻¹ * tau (r⁻¹ * s))) * P s| = _
        rw [abs_mul, hfac, Real.norm_eq_abs]
      _ ≤ (C * (1 + s ^ 2)⁻¹) * B :=
        mul_le_mul hscale (hPbound s) (norm_nonneg _) (by positivity)
      _ = (C * B) * (1 + s ^ 2)⁻¹ := by ring
  have hdiff : ∀ᵐ s : ℝ ∂volume, ∀ r ∈ Set.Ioo (t / 2) (3 * t / 2),
      HasDerivAt (F · s) (F' r s) r := by
    filter_upwards [] with s r hr
    have hrne : r ≠ 0 := by
      have : 0 < r := lt_trans (by linarith) hr.1
      exact this.ne'
    have h := scaleKernel_hasDerivAt phi s r hrne
    rw [← htau] at h
    convert h.mul_const (P s) using 1
    all_goals first | rfl | (dsimp [F, F', aux_oneRescaled]; ring)
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (bound := fun s : ℝ ↦ (C * B) * (1 + s ^ 2)⁻¹)
    (s := Set.Ioo (t / 2) (3 * t / 2)) (x₀ := t)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall hFmeas) hFint hF'derivMeas hbound hboundInt hdiff
  rw [← htau]
  let L : ℝ → ℝ := fun r ↦ ∫ s : ℝ, F r s
  let R : ℝ := ∫ s : ℝ, F' t s
  have hraw : HasDerivAt L R t := hderiv
  have hleft :
      (fun r ↦ twistedAverageAtScale r (fun u ↦ phi u) (fun i y ↦ f i y) x) = L := by
    funext r
    simp [L, F, P, aux_twistedAverageAtScale, aux_twistedAverage, aux_oneRescaled]
  have hright :
      -t⁻¹ * twistedAverageAtScale t (tau : ℝ → ℝ) (fun i y ↦ f i y) x = R := by
    simp [R, F', P, aux_twistedAverageAtScale, aux_twistedAverage, aux_oneRescaled,
      integral_neg, integral_const_mul, mul_assoc]
  rw [hleft, hright]
  exact hraw
end Auto
