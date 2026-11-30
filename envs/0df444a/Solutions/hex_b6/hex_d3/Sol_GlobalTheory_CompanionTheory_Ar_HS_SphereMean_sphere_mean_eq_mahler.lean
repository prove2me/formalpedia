-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HS.SphereMean.sphere_mean_eq_mahler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:54:31.712824+00:00
-- url     : https://prove2.me/submissions/bc4b05fe-9165-40b0-abd7-aa932f1b913c

import Mathlib
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_fb.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanEqMahler
import Theorems.hex_b4.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_HS_SphereMean_radial_coe_of_ne
import Theorems.hex_0c.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_HS_SphereMean_measurable_radial
import Theorems.hex_31.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_HS_SphereMean_map_radial
import Theorems.hex_0b.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_HS_SphereMean_pi_ballP
import Theorems.hex_58.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_HS_SphereMean_map_normalised
import Theorems.hex_4f.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_HS_SphereMean_norm_phi
import Theorems.hex_1f.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_HS_SphereMean_exists_map_eq_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.HS NumberField MeasureTheory Matrix GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HS GlobalTheory.CompanionTheory.Ar.HS.SphereMean
open Metric Set
open scoped ENNReal Pointwise
namespace GlobalTheory.CompanionTheory.Ar.HS.SphereMean
theorem _root_.solution : ∀ (N k : ℕ) (h : HermNorm N) (B : Matrix (Fin N) (Fin N) ℂ)
    (f : MvPolynomial (Fin k × Fin N) ℂ), 1 ≤ N → f ≠ 0 → (h.mat * B)ᴴ * (h.mat * B) = 1 →
    ∫ t : Fin k → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
      Real.log ‖MvPolynomial.eval (fun p : Fin k × Fin N =>
        (B *ᵥ fun a => (t p.1 : EuclideanSpace ℂ (Fin N)) a) p.2) f‖
      ∂(Measure.pi fun _ => Tuple.sphP N) = mahler h k f := by
  intro N k h B f hN hf hU
  have hdet : (h.mat * B).det ≠ 0 := by
    intro h0
    have h3 := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_conjTranspose, h0, mul_zero, Matrix.det_one] at h3
    exact zero_ne_one h3
  have hB : IsUnit B.det := by
    rw [Matrix.det_mul] at hdet
    exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul hdet)
  have h1 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB
  have h2 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
  haveI : Nontrivial (EuclideanSpace ℂ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨p0, hp0⟩ :=
    (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℂ (Fin N))) (r := 1)).2 zero_le_one
  let p : sphere (0 : EuclideanSpace ℂ (Fin N)) 1 := ⟨p0, hp0⟩
  have hsph : Tuple.sphP N = (ballP (volume : Measure (EuclideanSpace ℂ (Fin N)))).map (radial p) := by
    rw [map_radial]
    rfl
  have hmeas : Measurable (fun (z : Fin k → EuclideanSpace ℂ (Fin N)) (i : Fin k) => radial p (z i)) :=
    measurable_pi_lambda _ (fun i => (measurable_radial p).comp (measurable_pi_apply i))
  have hΦ : Continuous (fun t : Fin k → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 =>
      fun q : Fin k × Fin N => (B *ᵥ fun a => (t q.1 : EuclideanSpace ℂ (Fin N)) a) q.2) := by
    refine continuous_pi (fun q => ?_)
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum _ (fun a _ => continuous_const.mul ?_)
    fun_prop
  have hF : Measurable (fun t : Fin k → Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 =>
      Real.log ‖MvPolynomial.eval (fun q : Fin k × Fin N =>
        (B *ᵥ fun a => (t q.1 : EuclideanSpace ℂ (Fin N)) a) q.2) f‖) :=
    Real.measurable_log.comp (continuous_norm.comp ((MvPolynomial.continuous_eval f).comp hΦ)).measurable
  rw [show (Measure.pi fun _ : Fin k => Tuple.sphP N) =
      (Measure.pi fun _ : Fin k => ballP (volume : Measure (EuclideanSpace ℂ (Fin N)))).map
        (fun z i => radial p (z i)) by
    rw [Measure.pi_map_pi (fun _ => (measurable_radial p).aemeasurable), hsph]]
  rw [integral_map hmeas.aemeasurable hF.aestronglyMeasurable, pi_ballP]
  unfold GroundTheory.Heights₂.Heights.mahler GroundTheory.Heights₂.Heights.sphereMean
  rw [average_eq', Measure.restrict_apply_univ]
  let L := (phi (k := k) B B⁻¹ h1 h2).toContinuousLinearEquiv
  have hemb : MeasurableEmbedding (phi (k := k) B B⁻¹ h1 h2) := L.toHomeomorph.measurableEmbedding
  haveI := Measure.pi.isAddHaarMeasure (fun _ : Fin k => (volume : Measure (EuclideanSpace ℂ (Fin N))))
  obtain ⟨a, ha0, ha1, hmap⟩ := exists_map_eq_smul L
    (Measure.pi fun _ : Fin k => (volume : Measure (EuclideanSpace ℂ (Fin N))))
    (volume : Measure (Fin k × Fin N → ℂ))
  have hmap' : (Measure.pi fun _ : Fin k => (volume : Measure (EuclideanSpace ℂ (Fin N)))).map
      (phi (k := k) B B⁻¹ h1 h2) = a • (volume : Measure (Fin k × Fin N → ℂ)) := hmap
  rw [← map_normalised hemb ha0 ha1 hmap', hemb.integral_map]
  have hpre : (phi (k := k) B B⁻¹ h1 h2) ⁻¹' {u | ∀ i, (h.norm fun j => u (i, j)) < 1} =
      Set.pi univ (fun _ => ball (0 : EuclideanSpace ℂ (Fin N)) 1) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies,
      mem_ball_zero_iff]
    exact forall_congr' (fun i => by rw [norm_phi h h1 h2 hU z i])
  rw [hpre]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ z ∂(Measure.pi fun _ : Fin k => (volume : Measure (EuclideanSpace ℂ (Fin N)))),
      ∀ i, z i ≠ 0 := by
    rw [ae_all_iff]
    intro i
    exact measure_eq_zero_iff_ae_notMem.1
      (Measure.pi_eval_preimage_null (fun _ => (volume : Measure (EuclideanSpace ℂ (Fin N))))
        (i := i) (measure_singleton 0))
  filter_upwards [Measure.ae_smul_measure (ae_restrict_of_ae hae) _] with z hz
  have harg : (fun q : Fin k × Fin N =>
      (B *ᵥ fun a => ((radial p (z q.1) : EuclideanSpace ℂ (Fin N)) a)) q.2) =
      (fun ij => ((h.norm fun j => phi (k := k) B B⁻¹ h1 h2 z (ij.1, j) : ℝ) : ℂ)⁻¹ *
        phi (k := k) B B⁻¹ h1 h2 z ij) := by
    funext q
    rw [norm_phi h h1 h2 hU z q.1, radial_coe_of_ne p (hz q.1)]
    show (B *ᵥ fun a => ((‖z q.1‖⁻¹ • z q.1 : EuclideanSpace ℂ (Fin N)) a)) q.2 =
      ((‖z q.1‖ : ℝ) : ℂ)⁻¹ * (B *ᵥ fun a => z q.1 a) q.2
    have e : (fun a => ((‖z q.1‖⁻¹ • z q.1 : EuclideanSpace ℂ (Fin N)) a)) =
        (((‖z q.1‖ : ℝ) : ℂ)⁻¹) • (fun a => z q.1 a) := by
      funext a
      rw [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_inv, ← Complex.real_smul]
      rfl
    rw [e, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact congrArg (fun u => Real.log ‖MvPolynomial.eval u f‖) harg
end GlobalTheory.CompanionTheory.Ar.HS.SphereMean
