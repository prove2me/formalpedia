-- Prove2me | solution 1 for MainStatements.BetaInf.side_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:42:52.980358+00:00
-- url     : https://prove2.me/submissions/83c9ab6a-b3b5-4934-9458-525ff0fc48f3

import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_a2.hex_18.Def_Development_WeilBound_CoreStatements_BetaInfinityCoefficients_MatrixCoefficientRankOneSchur
import Theorems.hex_a5.hex_e7.Thm_MainStatements_BetaInf_inv_inv_uw
import Theorems.hex_c5.hex_fb.Thm_MainStatements_BetaInf_skew_mp
import Theorems.hex_b0.hex_fb.Thm_Formalism_FourierDecayAlt_P_B7_ae_mem
import Theorems.hex_ff.hex_9f.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_uw_inv
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_cb.hex_51.Thm_Formalism_QuantumDeterminants_unitary_weyl_normal_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MainStatements MainStatements.BetaInf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.QuantumDeterminants MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
namespace MainStatements.BetaInf
theorem _root_.solution [CompleteSpace Wp] {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) {μW μN : Measure (Mt k r)}
    (hW : B.IsHaarOn (UWset k r z) μW) (hN : B.IsHaarOn (Nset k r) μN)
    (hc : ∀ h ∈ UWset k r z, μN.map (conjM h) = μN) (π : Mx k r → (Wp →L[ℂ] Wp)) (σ : Mx k r → (H →L[ℂ] H))
    (w0 : H) (a : Wp) (ha : a ≠ 0) (hbe : be z cStd π σ μW μN w0 w0 = (innerSL ℂ a).smulRight a) :
    Integrable (sideF z π σ w0 a) (μW.prod μN) ∧ ∫ p, sideF z π σ w0 a p ∂(μW.prod μN) = ((‖a‖ ^ 4 : ℝ) : ℂ) := by
  have := P.B7.sf hW
  have := P.B7.sf hN
  set L : (Wp →L[ℂ] Wp) →L[ℂ] ℂ := (innerSL ℂ a).comp (ContinuousLinearMap.apply ℂ Wp a) with hL
  have hLv : L ((innerSL ℂ a).smulRight a) = ((‖a‖ ^ 4 : ℝ) : ℂ) := by
    simp only [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    simp only [RCLike.ofReal_eq_complex_ofReal]
    ring
  have hint : Integrable (beInt z cStd π σ w0 w0) (μW.prod μN) := by
    by_contra hn
    have h0 : be z cStd π σ μW μN w0 w0 = 0 := integral_undef hn
    rw [hbe] at h0
    rw [h0, map_zero] at hLv
    have : (‖a‖ ^ 4 : ℝ) = 0 := by exact_mod_cast hLv.symm
    exact ha (norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 this))
  have hG : Integrable (fun p => L (beInt z cStd π σ w0 w0 p)) (μW.prod μN) := L.integrable_comp hint
  have hGi : ∫ p, L (beInt z cStd π σ w0 w0 p) ∂(μW.prod μN) = ((‖a‖ ^ 4 : ℝ) : ℂ) := by
    rw [L.integral_comp_comm hint, ← hLv, ← hbe]
    rfl
  have hT := skew_mp hW hN hc
  have hae : sideF z π σ w0 a =ᵐ[μW.prod μN] (fun p => L (beInt z cStd π σ w0 w0 p)) ∘ skew := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (P.B7.ae_mem hW),
      Measure.quasiMeasurePreserving_snd.ae (P.B7.ae_mem hN)] with p hh hn
    obtain ⟨hi, h1, h2⟩ := P.MatrixMultiplicationContinuity.uw_inv hh
    have em : (Matrix.of (skew p).2 : Mx k r) = (Matrix.of p.1)⁻¹ * Matrix.of p.2 * Matrix.of p.1 := rfl
    have e1 : (Matrix.of (skew p).1 : Mx k r) = Matrix.of p.1 := rfl
    have eψ : psi k r z cStd ((Matrix.of p.1)⁻¹ * Matrix.of p.2 * Matrix.of p.1) = psi k r z cStd (Matrix.of p.2) := by
      have := (Formalism.QuantumDeterminants.unitary_weyl_normal_holds k r z hz _ hi _ hn).2
      rw [inv_inv_uw hh] at this
      unfold psi
      rw [this]
    have eh : (Matrix.of p.1 : Mx k r) * ((Matrix.of p.1)⁻¹ * Matrix.of p.2 * Matrix.of p.1) =
        Matrix.of p.2 * Matrix.of p.1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    simp only [Function.comp_apply, beInt, em, e1, eψ, eh, hL, sideF, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, _root_.smul_apply, innerSL_apply_apply, inner_smul_right]
  refine ⟨((hT.integrable_comp hG.aestronglyMeasurable).2 hG).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, ← hGi]
  have hm := integral_map (μ := μW.prod μN) hT.measurable.aemeasurable
    (f := fun p => L (beInt z cStd π σ w0 w0 p)) (by rw [hT.map_eq]; exact hG.aestronglyMeasurable)
  rw [hT.map_eq] at hm
  exact hm.symm
end MainStatements.BetaInf
