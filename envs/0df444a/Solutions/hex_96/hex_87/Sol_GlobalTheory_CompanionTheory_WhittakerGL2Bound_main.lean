-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhittakerGL2Bound.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:58:04.846594+00:00
-- url     : https://prove2.me/submissions/043aab9a-edbb-4378-a584-19f1500f7c9c

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Definitions.hex_df.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeminormCompUnitaryLe
import Definitions.hex_97.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegral
import Definitions.hex_5b.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDecayProductLeRatioPow
import Definitions.hex_bf.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl2ComplexIwasawaDecomposition
import Definitions.hex_38.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteBoundComplex
import Definitions.hex_d3.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL2BoundComplex
import Theorems.hex_be.hex_55.Thm_GlobalTheory_CompanionTheory_WhittakerGL2Bound_sF_decay_pow
import Theorems.hex_34.hex_cf.Thm_GlobalTheory_CompanionTheory_WhittakerGL2Bound_tint_log
import Theorems.hex_f3.hex_ab.Thm_GlobalTheory_CompanionTheory_WhittakerGL2Bound_dd_mul_le
import Theorems.hex_a1.hex_b8.Thm_GlobalTheory_CompanionTheory_AbsoluteW2Bounds_pS_nonneg
import Theorems.hex_ac.hex_c3.Thm_GlobalTheory_CompanionTheory_GodementFE_Iwasawa_gl2_complex_iwasawa
import Theorems.hex_27.hex_a9.Thm_GlobalTheory_CompanionTheory_GodementFE_TInt_tint
import Theorems.hex_5f.hex_24.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_pS_nonneg
import Theorems.hex_49.hex_72.Thm_GlobalTheory_CompanionTheory_GodementFE_dd_pos
import Theorems.hex_42.hex_84.Thm_GlobalTheory_CompanionTheory_GodementFE_norm_whittakerGL2_triangular_le
import Theorems.hex_2c.hex_36.Thm_GlobalTheory_CompanionTheory_UnitaryCompSchwartz_comp_unitary_bounded
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerGL2Bound
namespace GlobalTheory.CompanionTheory.WhittakerGL2Bound
theorem _root_.solution : Ad3.K.LC.C.WhittakerSchwartzBound := by
  intro k _ N
  obtain ⟨C1, N1, hC1, b1⟩ := sF_decay_pow N
  obtain ⟨C2, hC2, b2⟩ := GlobalTheory.CompanionTheory.UnitaryCompSchwartz.comp_unitary_bounded N1
  obtain ⟨c, hc, b3⟩ := tint_log
  obtain ⟨c', _, b5⟩ := GlobalTheory.CompanionTheory.GodementFE.TInt.tint 1 one_pos (by norm_num)
  refine ⟨C1 * C2 * c, N1, fun f M hM => ?_⟩
  obtain ⟨κ, b, R, hR, hR2, hκ, hκd, hMκ⟩ := GlobalTheory.CompanionTheory.GodementFE.Iwasawa.gl2_complex_iwasawa M hM
  obtain ⟨f', hf', hP⟩ := b2 κ hκ f
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hDn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR.le]
  set A : ℂ := M.det / (R : ℂ) with hA
  have hA0 : A ≠ 0 := div_ne_zero hM hRc
  have hAp : 0 < ‖A‖ := norm_pos_iff.2 hA0
  set s : ℝ := ‖A‖ / ‖(R : ℂ)‖ with hs
  have hs0 : 0 < s := div_pos hAp (norm_pos_iff.2 hRc)
  have hY : Yb M = s ^ 2 := by
    rw [Yb, ← hR2, hs, hA, norm_div, hDn]
    field_simp
  have hY12 : Yb M ^ ((1 : ℝ) / 2) = s := by
    rw [hY, ← Real.sqrt_eq_rpow, Real.sqrt_sq hs0.le]
  have hQ0 : 0 ≤ pS N1 f' := GlobalTheory.CompanionTheory.AbsoluteW2Bounds.pS_nonneg N1 f'
  have hQ1 : 0 ≤ pS N1 f := GlobalTheory.CompanionTheory.AbsoluteW2Bounds.pS_nonneg N1 f
  have h3 := norm_whittakerGL2_triangular_le k f f' κ A b (R : ℂ) hA0 hRc hκd hf'
  rw [← hMκ] at h3
  obtain ⟨i5, -⟩ := b5 A (R : ℂ) hA0 hRc
  set w : ℝ := ((1 + s ^ 2)⁻¹) ^ N with hw
  have hw0 : 0 ≤ w := by positivity
  set K : ℝ := C1 * pS N1 f' * w with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ t : ℂ, t ≠ 0 → (‖t‖ ^ 2)⁻¹ * ‖sF f' (t * A) (t * (R : ℂ))⁻¹‖ ≤
      K * ((‖t‖ ^ 2)⁻¹ * (dd (t * A) * dd (t * (R : ℂ))⁻¹)) := by
    intro t ht
    have htp : 0 < ‖t‖ := norm_pos_iff.2 ht
    set p : ℝ := dd (t * A) * dd (t * (R : ℂ))⁻¹ with hp
    have hp0 : 0 ≤ p := mul_nonneg (dd_pos _).le (dd_pos _).le
    have hps : p ≤ (1 + s ^ 2)⁻¹ := by
      have e : ‖t * A‖ * ‖(t * (R : ℂ))⁻¹‖ = s := by
        rw [norm_inv, norm_mul, norm_mul, hs]
        field_simp
      have := dd_mul_le (t * A) (t * (R : ℂ))⁻¹
      rwa [e] at this
    have hpow : p ^ (N + 1) ≤ w * p := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp0 hps N) hp0
    have h1 := b1 f' (t * A) (t * (R : ℂ))⁻¹
    have h2 : ‖sF f' (t * A) (t * (R : ℂ))⁻¹‖ ≤ K * p :=
      h1.trans (by
        calc C1 * pS N1 f' * p ^ (N + 1) ≤ C1 * pS N1 f' * (w * p) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = K * p := by rw [hK]; ring)
    calc (‖t‖ ^ 2)⁻¹ * ‖sF f' (t * A) (t * (R : ℂ))⁻¹‖ ≤ (‖t‖ ^ 2)⁻¹ * (K * p) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hint : ∫ t : ℂ, (‖t‖ ^ 2)⁻¹ * ‖sF f' (t * A) (t * (R : ℂ))⁻¹‖ ≤
      K * ∫ t : ℂ, (‖t‖ ^ 2)⁻¹ * (dd (t * A) * dd (t * (R : ℂ))⁻¹) := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun t => by positivity)
      (i5.const_mul _) ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))] with t ht
    exact hpt t ht
  have hJ := b3 A (R : ℂ) hA0 hRc
  rw [← hs] at hJ
  set L : ℝ := 1 + |Real.log (s ^ 2)| with hL
  have hL0 : 0 ≤ L := by positivity
  have hfin : ‖W2 k f M‖ ≤ s * (K * (c * L)) := by
    have e : ‖A‖ * ‖(R : ℂ)‖⁻¹ = s := by rw [hs, div_eq_mul_inv]
    rw [e] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left
      (hint.trans (mul_le_mul_of_nonneg_left hJ hK0)) hs0.le)
  rw [hY12, hY, ← hL]
  have hwe : w = 1 / (1 + s ^ 2) ^ N := by rw [hw, inv_pow, one_div]
  have hCQ : C1 * pS N1 f' ≤ C1 * (C2 * pS N1 f) := mul_le_mul_of_nonneg_left hP hC1
  calc ‖W2 k f M‖ ≤ s * (K * (c * L)) := hfin
    _ = (C1 * pS N1 f') * (s * w * c * L) := by rw [hK]; ring
    _ ≤ (C1 * (C2 * pS N1 f)) * (s * w * c * L) :=
        mul_le_mul_of_nonneg_right hCQ (by positivity)
    _ = _ := by rw [hwe]; ring
end GlobalTheory.CompanionTheory.WhittakerGL2Bound
