-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.fibreProper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:50:55.253076+00:00
-- url     : https://prove2.me/submissions/837456b8-76e5-41f8-9d93-7664e5462139

import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_4a.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FixedPointsGramVector
import Definitions.hex_9c.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_IsoRightInv
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_ca.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_NsqMulVecLe
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_2c.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PointwiseBoundHolds
import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Theorems.hex_f6.hex_73.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_isoUnif
import Theorems.hex_2b.hex_aa.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_uw_fix
import Theorems.hex_4e.hex_2f.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_flagStabilizer_fixes_frame
import Theorems.hex_26.hex_5b.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_inv_fix
import Theorems.hex_b4.hex_9f.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_gramVec_cont
import Theorems.hex_01.hex_6f.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_fam_det
import Theorems.hex_07.hex_78.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_fam_psd
import Theorems.hex_95.hex_56.Thm_Formalism_FourierDecayAlt_P_B2x2_inv_eq
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_f8.hex_f9.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_inv_fix
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_f0.hex_77.Thm_Formalism_FourierDecayAlt_P_Ux10_hpk_herm
import Theorems.hex_55.hex_62.Thm_Formalism_FourierDecayAlt_P_Ux1_hpk_herm
import Theorems.hex_7d.hex_eb.Thm_Formalism_FourierDecayAlt_P_Ux3_hpk_herm
import Theorems.hex_18.hex_40.Thm_Formalism_FourierDecayAlt_P_Ux3_hpk_sq
import Theorems.hex_5a.hex_71.Thm_Formalism_FourierDecayAlt_Q_TInvW_inv_fix
import Theorems.hex_5f.hex_c2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_hpk_sq
import Theorems.hex_ab.hex_f0.Thm_PI_PolynomialProperness_CoreW_eN_sq
import Theorems.hex_af.hex_43.Thm_PI_PolynomialProperness_CoreW_gram_image
import Theorems.hex_63.hex_9d.Thm_PI_PolynomialProperness_CoreW_psd_image
import Theorems.hex_49.hex_ea.Thm_PI_PolynomialProperness_GN_det_isUnit
import Theorems.hex_4f.hex_ff.Thm_PI_PolynomialProperness_GN_gN_inv
import Theorems.hex_6f.hex_c5.Thm_PI_PolynomialProperness_GN_gN_mul_le
import Theorems.hex_e0.hex_4e.Thm_PI_PolynomialProperness_GN_gN_nonneg
import Theorems.hex_f9.hex_48.Thm_PI_PolynomialProperness_GN_hpk_herm
import Theorems.hex_2d.hex_76.Thm_PI_PolynomialProperness_GN_hpk_sq
import Theorems.hex_42.hex_9e.Thm_PI_PolynomialProperness_GN_inv_eq
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_fa.hex_20.Thm_PI_PolynomialProperness_GN_inv_mul
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_c5.hex_d4.Thm_PI_PolynomialProperness_gN_sq_cols
import Theorems.hex_39.hex_04.Thm_PI_PolynomialProperness_nsq_mulVec_le
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_c5.hex_71.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_inv_fix
import Theorems.hex_e0.hex_8d.Thm_PI_QuotSetU_UnitaryGroupMassFormula_unitary_weyl_compact
import Theorems.hex_f0.hex_26.Thm_PI_UnitaryGroupMassFormula_DLm_gN_cont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt PI.PolynomialProperness PI.PolynomialProperness.CoreW
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (hstd : C2.Std k r z z') (Kg : Set (B.Mat k r))
    (hK : IsCompact Kg) (hKpos : ∀ g ∈ Kg, C2.PosPt k r z z' g) (R : ℝ) :
    ∃ Rp : ℝ, ∀ g ∈ Kg, ∀ h ∈ UWset k r z, ∀ n ∈ C2.N0set k r z, ∀ h' ∈ UWset k r z',
      ∀ n' ∈ C2.N0set k r z', B.gN (h⁻¹ * n⁻¹ * g * n' * h') ≤ R →
        B.gN h ≤ Rp ∧ B.gN n ≤ Rp ∧ B.gN h' ≤ Rp ∧ B.gN n' ≤ Rp := by
  have hz : C2.StdZ k r z := hstd.2.1
  have hz' : C2.StdZ k r z' := hstd.2.2
  have hH : (Hpk k r)ᴴ = Hpk k r := GN.hpk_herm k r
  have hHH : Hpk k r * Hpk k r = 1 := GN.hpk_sq k r
  obtain ⟨Cu, hCu⟩ := (PI.QuotSetU.UnitaryGroupMassFormula.unitary_weyl_compact k r z hz.1 hz.2).exists_bound_of_continuousOn
    (PI.UnitaryGroupMassFormula.DLm.gN_cont k r).continuousOn
  obtain ⟨Cu', hCu'⟩ := (PI.QuotSetU.UnitaryGroupMassFormula.unitary_weyl_compact k r z' hz'.1 hz'.2).exists_bound_of_continuousOn
    (PI.UnitaryGroupMassFormula.DLm.gN_cont k r).continuousOn
  have hUb : ∀ h ∈ UWset k r z, B.gN h ≤ Cu := fun h hh =>
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hCu h hh)
  have hUb' : ∀ h ∈ UWset k r z', B.gN h ≤ Cu' := fun h hh =>
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hCu' h hh)
  obtain ⟨C1, hC1⟩ := isoUnif (Hpk k r) hH hHH (fun g => gramVec k r z z' g) Kg hK
    (gramVec_cont z z').continuousOn (fun g hg => fam_det z z' hstd (hKpos g hg))
    (fun g hg => fam_psd z z' hstd (hKpos g hg))
  have hc2 : Continuous fun g : B.Mat k r => fun i => (Hpk k r * gᴴ * Hpk k r) *ᵥ gramVec k r z z' g i :=
    continuous_pi fun i => ((continuous_const.mul continuous_id.matrix_conjTranspose).mul continuous_const).matrix_mulVec
      ((continuous_apply i).comp (gramVec_cont z z'))
  have hinvG : ∀ g ∈ Kg, (Hpk k r * gᴴ * Hpk k r) = g⁻¹ := fun g hg => (GN.inv_eq (hKpos g hg).1).symm
  obtain ⟨C2, hC2⟩ := isoUnif (Hpk k r) hH hHH
    (fun g i => (Hpk k r * gᴴ * Hpk k r) *ᵥ gramVec k r z z' g i) Kg hK hc2.continuousOn
    (fun g hg => by
      rw [hinvG g hg, gram_image (Hpk k r) g⁻¹ (GN.inv_mem (hKpos g hg).1)]
      exact fam_det z z' hstd (hKpos g hg))
    (fun g hg => by
      rw [hinvG g hg]
      exact psd_image (Hpk k r) g⁻¹ hHH (GN.inv_mem (hKpos g hg).1) _ (fam_psd z z' hstd (hKpos g hg)))
  obtain ⟨Kf, hKf⟩ : ∃ Kf : ℝ, Kf = ∑ a, nsq (fvec k r z a) + ∑ b, nsq (fvec k r z' b) := ⟨_, rfl⟩
  have hKf0 : 0 ≤ Kf := hKf ▸ add_nonneg (Finset.sum_nonneg fun a _ => by rw [← eN_sq]; positivity)
    (Finset.sum_nonneg fun a _ => by rw [← eN_sq]; positivity)
  have hfa : ∀ a, nsq (fvec k r z a) ≤ Kf := fun a => by
    have h1 := Finset.single_le_sum (f := fun a => nsq (fvec k r z a))
      (fun a _ => by rw [← eN_sq]; positivity) (Finset.mem_univ a)
    have h2 : 0 ≤ ∑ b, nsq (fvec k r z' b) := Finset.sum_nonneg fun a _ => by rw [← eN_sq]; positivity
    rw [hKf]; linarith
  have hfb : ∀ b, nsq (fvec k r z' b) ≤ Kf := fun b => by
    have h1 := Finset.single_le_sum (f := fun b => nsq (fvec k r z' b))
      (fun a _ => by rw [← eN_sq]; positivity) (Finset.mem_univ b)
    have h2 : 0 ≤ ∑ a, nsq (fvec k r z a) := Finset.sum_nonneg fun a _ => by rw [← eN_sq]; positivity
    rw [hKf]; linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = Kf + R ^ 2 * Kf := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hKdef ▸ add_nonneg hKf0 (mul_nonneg (sq_nonneg _) hKf0)
  obtain ⟨Bv, hBv⟩ : ∃ Bv : ℝ, Bv = ∑ j, nsq (bvec j : Fin (2 * r + k + 1) → ℂ) := ⟨_, rfl⟩
  have hBv0 : 0 ≤ Bv := hBv ▸ Finset.sum_nonneg fun a _ => by rw [← eN_sq]; positivity

  have hcols : ∀ (C : ℝ) (t : B.Mat k r), (∀ v, nsq (t *ᵥ v) ≤ C * (1 + K) ^ 2 * nsq v) →
      B.gN t ≤ Real.sqrt (C * (1 + K) ^ 2 * Bv) := fun C t ht => by
    apply Real.le_sqrt_of_sq_le
    rw [gN_sq_cols, hBv, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => ht _
  refine ⟨max (max Cu Cu') (max (Cu * Real.sqrt (C1 * (1 + K) ^ 2 * Bv))
    (Cu' * Real.sqrt (C2 * (1 + K) ^ 2 * Bv))), ?_⟩
  intro g hg h hh n hn h' hh' n' hn' hy
  have hhG : h ∈ B.GV k r := hh.1
  have hnG : n ∈ B.GV k r := hn.1.1
  have hh'G : h' ∈ B.GV k r := hh'.1
  have hn'G : n' ∈ B.GV k r := hn'.1.1
  have hgG : g ∈ B.GV k r := (hKpos g hg).1
  obtain ⟨y, hydef⟩ : ∃ y, y = h⁻¹ * n⁻¹ * g * n' * h' := ⟨_, rfl⟩
  rw [← hydef] at hy
  have hyG : y ∈ B.GV k r := by
    rw [hydef]
    exact GN.mul_mem (GN.mul_mem (GN.mul_mem (GN.mul_mem (GN.inv_mem hhG) (GN.inv_mem hnG))
    hgG) hn'G) hh'G
  have hy0 : 0 ≤ B.gN y := GN.gN_nonneg y
  have hy2 : B.gN y ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hy0 hy 2
  have hCu0 : 0 ≤ Cu := (GN.gN_nonneg h).trans (hUb h hh)
  have hCu0' : 0 ≤ Cu' := (GN.gN_nonneg h').trans (hUb' h' hh')

  obtain ⟨t, htdef⟩ : ∃ t, t = h⁻¹ * n⁻¹ := ⟨_, rfl⟩
  have htG : t ∈ B.GV k r := by
    rw [htdef]
    exact GN.mul_mem (GN.inv_mem hhG) (GN.inv_mem hnG)
  have htf : ∀ a, t *ᵥ fvec k r z a = fvec k r z a := fun a => by
    rw [htdef, ← mulVec_mulVec, inv_fix hnG (flagStabilizer_fixes_frame z hz hn a), inv_fix hhG (uw_fix z hz hh a)]
  have hty : ∀ b, t *ᵥ (g *ᵥ fvec k r z' b) = y *ᵥ fvec k r z' b := fun b => by
    rw [hydef, htdef]
    conv_rhs => rw [← mulVec_mulVec, uw_fix z' hz' hh' b, ← mulVec_mulVec, flagStabilizer_fixes_frame z' hz' hn' b]
    rw [mulVec_mulVec]
  have ht := hC1 g hg t htG K hK0 (fun i => by
    rcases i with a | b
    · show nsq (t *ᵥ fvec k r z a) ≤ K
      rw [htf a]
      have := hfa a
      rw [hKdef]; linarith [mul_nonneg (sq_nonneg R) hKf0]
    · show nsq (t *ᵥ (g *ᵥ fvec k r z' b)) ≤ K
      rw [hty b]
      calc nsq (y *ᵥ fvec k r z' b) ≤ B.gN y ^ 2 * nsq (fvec k r z' b) := nsq_mulVec_le _ _
        _ ≤ R ^ 2 * Kf := mul_le_mul hy2 (hfb b) (by rw [← eN_sq]; positivity) (sq_nonneg _)
        _ ≤ K := by rw [hKdef]; linarith)
  have htb := hcols C1 t ht

  obtain ⟨t', ht'def⟩ : ∃ t', t' = h'⁻¹ * n'⁻¹ := ⟨_, rfl⟩
  have ht'G : t' ∈ B.GV k r := by
    rw [ht'def]
    exact GN.mul_mem (GN.inv_mem hh'G) (GN.inv_mem hn'G)
  have ht'f : ∀ b, t' *ᵥ fvec k r z' b = fvec k r z' b := fun b => by
    rw [ht'def, ← mulVec_mulVec, inv_fix hn'G (flagStabilizer_fixes_frame z' hz' hn' b), inv_fix hh'G (uw_fix z' hz' hh' b)]
  have hyinv : y⁻¹ = h'⁻¹ * n'⁻¹ * g⁻¹ * n * h := by
    rw [hydef]
    simp only [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (GN.det_isUnit hnG),
      Matrix.nonsing_inv_nonsing_inv _ (GN.det_isUnit hhG), Matrix.mul_assoc]
  have ht'y : ∀ a, t' *ᵥ (g⁻¹ *ᵥ fvec k r z a) = y⁻¹ *ᵥ fvec k r z a := fun a => by
    rw [hyinv, ht'def]
    conv_rhs => rw [← mulVec_mulVec, uw_fix z hz hh a, ← mulVec_mulVec, flagStabilizer_fixes_frame z hz hn a]
    rw [mulVec_mulVec]
  have ht' := hC2 g hg t' ht'G K hK0 (fun i => by
    rcases i with a | b
    · show nsq (t' *ᵥ ((Hpk k r * gᴴ * Hpk k r) *ᵥ fvec k r z a)) ≤ K
      rw [hinvG g hg, ht'y a]
      calc nsq (y⁻¹ *ᵥ fvec k r z a) ≤ B.gN y⁻¹ ^ 2 * nsq (fvec k r z a) := nsq_mulVec_le _ _
        _ = B.gN y ^ 2 * nsq (fvec k r z a) := by rw [GN.gN_inv hyG]
        _ ≤ R ^ 2 * Kf := mul_le_mul hy2 (hfa a) (by rw [← eN_sq]; positivity) (sq_nonneg _)
        _ ≤ K := by rw [hKdef]; linarith
    · show nsq (t' *ᵥ ((Hpk k r * gᴴ * Hpk k r) *ᵥ (g *ᵥ fvec k r z' b))) ≤ K
      rw [hinvG g hg, mulVec_mulVec (fvec k r z' b) g⁻¹ g, GN.inv_mul hgG, one_mulVec, ht'f b]
      have := hfb b
      rw [hKdef]; linarith [mul_nonneg (sq_nonneg R) hKf0])
  have ht'b := hcols C2 t' ht'

  have hnt : n⁻¹ = h * t := by
    rw [htdef, ← Matrix.mul_assoc, GN.mul_inv hhG, Matrix.one_mul]
  have hnt' : n'⁻¹ = h' * t' := by
    rw [ht'def, ← Matrix.mul_assoc, GN.mul_inv hh'G, Matrix.one_mul]
  have hnb : B.gN n ≤ Cu * Real.sqrt (C1 * (1 + K) ^ 2 * Bv) := by
    rw [← GN.gN_inv hnG, hnt]
    exact (GN.gN_mul_le _ _).trans (mul_le_mul (hUb h hh) htb (GN.gN_nonneg _) hCu0)
  have hnb' : B.gN n' ≤ Cu' * Real.sqrt (C2 * (1 + K) ^ 2 * Bv) := by
    rw [← GN.gN_inv hn'G, hnt']
    exact (GN.gN_mul_le _ _).trans (mul_le_mul (hUb' h' hh') ht'b (GN.gN_nonneg _) hCu0')
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hUb h hh).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact hnb.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hUb' h' hh').trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact hnb'.trans ((le_max_right _ _).trans (le_max_right _ _))
end Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
