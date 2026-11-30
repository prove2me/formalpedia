-- Prove2me | solution 1 for PI.OmLocU.sdVolH_of_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:50:32.833903+00:00
-- url     : https://prove2.me/submissions/11f5f449-7b94-40c6-baf8-680ae23f0c19

import Mathlib
import Definitions.hex_26.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OmAtComplZero
import Definitions.hex_5a.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_VolSqMulIndex
import Definitions.hex_2b.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHL
import Definitions.hex_36.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExistsUnifFv
import Definitions.hex_1e.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_PairHermZeroRight
import Theorems.hex_40.hex_0d.Thm_PI_OmLocU_dV_int
import Theorems.hex_17.hex_c6.Thm_PI_OmLocU_dV_ne_zero
import Theorems.hex_c3.hex_8d.Thm_PI_OmLocU_psiV_zero
import Theorems.hex_06.hex_34.Thm_P2M_RH_PI_OmLocU_unif_ne_zero_b2d2226db4b46d94
import Theorems.hex_79.hex_be.Thm_P2M_RH_PI_OmLocU_unif_int_d5189064bcea3ec8
import Theorems.hex_42.hex_e9.Thm_PI_OmLocU_smul_mem_HO
import Theorems.hex_0b.hex_7b.Thm_PI_OmLocU_hermitianDivisible_eq_smul
import Theorems.hex_e7.hex_f7.Thm_PI_OmLocU_pairHerm_smul_left
import Theorems.hex_19.hex_83.Thm_PI_OmLocU_pairHerm_zero_right
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_68.Thm_PI_OmLocU_Sd_ann_eq_cond
import Theorems.hex_aa.hex_55.Thm_PI_OmLocU_Sd_vol_sq_mul_index
import Theorems.hex_05.hex_a6.Thm_PI_OmLocU_absV_dV_pos
import Theorems.hex_1c.hex_f5.Thm_PI_OmLocU_qv_pos
import Theorems.hex_6c.hex_e2.Thm_PI_VolStabSW_HasDens_le
import Theorems.hex_9d.hex_24.Thm_PI_VolStabSW_SdUniqW_pairHerm_add
import Theorems.hex_72.hex_cd.Thm_PI_VolStabSW_SdUniqW_psiV_add
import Theorems.hex_50.hex_05.Thm_PI_VolStabSW_isCompact_smulSub
import Theorems.hex_7a.hex_3d.Thm_PI_VolStabSW_isOpen_smulSub
import Theorems.hex_fa.hex_75.Thm_PI_VolStabSW_measure_eq_relIndex_mul
import Theorems.hex_ff.hex_68.Thm_PI_VolStabSW_mem_smulSub
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory PI.VolStabSW
  PI.VolStabSW.SdUniqW PI.VolStabSW.LatFactsW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))
namespace PI.OmLocU
theorem _root_.solution (a : ℕ) (hC : CondV σ J ψ v) (hT : TopH σ v a) (hD : DualH σ J ψ v a)
    (hI : IdxHO σ v a) : SdVolH σ J ψ v a := by
  intro hS hU hν ϖ hϖ
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have hϖ0 := unif_ne_zero v hϖ
  have hd0 := dV_ne_zero v
  have hνsd : SdHerm F E σ (Fv F v) (psiV F ψ v) a (dT σ ψ v a) := by
    simp only [dT, dif_pos hν]
    exact hν.choose_spec
  have := hνsd.1
  set ν := dT σ ψ v a with hνdef
  set L := HO σ v a with hLdef
  set L' := smulSub (dV v)⁻¹ L with hL'def
  obtain ⟨hLc, hLo⟩ := hT
  have hL'c : IsCompact (L' : Set (HermR (Fv F v) σ a)) := isCompact_smulSub _ L hLc
  have hL'o : IsOpen (L' : Set (HermR (Fv F v) σ a)) := isOpen_smulSub _ (inv_ne_zero hd0) L hLo
  have hχ : ∀ x t y : HermR (Fv F v) σ a, psiV F ψ v (pairHerm (Fv F v) σ a (t + x) y) =
      psiV F ψ v (pairHerm (Fv F v) σ a t y) * psiV F ψ v (pairHerm (Fv F v) σ a x y) := by
    intro x t y
    rw [pairHerm_add, psiV_add]
  have h0 : ∀ y : HermR (Fv F v) σ a, psiV F ψ v (pairHerm (Fv F v) σ a y 0) = 1 := by
    intro y
    rw [pairHerm_zero_right, psiV_zero]
  have hA : ann (fun S T => psiV F ψ v (pairHerm (Fv F v) σ a S T)) (L : Set (HermR (Fv F v) σ a)) =
      L' := by
    rw [Sd.ann_eq_cond v (psiV F ψ v) (dV v) (pairHerm (Fv F v) σ a) _ (hC hS)]
    · exact hD hS hU
    · intro s hs x hx
      exact ⟨s • x, smul_mem_HO σ v hs hx, fun y => pairHerm_smul_left σ v s x y⟩
  have hle : L ≤ L' := by
    intro S hS'
    rw [hL'def, mem_smulSub]
    refine ⟨dV v • S, smul_mem_HO σ v (dV_int v) hS', ?_⟩
    rw [smul_smul, inv_mul_cancel₀ hd0, one_smul]
  obtain ⟨hN1, hN2⟩ := hI hU ϖ hϖ
  have hNz : L.relIndex L' ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero] at hN1
    have := Real.rpow_pos_of_pos (absV_dV_pos v) (-((a : ℝ) ^ 2))
    linarith
  have key := Sd.vol_sq_mul_index hνsd hχ h0 L L' hLc hLo hL'c hL'o hA hle hNz
  rw [hN1] at key
  have hp := absV_dV_pos v
  have hvolL : ν.real (L : Set (HermR (Fv F v) σ a)) = absV v (dV v) ^ ((a : ℝ) ^ 2 / 2) := by
    have e1 : absV v (dV v) ^ (-((a : ℝ) ^ 2)) = (absV v (dV v) ^ ((a : ℝ) ^ 2))⁻¹ :=
      Real.rpow_neg hp.le _
    have e2 : (absV v (dV v) ^ ((a : ℝ) ^ 2 / 2)) ^ 2 = absV v (dV v) ^ ((a : ℝ) ^ 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
      norm_num
    have hA2 : 0 < absV v (dV v) ^ ((a : ℝ) ^ 2) := Real.rpow_pos_of_pos hp _
    rw [e1] at key
    have e3 : ν.real (L : Set (HermR (Fv F v) σ a)) ^ 2 = (absV v (dV v) ^ ((a : ℝ) ^ 2 / 2)) ^ 2 := by
      rw [e2]
      field_simp at key
      linarith
    exact (pow_left_inj₀ measureReal_nonneg (Real.rpow_pos_of_pos hp _).le two_ne_zero).1 e3
  have hle2 : smulSub ϖ L ≤ L := by
    intro S hS'
    rw [mem_smulSub] at hS'
    obtain ⟨p, hp', rfl⟩ := hS'
    exact smul_mem_HO σ v (unif_int v hϖ) hp'
  have hPo : IsOpen (smulSub ϖ L : Set (HermR (Fv F v) σ a)) := isOpen_smulSub _ hϖ0 L hLo
  have hPc : IsCompact (smulSub ϖ L : Set (HermR (Fv F v) σ a)) := isCompact_smulSub _ L hLc
  have hNz2 : (smulSub ϖ L).relIndex L ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero] at hN2
    have := pow_pos (qv_pos v) (a ^ 2)
    linarith
  have h2 := PI.VolStabSW.measure_eq_relIndex_mul ν (smulSub ϖ L) L hle2 hLo.measurableSet
    hPo.measurableSet hNz2
  have h3 : ν.real (L : Set (HermR (Fv F v) σ a)) =
      ((smulSub ϖ L).relIndex L : ℝ) * ν.real (smulSub ϖ L : Set (HermR (Fv F v) σ a)) := by
    rw [measureReal_def, measureReal_def, h2, ENNReal.toReal_mul]
    simp
  rw [hN2, hvolL] at h3
  rw [hermitianDivisible_eq_smul σ v hϖ0, ← ENNReal.ofReal_toReal hPc.measure_lt_top.ne, ← measureReal_def]
  congr 1
  have hq := pow_pos (qv_pos v) (a ^ 2)
  have e4 : qv v ^ (-((a : ℤ) ^ 2)) = (qv v ^ (a ^ 2))⁻¹ := by
    rw [zpow_neg]
    congr 1
  rw [e4, h3]
  field_simp
end PI.OmLocU
