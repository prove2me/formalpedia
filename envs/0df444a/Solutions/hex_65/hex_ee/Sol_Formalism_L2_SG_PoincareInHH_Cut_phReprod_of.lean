-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.phReprod_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:34:32.159689+00:00
-- url     : https://prove2.me/submissions/5cd06b4f-452c-4a82-8aa5-e1c8a6083928

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Theorems.hex_df.hex_f5.Thm_Formalism_L2_SG_PoincareInHH_Cut_ph_conv
import Theorems.hex_18.hex_67.Thm_Formalism_L2_SG_PoincareInHH_Cut_exists_compact_nhds_level
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_06.hex_d2.Thm_Formalism_L2_SG_PoincareInHH_Cut_ph_right_K
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hKL : X.LevelSubgroupNormalized) (hWD : PhWellDef X u hK) (hM : PhMeas X u hK)
    (hR : FoldReadyX X) (hW : WuDecay.WuReprod X u) : PhReprod X u hK := by
  obtain ⟨α, Ωi, a, hΩc, hΩ1, hαm, hsupp, hbd, hrep⟩ := hW
  obtain ⟨C, hCc, hCn, hCK, hCm, hCpos, hCtop⟩ := exists_compact_nhds_level X hK hKL hR
  have := hR.2.2.2.1
  set c : ℝ≥0 := (X.B.μf C).toNNReal
  have hc : ((c : ℝ≥0∞)) = X.B.μf C := ENNReal.coe_toNNReal hCtop.ne
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, ENNReal.coe_zero] at hc; exact hCpos.ne' hc.symm
  refine ⟨Ωi ×ˢ C, a / c, hΩc.prod hCc, ⟨hΩ1, mem_of_mem_nhds hCn⟩, fun T y => ?_⟩

  have hreal : ‖Ph X u hK T y‖ₑ ≤ (a : ℝ≥0∞) *
      ∫⁻ z in Ωi, ‖Ph X u hK T (y * (z, 1))‖ₑ ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) := by
    rw [← ph_conv X u hK hWD α hrep T y]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← setLIntegral_eq_of_support_subset (s := Ωi)]
    · rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine lintegral_mono fun z => ?_
      rw [enorm_mul]
      gcongr
      have h1 : ‖α z‖₊ ≤ a := by rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hbd z
      rw [enorm_eq_nnnorm]; exact ENNReal.coe_le_coe.2 h1
    · intro z hz
      by_contra hzΩ
      apply hz
      have : α z = 0 := by
        by_contra h0; exact hzΩ (hsupp z h0)
      simp [this]

  have hmeas : Measurable fun ω : X.B.I.GA => ‖Ph X u hK T (y * ω)‖ₑ :=
    ((hM T).comp (continuous_const.mul continuous_id).measurable).enorm
  have hfin : ∫⁻ ω in Ωi ×ˢ C, ‖Ph X u hK T (y * ω)‖ₑ ∂(X.B.I.muA X.B.μf) =
      X.B.μf C * ∫⁻ z in Ωi, ‖Ph X u hK T (y * (z, 1))‖ₑ ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) := by
    unfold AutInst.muA
    rw [← Measure.prod_restrict, lintegral_prod _ hmeas.aemeasurable, ← lintegral_const_mul' _ _ hCtop.ne]
    refine lintegral_congr fun z => ?_
    rw [setLIntegral_congr_fun hCm (g := fun _ => ‖Ph X u hK T (y * (z, 1))‖ₑ), setLIntegral_const, mul_comm]
    intro κ hκ
    have e1 : y * (z, κ) = y * (z, 1) * (1, κ) := by
      rw [mul_assoc]; congr 1; ext <;> simp
    simp only
    rw [e1, ph_right_K X u hK hWD T _ κ (hCK hκ), enorm_mul]
    have hn : ‖X.chi2 κ‖ₑ = 1 := by
      rw [enorm_eq_nnnorm]; simp [← NNReal.coe_eq_one, hK.2.2.2.2 κ (hCK hκ)]
    rw [hn, one_mul]
  rw [hfin]
  calc ‖Ph X u hK T y‖ₑ ≤ (a : ℝ≥0∞) * ∫⁻ z in Ωi, ‖Ph X u hK T (y * (z, 1))‖ₑ ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) := hreal
    _ = ((a / c : ℝ≥0) : ℝ≥0∞) * (X.B.μf C *
          ∫⁻ z in Ωi, ‖Ph X u hK T (y * (z, 1))‖ₑ ∂(Formalism.L2.SG.ProjRows.muInf X.B.I)) := by
      rw [← mul_assoc, ← hc, ← ENNReal.coe_mul, div_mul_cancel₀ _ hc0]
end Formalism.L2.SG.PoincareInHH.Cut
