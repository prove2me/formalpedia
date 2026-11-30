-- Prove2me | solution 1 for PI.CntNotIntW.frIntG_of_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:28:22.94811+00:00
-- url     : https://prove2.me/submissions/bc33033f-ef98-49bb-8e47-4f83072af243

import Mathlib
import Definitions.hex_e2.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGDefs
import Definitions.hex_74.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGDefs
import Definitions.hex_2f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_FrIntGOfDelta
import Theorems.hex_21.hex_05.Thm_PI_CntNotIntW_gS_gpart
import Theorems.hex_49.hex_5f.Thm_PI_CntNotIntW_ringInverse_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open PI PI.CntNotIntW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.CntNotIntW
theorem _root_.solution (hΔ : DeltaInvG) : FrIntG := by
  intro D δ M hA p g hs a
  have hδi : (δ p)⁻¹ ∈ 𝒪[(D.s.atP p).Fp] := hΔ D δ M hA p g hs
  have hδ0 : δ p ≠ 0 := (hA p).2.1
  obtain ⟨k, hk⟩ := gS_gpart D p
  unfold Formalism.MainNotions.S.LocalSplitGroups.frFac
  by_cases h0 : Formalism.MainNotions.S.Lat.gS D = 0
  · have hu : ((Formalism.MainNotions.S.LocalSplitGroups.uP p : ℚ) : D.host.E) = 0 := by
      simp [Formalism.MainNotions.S.LocalSplitGroups.uP, h0]
    rw [hu, map_zero, mul_zero]
    rcases Nat.eq_zero_or_pos (D.R.rS - a.val) with hm0 | hm0
    · rw [hm0, pow_zero, Ring.inverse_one, map_one]
      exact one_mem _
    · rw [zero_pow hm0.ne', Ring.inverse_zero, map_zero]
      exact zero_mem _
  · have hk0 : k ≠ 0 := by
      rintro rfl; rw [mul_zero] at hk; exact h0 hk
    have hgp : Formalism.MainNotions.S.LocalSplitGroups.gpart p ≠ 0 := by
      intro hg; rw [hg, zero_mul] at hk; exact h0 hk
    have huQ : (k : ℚ) * Formalism.MainNotions.S.LocalSplitGroups.uP p = 1 := by
      simp only [Formalism.MainNotions.S.LocalSplitGroups.uP, hk]
      push_cast
      field_simp
    have hu : (k : D.host.E) * ((Formalism.MainNotions.S.LocalSplitGroups.uP p : ℚ) : D.host.E) = 1 := by
      have h1 := congrArg (fun q : ℚ => (q : D.host.E)) huQ
      push_cast at h1
      exact h1
    have hbase : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (δ p) *
        (D.s.atP p).ιE ((Formalism.MainNotions.S.LocalSplitGroups.uP p : ℚ) : D.host.E) *
        algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((δ p)⁻¹ * (k : (D.s.atP p).Fp)) = 1 := by
      rw [mul_right_comm, ← map_mul, ← mul_assoc, mul_inv_cancel₀ hδ0, one_mul, map_natCast,
        ← map_natCast (D.s.atP p).ιE k, ← map_mul, hu, map_one]
    have hXY : (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (δ p) *
        (D.s.atP p).ιE ((Formalism.MainNotions.S.LocalSplitGroups.uP p : ℚ) : D.host.E)) ^ (D.R.rS - a.val) *
        (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((δ p)⁻¹ * (k : (D.s.atP p).Fp))) ^ (D.R.rS - a.val) = 1 := by
      rw [← mul_pow, hbase, one_pow]
    rw [ringInverse_eq _ _ hXY (Units.mkOfMulEqOne _ _ hXY).isUnit]
    simp only [map_pow, AlgEquiv.commutes, Prod.pow_fst, Prod.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact pow_mem (mul_mem hδi (natCast_mem _ k)) _
end PI.CntNotIntW
