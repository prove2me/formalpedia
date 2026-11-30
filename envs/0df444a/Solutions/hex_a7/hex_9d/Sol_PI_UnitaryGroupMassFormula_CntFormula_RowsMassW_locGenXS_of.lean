-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.locGenXS_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:51:16.953943+00:00
-- url     : https://prove2.me/submissions/f65a755f-3038-4e12-aee3-87a365810cd6

import Mathlib
import Definitions.hex_b5.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnimodOneGenus
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_9b.hex_a7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemInvCoe
import Definitions.hex_ae.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentCoprimeSplit
import Theorems.hex_09.hex_be.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_locGen_ideal
import Theorems.hex_4f.hex_79.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_aaI_eq
import Theorems.hex_8e.hex_bf.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_ddI_ne_bot
import Theorems.hex_31.hex_2c.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_mem_inv_coe
import Theorems.hex_0e.hex_8b.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_localization_eq_localization_span
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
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
import Theorems.hex_53.hex_9b.Thm_UpperTheory_Reformulated_B_Qf38_mem_inv_coe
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
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero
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
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution (hD : DdOffG) : LocGenXS := by
  intro D u F0 P
  haveI := P.isPrime
  have hJ : ∀ a : Fin D.R.rS, (ddI D ^ (D.R.rS - (a : ℕ))) ≠ ⊥ := fun a => pow_ne_zero _ (ddI_ne_bot D)
  have h1P : (1 : 𝓞 D.host.E) ∉ P.asIdeal := (Ideal.ne_top_iff_one _).mp P.isPrime.ne_top
  by_cases hg : ((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal
  · obtain ⟨t, htd, htP⟩ := SetLike.not_le_iff_exists.mp (hD D P hg)
    refine ⟨fun _ => 1, fun _ => one_ne_zero, fun _ _ => rfl, localization_eq_localization_span D F0 P.asIdeal _ ?_ ?_⟩
    · intro a x hx
      rw [aaI_eq, mem_inv_coe D (hJ a)] at hx
      obtain ⟨o, ho⟩ := hx (t ^ (D.R.rS - (a : ℕ))) (Ideal.pow_mem_pow htd _)
      refine ⟨t ^ (D.R.rS - (a : ℕ)), fun h => htP (P.isPrime.mem_of_pow_mem _ h), o, ?_⟩
      rw [one_mul, ho, mul_comm]
    · intro a
      refine ⟨1, h1P, ?_⟩
      rw [aaI_eq, mem_inv_coe D (hJ a)]
      intro y _
      exact ⟨y, by simp⟩
  · choose d hdJ hd0 t htP ht using fun a : Fin D.R.rS => locGen_ideal (ddI D ^ (D.R.rS - (a : ℕ))) (hJ a) P
    have hdE : ∀ a, ((d a : 𝓞 D.host.E) : D.host.E) ≠ 0 := fun a h =>
      hd0 a (NumberField.RingOfIntegers.coe_eq_zero_iff.mp h)
    refine ⟨fun a => ((d a : 𝓞 D.host.E) : D.host.E)⁻¹, fun a => inv_ne_zero (hdE a), fun h => absurd h hg,
      localization_eq_localization_span D F0 P.asIdeal _ ?_ ?_⟩
    · intro a x hx
      rw [aaI_eq, mem_inv_coe D (hJ a)] at hx
      obtain ⟨o, ho⟩ := hx (d a) (hdJ a)
      refine ⟨1, h1P, o, ?_⟩
      rw [ho]
      have := hdE a
      field_simp
      try simp
      try ring
    · intro a
      refine ⟨t a, htP a, ?_⟩
      rw [aaI_eq, mem_inv_coe D (hJ a)]
      intro y hy
      obtain ⟨o, ho⟩ := ht a y hy
      refine ⟨o, ?_⟩
      have hoE : ((t a : 𝓞 D.host.E) : D.host.E) * (y : D.host.E) = ((d a : 𝓞 D.host.E) : D.host.E) * (o : D.host.E) := by
        have := congrArg (fun z : 𝓞 D.host.E => (z : D.host.E)) ho
        simpa using this
      rw [eq_comm, mul_comm ((t a : 𝓞 D.host.E) : D.host.E) _, mul_assoc, hoE, ← mul_assoc, inv_mul_cancel₀ (hdE a),
        one_mul]
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
