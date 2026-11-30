-- Prove2me | solution 1 for GlobalTheory.GrowthOfInvariants.card_quot_span_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:21:53.346046+00:00
-- url     : https://prove2.me/submissions/9f92961d-4808-49aa-8e6b-a3dc6b00cc26

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_f0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicProperties
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTail
import Definitions.hex_c3.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetFixedMemInvariants
import Definitions.hex_c6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GrowthGaloisInvariantsModPrimePowerLattice
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.GrowthOfInvariants
open Pointwise
namespace GlobalTheory.GrowthOfInvariants
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] (a : O) (ha : a ≠ 0) (r : ℕ) :
    Nat.card (O ⧸ Ideal.span {a ^ r}) = Nat.card (O ⧸ Ideal.span {a}) ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.span_singleton_one]
    exact Nat.card_unique
  | succ r ih =>
    let f : O →ₗ[O] O ⧸ Ideal.span {a ^ (r + 1)} :=
      (Ideal.span {a ^ (r + 1)}).mkQ ∘ₗ LinearMap.mulLeft O (a ^ r)
    have hker : LinearMap.ker f = Ideal.span {a} := by
      ext x
      simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, LinearMap.mulLeft_apply, Ideal.mem_span_singleton]
      rw [pow_succ]
      exact mul_dvd_mul_iff_left (pow_ne_zero r ha)
    have hrange : LinearMap.range f = Submodule.map (Ideal.span {a ^ (r + 1)}).mkQ (Ideal.span {a ^ r}) := by
      ext y
      simp only [f, LinearMap.mem_range, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        Submodule.mem_map, Ideal.mem_span_singleton']
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨a ^ r * x, ⟨x, mul_comm _ _⟩, rfl⟩
      · rintro ⟨z, ⟨x, rfl⟩, rfl⟩; exact ⟨x, by rw [mul_comm]⟩
    have hle : Ideal.span {a ^ (r + 1)} ≤ Ideal.span {a ^ r} := by
      rw [Ideal.span_singleton_le_span_singleton, pow_succ]; exact dvd_mul_right _ _
    have h1 := Submodule.card_eq_card_quotient_mul_card (LinearMap.range f)
    have h2 : Nat.card (LinearMap.range f) = Nat.card (O ⧸ Ideal.span {a}) := by
      rw [← hker]; exact (Nat.card_congr f.quotKerEquivRange.toEquiv).symm
    have h3 : Nat.card ((O ⧸ Ideal.span {a ^ (r + 1)}) ⧸ LinearMap.range f) =
        Nat.card (O ⧸ Ideal.span {a ^ r}) := by
      rw [hrange]
      exact Nat.card_congr (Submodule.quotientQuotientEquivQuotient _ _ hle).toEquiv
    rw [h1, h2, h3, ih, pow_succ, mul_comm]
end GlobalTheory.GrowthOfInvariants
