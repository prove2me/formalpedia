-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:39.899265+00:00
-- url     : https://prove2.me/submissions/930aa3c9-5b80-4636-ba41-8768e730210d

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Theorems.hex_84.hex_b4.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_normAt_smul
import Theorems.hex_d1.hex_f2.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_rkK_map
import Theorems.hex_e5.hex_6f.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_rkK_mono
import Theorems.hex_71.hex_1a.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_fg_of_le_fg
import Theorems.hex_61.hex_be.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_scale_map
import Theorems.hex_a2.hex_f2.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_muMax_mono
import Theorems.hex_a2.hex_f3.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_mu_mono
import Theorems.hex_09.hex_1d.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_map_ne_bot
import Theorems.hex_d0.hex_f0.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_map_le_cutE
import Theorems.hex_cb.hex_8b.Thm_Formalism_F_muMax_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c3.hex_f7.Thm_PI_WGB_mStarA_cc
import Theorems.hex_90.hex_0c.Thm_PI_WGB_mStarA_cl
import Theorems.hex_14.hex_30.Thm_PI_WGB_mStarA_lc
import Theorems.hex_25.hex_95.Thm_PI_WGB_mStarA_ll
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
attribute [local simp] PI.WGB.mStarA_cc
attribute [local simp] PI.WGB.mStarA_cl
attribute [local simp] PI.WGB.mStarA_lc
attribute [local simp] PI.WGB.mStarA_ll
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
variable {K : Type} [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
namespace Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
theorem _root_.solution (A RP : HLat K) (hAX : ∀ v, IsUnit (A.X v).det) (hAL : A.L.FG)
    (hRX : ∀ v, IsUnit (RP.X v).det) (e : Module.End K A.V) (j : RP.V →ₗ[K] A.V)
    (hj : Function.Injective j) (hrange : LinearMap.range j = LinearMap.range e)
    (hjL : ∀ x ∈ RP.L, j x ∈ A.L) (n : ℕ) (hn0 : n ≠ 0)
    (hn : ∀ y ∈ cutE A e A.L, ∃ x ∈ RP.L, j x = ((n : ℕ) : K) • y)
    (c : ℝ) (hc1 : 1 ≤ c)
    (hcn : ∀ v x, Formalism.HermitianLatticesTheory.normAt A.b A.X v (j x) ^ 2 = c * Formalism.HermitianLatticesTheory.normAt RP.b RP.X v x ^ 2)
    (hcut : cutE A e A.L ≠ ⊥) :
    RP.L.FG ∧ RP.L ≠ ⊥ ∧ Formalism.HN.rkK RP.L = Formalism.HN.rkK (cutE A e A.L) ∧
    RP.muMax ≤ Formalism.HN.muMaxDef A.b A.X (cutE A e A.L) + Real.log c ∧
    Formalism.HN.muMaxDef A.b A.X (cutE A e A.L) ≤ RP.muMax + 2 * Real.log n - Real.log c ∧
    Formalism.HN.muDef A.b A.X (cutE A e A.L) - 2 * Real.log n + Real.log c ≤ RP.mu ∧
    RP.mu ≤ Formalism.HN.muDef A.b A.X (cutE A e A.L) + Real.log c := by
  have : FiniteDimensional K A.V := Module.Finite.of_basis A.b
  set Cut := cutE A e A.L with hCut
  have hCutFG : Cut.FG := fg_of_le_fg hAL inf_le_left
  set J := RP.L.map (j.restrictScalars (𝓞 K)) with hJ
  have hJle : J ≤ Cut := map_le_cutE A RP e j hrange hjL
  have hJFG : J.FG := fg_of_le_fg hCutFG hJle
  have hRPFG : RP.L.FG := Submodule.fg_of_fg_map_injective (j.restrictScalars (𝓞 K)) hj hJFG
  have hnK : ((n : ℕ) : K) ≠ 0 := by exact_mod_cast hn0
  set φ : A.V →ₗ[K] A.V := ((n : ℕ) : K) • LinearMap.id with hφ
  have hφi : Function.Injective φ := fun a b h => by
    simpa [hφ, smul_right_inj hnK] using h
  set nC := Cut.map (φ.restrictScalars (𝓞 K)) with hnC
  have hnle : nC ≤ J := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxe⟩ := hn y hy
    exact ⟨x, hx, by simp [hφ, hxe]⟩
  have hnC0 : nC ≠ ⊥ := map_ne_bot φ hφi hcut
  have hJ0 : J ≠ ⊥ := fun h => hnC0 (eq_bot_iff.2 (h ▸ hnle))
  have hRP0 : RP.L ≠ ⊥ := by
    intro h; apply hJ0; rw [hJ, h, Submodule.map_bot]
  have hrJ : Formalism.HN.rkK J = Formalism.HN.rkK RP.L := rkK_map j hj RP.L
  have hrn : Formalism.HN.rkK nC = Formalism.HN.rkK Cut := rkK_map φ hφi Cut
  have hr1 := rkK_mono hnle
  have hr2 := rkK_mono hJle
  have hrJC : Formalism.HN.rkK J = Formalism.HN.rkK Cut := le_antisymm hr2 (hrn ▸ hr1)
  have hnCFG : nC.FG := hCutFG.map _
  have hc0 : 0 < c := lt_of_lt_of_le one_pos hc1
  obtain ⟨sJ, sJm⟩ := scale_map RP.b RP.X hRX A.b A.X hAX j hj c hc0 hcn RP.L hRPFG hRP0
  have hnn : ∀ v x, Formalism.HermitianLatticesTheory.normAt A.b A.X v (φ x) ^ 2 = ((n : ℝ) ^ 2) * Formalism.HermitianLatticesTheory.normAt A.b A.X v x ^ 2 := by
    intro v x
    simp only [hφ, LinearMap.smul_apply, LinearMap.id_apply]
    rw [normAt_smul, mul_pow]
    congr 1
    simp
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  obtain ⟨sn, snm⟩ := scale_map A.b A.X hAX A.b A.X hAX φ hφi _ hn2 hnn Cut hCutFG hcut
  have hlogn : Real.log ((n : ℝ) ^ 2) = 2 * Real.log n := by rw [Real.log_pow]; push_cast; ring
  rw [hlogn] at sn snm
  have m1 := muMax_mono A.b A.X hAX hJle hJFG hCutFG hJ0
  have m2 := muMax_mono A.b A.X hAX hnle hnCFG hJFG hnC0
  have m3 := mu_mono A.b A.X hAX hJle hJFG hCutFG hJ0 hrJC.symm
  have m4 := mu_mono A.b A.X hAX hnle hnCFG hJFG hnC0 (hrJC.trans hrn.symm)
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc1
  refine ⟨hRPFG, hRP0, hrJ.symm.trans hrJC, ?_, ?_, ?_, ?_⟩
  · show Formalism.HN.muMaxDef RP.b RP.X RP.L ≤ _; linarith
  · show _ ≤ Formalism.HN.muMaxDef RP.b RP.X RP.L + _ - _; linarith
  · show _ ≤ Formalism.HN.muDef RP.b RP.X RP.L; linarith
  · show Formalism.HN.muDef RP.b RP.X RP.L ≤ _; linarith
end Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
