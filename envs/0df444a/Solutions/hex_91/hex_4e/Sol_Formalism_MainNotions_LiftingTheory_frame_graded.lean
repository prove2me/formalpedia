-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.frame_graded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:35:49.110311+00:00
-- url     : https://prove2.me/submissions/200cd9ac-fbb1-4895-9eb1-8928c1790c27

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_62.hex_a5.Thm_P2M_Formalism_MainNotions_LiftingTheory_frame__D_smul_3a05b8273bec
import Theorems.hex_d0.hex_6e.Thm_P2M_Formalism_MainNotions_LiftingTheory_frame__A_letE_7f4f26d01b36
import Theorems.hex_bc.hex_8e.Thm_Formalism_MainNotions_LiftingTheory_frame_smul_mem
import Theorems.hex_f6.hex_4d.Thm_Formalism_MainNotions_LiftingTheory_frame_add_mem
import Theorems.hex_7c.hex_4a.Thm_Formalism_MainNotions_LiftingTheory_frame_letE_mem
import Theorems.hex_30.hex_3a.Thm_Formalism_MainNotions_LiftingTheory_frame_letE_fix
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (hπ : W.π₀ ∈ W.AΔ)
    (hγ : ∃ t ∈ W.AΔ, W.γA W.gam W.π₀ = W.π₀ * (algebraMap O (LetA O n) (u₁ W) + W.π₀ * t))
    (hm : ∀ x ∈ W.NΔ T, ∃ x' ∈ W.NΔ T, W.γ T x - x = W.π₀ • x') (i : ZMod n)
    (r : ℕ) (x : W.DD T) (hx : InNΔi W T i x) : ∃ x', InNΔi W T i x' ∧
      W.γ T (W.π₀ ^ r • x) - W.π₀ ^ r • x =
        (u₁ W ^ r - 1) • (W.π₀ ^ r • x) + W.π₀ ^ (r + 1) • x' := by
  obtain ⟨t, ht, hγ⟩ := hγ
  have hpow : ∀ r : ℕ, ∃ tr ∈ W.AΔ, (W.γA W.gam W.π₀) ^ r =
      W.π₀ ^ r * (algebraMap O (LetA O n) (u₁ W ^ r) + W.π₀ * tr) := by
    intro r
    induction r with
    | zero => exact ⟨0, W.AΔ.zero_mem, by simp⟩
    | succ r ih =>
      obtain ⟨tr, htr, h⟩ := ih
      refine ⟨algebraMap O (LetA O n) (u₁ W ^ r) * t + tr * algebraMap O (LetA O n) (u₁ W) +
        W.π₀ * tr * t, ?_, ?_⟩
      · exact W.AΔ.add_mem (W.AΔ.add_mem (W.AΔ.mul_mem (W.AΔ.algebraMap_mem _) ht)
          (W.AΔ.mul_mem htr (W.AΔ.algebraMap_mem _))) (W.AΔ.mul_mem (W.AΔ.mul_mem hπ htr) ht)
      · rw [pow_succ, h, hγ, pow_succ (u₁ W), map_mul]
        ring
  obtain ⟨tr, htr, hr⟩ := hpow r
  obtain ⟨x₂, hx₂, hx₂e⟩ := hm x hx.1
  have he : W.γ T x - x = W.π₀ • ((letE i : LetA O n) • x₂) := by
    have h1 : (letE i : LetA O n) • (W.γ T x - x) = W.γ T x - x := by
      have : W.γ T x = W.γ T ((letE i : LetA O n) • x) := by rw [frame_letE_fix W T i hx.2]
      rw [smul_sub, frame_letE_fix W T i hx.2]
      congr 1
      conv_rhs => rw [this]
      show _ = W.γD T W.gam _
      rw [frame_γD_smul, frame_γA_letE]
      rfl
    rw [← h1, hx₂e, smul_comm]
  have hx₃ := frame_letE_mem W T i hx₂
  set x₃ := (letE i : LetA O n) • x₂ with hx₃d
  refine ⟨tr • x + (algebraMap O (LetA O n) (u₁ W ^ r) + W.π₀ * tr) • x₃, ?_, ?_⟩
  · exact frame_add_mem W T i (frame_smul_mem W T i htr hx)
      (frame_smul_mem W T i (W.AΔ.add_mem (W.AΔ.algebraMap_mem _) (W.AΔ.mul_mem hπ htr)) hx₃)
  · have hγx : W.γ T x = x + W.π₀ • x₃ := by rw [← he]; abel
    have h2 : W.γ T (W.π₀ ^ r • x) = (W.γA W.gam W.π₀) ^ r • W.γ T x := by
      show W.γD T W.gam _ = _
      rw [frame_γD_smul, map_pow]
      rfl
    rw [h2, hr, hγx, ← algebraMap_smul (LetA O n) (u₁ W ^ r - 1), map_sub, map_one, pow_succ]
    generalize algebraMap O (LetA O n) (u₁ W ^ r) = U
    generalize W.π₀ ^ r = P
    generalize W.π₀ = p₀
    have e1 : (P * (U + p₀ * tr)) • (x + p₀ • x₃) - P • x =
        (P * (U + p₀ * tr) - P) • x + (P * (U + p₀ * tr) * p₀) • x₃ := by
      rw [smul_add, smul_smul, sub_smul]
      abel
    have e2 : (U - 1) • P • x + (P * p₀) • (tr • x + (U + p₀ * tr) • x₃) =
        ((U - 1) * P + P * p₀ * tr) • x + (P * p₀ * (U + p₀ * tr)) • x₃ := by
      rw [smul_add, smul_smul, smul_smul, smul_smul, add_smul]
      abel
    rw [e1, e2]
    congr 2 <;> ring
end Formalism.MainNotions.LiftingTheory
