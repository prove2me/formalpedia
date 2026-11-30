-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.ser_hor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:02:39.974613+00:00
-- url     : https://prove2.me/submissions/c6914cad-7453-4587-bf91-cd45e203ba5e

import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Theorems.hex_f6.hex_59.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_DL_of
import Theorems.hex_fa.hex_5e.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_truncatedSeries_gamma_sub
import Theorems.hex_e4.hex_fc.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_vecB_single
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_8f.hex_6e.Thm_Formalism_KernelCokernelLengths_TorsionKernelSumLemmas_single
import Theorems.hex_cd.hex_d6.Thm_Formalism_MainNotions_LiftingTheory_frame_vecB_mem
import Theorems.hex_53.hex_c2.Thm_Formalism_MainNotions_LiftingTheory_frame_vecB_smul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_6c.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Ex_mono
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_8a.hex_9f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i___894f31593f07
import Theorems.hex_88.hex_14.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_osmul_9c52eff98009
import Theorems.hex_b5.hex_56.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_zero_9fd084a92673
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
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
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution (hinj : Function.Injective (algebraMap O LL)) (hl : 2 ≤ PD.p) (T : LocLat G Qp LL O)
    (i : ZMod n) {d : ℕ} {b : Fin d → W.DD T} (hb : Formalism.MainNotions.LiftingTheory.IsFrameΔ W T i b) (k : Fin d)
    {sol : ℕ → Fin d → LL} (hsol : Formalism.MainNotions.LiftingTheory.IsSol W T i b 0 sol) (hs0 : sol 0 = Pi.single k 1)
    (sh : ℕ → Fin d → O) (hsh : ∀ y m, algebraMap O LL (sh y m) = (PD.p : LL) ^ Ex PD.p y * sol y m) :
    Formalism.MainNotions.CrystallineLiftingInputs.IsSer W T i (b k) (cH W T b sh) := by
  have hsh0 : sh 0 = Pi.single k 1 := by
    funext m
    apply hinj
    rw [hsh, hs0]
    by_cases h : m = k
    · subst h; simp [Ex]
    · simp [h]
  refine ⟨by simp [cH], fun y => ?_, fun K => ?_⟩
  · by_cases h : y = 0
    · simp only [cH, h, if_true]; exact DL_of W T i (InNΔi_zero W T i)
    · simp only [cH, h, if_false]
      have := Formalism.MainNotions.LiftingTheory.frame_vecB_mem W T i b hb (sh y)
      exact DL_of W T i (by rw [← neg_one_smul O]; exact InNΔi_osmul W T i _ this)
  · rcases Nat.eq_zero_or_pos K with rfl | hK
    · have hbk := Formalism.MainNotions.LiftingTheory.frame_vecB_mem W T i b hb (Pi.single k 1)
      rw [vecB_single] at hbk
      have hγ := InNΔi_γ W T i hbk
      refine ⟨0, W.γ T (b k) - b k, (W.N T).sub_mem hγ.1.1 hbk.1.1,
        fun δ hδ => by rw [map_sub, hγ.1.2 δ hδ, hbk.1.2 δ hδ], ?_⟩
      simp [Formalism.MainNotions.CrystallineLiftingInputs.eY]
    · set yv : ℕ → Fin d → O := fun r m => ((PD.p : ℕ) : O) ^ (Ex PD.p K - Ex PD.p r) * sh r m
      have hy : ∀ r < K, ∀ m, algebraMap O LL (yv r m) = (PD.p : LL) ^ Ex PD.p K * sol r m := by
        intro r hr m
        have hle := Ex_mono PD.p hl hr.le
        simp only [yv, map_mul, map_pow, map_natCast, hsh]
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      obtain ⟨x, hx, hxe⟩ := hsol K (Ex PD.p K) yv hy
      have hS : ∑ r ∈ Finset.range K, W.π₀ ^ r • Formalism.MainNotions.LiftingTheory.vecB W T b (yv r) = E0 W T K (b k) (cH W T b sh) := by
        obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
        rw [E0, Finset.sum_range_succ', Finset.sum_range_succ']
        have hv : ∀ r, Formalism.MainNotions.LiftingTheory.vecB W T b (yv r) =
            ((PD.p : ℕ) : O) ^ (Ex PD.p (K' + 1) - Ex PD.p r) • Formalism.MainNotions.LiftingTheory.vecB W T b (sh r) :=
          fun r => Formalism.MainNotions.LiftingTheory.frame_vecB_smul W T b _ (sh r)
        simp only [hv, hsh0, vecB_single, cH, Nat.succ_ne_zero, if_false, if_true, smul_zero, pow_zero,
          one_smul, smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add, add_zero, Ex, Formalism.MainNotions.CrystallineLiftingInputs.eY]
        rw [add_comm]
        congr 1
        all_goals first
          | exact Finset.sum_congr rfl fun r _ => smul_comm _ _ _
          | simp
      refine ⟨0, x, hx.1.1, hx.1.2, ?_⟩
      rw [hS, smul_zero, sub_zero] at hxe
      rw [pow_zero, one_smul, ← truncatedSeries_gamma_sub, hxe]
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
