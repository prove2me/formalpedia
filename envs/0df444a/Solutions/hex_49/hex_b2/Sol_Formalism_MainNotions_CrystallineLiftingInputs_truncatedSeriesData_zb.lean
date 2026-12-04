-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.zb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:53:28.540516+00:00
-- url     : https://prove2.me/submissions/0927fd88-4a9e-4940-97b4-47b7bc618f4c

import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_7e.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsTruncIff
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerSmulOfLevelOne
import Theorems.hex_01.hex_df.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_eq_uniformizer_smul_of_level_one
import Theorems.hex_6c.hex_d8.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_partialSum_gamma_sub
import Theorems.hex_e9.hex_f0.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_idempotent_smul_partialSum
import Theorems.hex_af.hex_80.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_redT
import Theorems.hex_b3.hex_d2.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_Pp_tt
import Theorems.hex_f5.hex_3e.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_hc_of
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_89.hex_86.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L_osmul
import Theorems.hex_66.hex_a6.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L_smul
import Theorems.hex_18.hex_aa.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L_sub
import Theorems.hex_c2.hex_62.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L_sum
import Theorems.hex_94.hex_bc.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_fp_pull
import Theorems.hex_bb.hex_48.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_keyF
import Theorems.hex_7e.hex_57.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_l_ne
import Theorems.hex_dc.hex_3c.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_let_fix
import Theorems.hex_8f.hex_6d.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_rem_mem
import Theorems.hex_b8.hex_cb.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_s_mem__b8cb39
import Theorems.hex_d2.hex_81.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_sat
import Theorems.hex_3e.hex_4d.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_P0
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_76.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_InFP_osmul
import Theorems.hex_ab.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_gen
import Theorems.hex_41.hex_ec.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_osmul
import Theorems.hex_8d.hex_2f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_add
import Theorems.hex_9a.hex_0f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_of_mem
import Theorems.hex_e9.hex_8f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_sub
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_84.hex_b1.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L___cc6cd99a99ed
import Theorems.hex_21.hex_bf.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_f___3efee2ae1018
import Theorems.hex_62.hex_a5.Thm_P2M_Formalism_MainNotions_LiftingTheory_frame__D_smul_3a05b8273bec
import Theorems.hex_e0.hex_21.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_pow_mem_A__f49f42c0b392
import Theorems.hex_68.hex_40.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow___2514f0850fd6
import Theorems.hex_7b.hex_23.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow_letter_b4da422a7ba6
import Theorems.hex_41.hex_86.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InFP___3e6ca307442d
import Theorems.hex_6b.hex_24.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_letter_36a932d20617
import Theorems.hex_a8.hex_5f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_Pp___ca82efe52f20
import Theorems.hex_48.hex_55.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2____pow_17f41cde73b2
import Theorems.hex_5c.hex_91.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2__pow_smul_3413c69221d1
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
theorem _root_.solution [NeZero n] [IsDomain O] (hR : Formalism.MainNotions.LiftingTheory.lifta_Ring W) (hsp : Formalism.MainNotions.ArcLiftingSetup.SATPcore W)
    (hA : Formalism.MainNotions.LiftingTheory.CaseA W)
    (h2 : ∀ j r : ℕ, ∃ u ∈ W.AΔ, ∃ u' ∈ W.AΔ, u * u' = 1 ∧
      ((W.φA ^ j) W.π₀) ^ r = u * W.π₀ ^ r * ∏ k ∈ Finset.range j, Formalism.MainNotions.LiftingTheory.pk W k ^ ((PD.p - 1) * r))
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (i : ZMod n) {j M X σ : ℕ} (hj : 1 ≤ j)
    {ζ t : W.DD T} (hD : Formalism.MainNotions.CrystallineLiftingInputs.DL W T i ζ) (h1 : Formalism.MainNotions.CrystallineLiftingInputs.InPN W T 1 ζ)
    (ht : Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.IsTrZ W T i j M X σ ζ t) :
    Formalism.MainNotions.CrystallineLiftingInputs.DL W T (i + (j : ZMod n)) t ∧ t ∈ Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T i j ∧
      ∃ p ∈ Formalism.MainNotions.CrystallineLiftingInputs.pullJ W T i j,
        ((PD.p : ℕ) : O) ^ σ • ((W.φD T) ^ j) ζ - (W.γ T t - t) = Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X • p := by
  obtain ⟨c, r, s, hc, hrs, rfl⟩ := ht
  have hcN := hc_of W hc
  have hsA : ∀ y, s y ∈ W.AΔ := fun y => s_mem W (l_ne W) (rem_mem W hR.πΔ (hrs y).1) (hrs y).2
  refine ⟨⟨L_sum W _ _ fun y _ => L_smul W (s y)
      (Formalism.MainNotions.UnusedSlot80.PhiPowers.φD_pow_letter W T i (c y) (InNΔi_letter W T i (hcN y)) j), fun δ hδ => ?_⟩,
    Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨c y, ⟨(hc.2.1 y).2, (hc.2.1 y).1⟩, rfl⟩), ?_⟩
  · rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Formalism.MainNotions.LiftingTheory.frame_γD_smul, hsA y δ hδ,
      Formalism.MainNotions.UnusedSlot80.PhiPowers.φD_pow_Δ W T (hcN y).1.2 j δ hδ]
  obtain ⟨z', hz', hζ⟩ := eq_uniformizer_smul_of_level_one W T i hD h1
  set K0 := max M X + 1
  obtain ⟨t0, a, ha, haΔ, hae⟩ := hc.2.2 K0
  rw [← partialSum_gamma_sub] at hae
  obtain ⟨Gv, hGv, hred⟩ := redT W hR T i hcN hrs t0
  set tt := ∑ y ∈ Finset.range K0, s y • ((W.φD T) ^ j) (c y)
  have hPl := idempotent_smul_partialSum W T i K0 (fun y => InNΔi_letter W T i (hcN y))
  obtain ⟨ha', hva⟩ := let_fix W T i K0 ha haΔ
    (L_osmul W _ (L_sub W (L_osmul W _ hD.1) (L_sub W (L_γ W hPl) hPl))) hae
  have hS : tt ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T i j := Pp_tt W hR T i hcN hrs
  have hV : ((PD.p : ℕ) : O) ^ σ • ((W.φD T) ^ j) ζ - (W.γ T tt - tt) ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T i j := by
    rw [hζ, φpow_smul]
    exact (Formalism.MainNotions.ArcLiftingSetup.Pp W T i j).sub_mem (Pp_osmul W T i j _ _
      (Pp_gen W T i j (Formalism.MainNotions.UnusedSlot80.PhiPowers.φA_pow_mem_AΔ W hR.πΔ j) hz'))
      ((Formalism.MainNotions.ArcLiftingSetup.Pp W T i j).sub_mem (Pp_γ W T i j tt hS) hS)
  have hF := sat W hsp hA T hT i j M X hV (Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p K0 + t0) ?_
  · obtain ⟨p, hp, hpe⟩ := fp_pull W T i j _ hF
    exact ⟨p, hp, hpe⟩
  have g2 : W.γ T (((W.φD T) ^ j) (((PD.p : ℕ) : O) ^ t0 • P0 W T K0 c)) =
      ((W.φD T) ^ j) (((PD.p : ℕ) : O) ^ t0 • W.γ T (P0 W T K0 c)) := by
    rw [← (W.γ T).map_smul]; exact γ_φpow W T W.gam j _
  have A1 : ((PD.p : ℕ) : O) ^ (Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p K0 + t0) • (((PD.p : ℕ) : O) ^ σ • ((W.φD T) ^ j) ζ) =
      ((PD.p : ℕ) : O) ^ σ • ((W.φD T) ^ j)
        (((PD.p : ℕ) : O) ^ t0 • (((PD.p : ℕ) : O) ^ Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p K0 • ζ)) := by
    rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, smul_smul, smul_smul, smul_smul,
      ← pow_add, ← pow_add, ← pow_add]
    congr 2
    ring
  have A2 : ((PD.p : ℕ) : O) ^ (Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p K0 + t0) • (W.γ T tt - tt) =
      ((PD.p : ℕ) : O) ^ σ • ((W.φD T) ^ j) (((PD.p : ℕ) : O) ^ t0 • (W.γ T (P0 W T K0 c) - P0 W T K0 c)) -
        (W.γ T (Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X • Gv) - Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X • Gv) := by
    rw [smul_sub, ← (W.γ T).map_smul, hred, map_sub, (W.γ T).map_smul, g2, smul_sub (((PD.p : ℕ) : O) ^ t0),
      map_sub, smul_sub]
    abel
  have e2 : ((PD.p : ℕ) : O) ^ (Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p K0 + t0) •
      (((PD.p : ℕ) : O) ^ σ • ((W.φD T) ^ j) ζ - (W.γ T tt - tt)) =
      ((PD.p : ℕ) : O) ^ σ • ((W.φD T) ^ j) (W.π₀ ^ K0 • ((letE i : LetA O n) • a)) +
        (W.γ T (Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X • Gv) - Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X • Gv) := by
    rw [smul_sub, A1, A2, ← hva]
    simp only [smul_sub, map_sub]
    abel
  rw [e2]
  exact inMultiple_add W T i j _ (InFP_osmul W T i j _ _ (keyF W hR.πΔ h2 T i hj M X ha'))
    (inMultiple_sub W T i j _ (InFP_γ W T i j (f_γ W hR M X) (inMultiple_of_mem W T i j _ hGv)) (inMultiple_of_mem W T i j _ hGv))
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
