-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Relay2.gamma_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:52:03.712822+00:00
-- url     : https://prove2.me/submissions/93c38711-c676-4e22-ae8d-bdc0f45f8f69

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Theorems.hex_5c.hex_91.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2__pow_smul_3413c69221d1
import Theorems.hex_48.hex_55.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2____pow_17f41cde73b2
import Theorems.hex_8b.hex_ab.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_of_ed612b93d57c
import Theorems.hex_ab.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_gen
import Theorems.hex_8c.hex_1e.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_smul
import Theorems.hex_e1.hex_45.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_letter
import Theorems.hex_a8.hex_5f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_Pp___ca82efe52f20
import Theorems.hex_32.hex_53.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2___lsmul_4ceb4910f2ae
import Theorems.hex_f0.hex_f8.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2__pow_lsmul_0f8d8355434d
import Theorems.hex_2a.hex_2c.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_phij_pi0pow
import Theorems.hex_27.hex_c7.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lA_mem
import Theorems.hex_64.hex_04.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_InFNc_neg
import Theorems.hex_50.hex_fb.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_InFNc_sub
import Theorems.hex_96.hex_6e.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_InFNc_smul
import Theorems.hex_f4.hex_fe.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_InFNc_of_FP
import Theorems.hex_b9.hex_a0.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InFNc___3605b7c4ed26
import Theorems.hex_5f.hex_b8.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lin_gam
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_dc.hex_53.Thm_P2M_Formalism_MainNotions_LiftingTheory_frame____inj_0c2a73cb35af
import Theorems.hex_e0.hex_21.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_pow_mem_A__f49f42c0b392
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
noncomputable section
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
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.Relay2
theorem _root_.solution (T : LocLat G Qp LL O) (hC : Ctx W T) (hSAT : Formalism.MainNotions.ArcLiftingSetup.SATcore W)
    (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (hT : IsCrys PD T.ρ) (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (c : ZMod n)
    (hM : 2 * A.G₀ ≤ (PD.p - 1) * A.M PD.p)
    (hfirst : ∀ y ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c A.j,
      Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c + (A.j : ZMod n)) (W.π₀ ^ A.M PD.p)
        (Formalism.MainNotions.LiftingTheory.JJ W A.j (2 * A.G₀) (A.M PD.p) • y) ∧
      Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c + (A.j : ZMod n)) 1 ((∏ s ∈ Finset.range A.j, Formalism.MainNotions.ArcLiftingSetup.ps W s ^ A.G₀) • y))
    {w τ : W.DD T} (hw : Formalism.MainNotions.ArcLiftingSetup.InI W T c w) (hτ : τ ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c A.j)
    (hG : Good W T c A.j (2 * A.G₀) (A.M PD.p) (A.σ PD.p) w τ) :
    Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c + (A.j : ZMod n)) (W.π₀ ^ A.M PD.p)
      (W.γ T (Formalism.MainNotions.ArcLiftingSetup.lA W ^ (A.σ PD.p) • ((W.φD T) ^ A.j) w - τ) -
        (Formalism.MainNotions.ArcLiftingSetup.lA W ^ (A.σ PD.p) • ((W.φD T) ^ A.j) w - τ)) := by
  obtain ⟨κ, κ', S, ⟨-, x, hx, eS⟩, hX⟩ := hG
  set M := A.M PD.p
  set σ := A.σ PD.p
  set j := A.j
  set c' := c + (j : ZMod n)
  set V := W.γ T (Formalism.MainNotions.ArcLiftingSetup.lA W ^ σ • ((W.φD T) ^ j) w - τ) -
    (Formalism.MainNotions.ArcLiftingSetup.lA W ^ σ • ((W.φD T) ^ j) w - τ) with hV

  obtain ⟨z, hz, hzc, hzw⟩ := hw.2.2
  have hVP : V ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c j := by
    have e : V = Formalism.MainNotions.ArcLiftingSetup.lA W ^ σ • ((W.φD T) ^ j) (W.π₀ • z) - (W.γ T τ - τ) := by
      have g1 : W.γ T (((W.φD T) ^ j) w) = ((W.φD T) ^ j) (W.γ T w) := γ_φpow W T W.gam j w
      rw [hV, map_sub, γ_lsmul, ← hzw, map_sub, smul_sub, g1]; abel
    rw [e]
    refine (Formalism.MainNotions.ArcLiftingSetup.Pp W T c j).sub_mem (Pp_smul W T c j (W.AΔ.pow_mem (lA_mem W) _) _ ?_)
      ((Formalism.MainNotions.ArcLiftingSetup.Pp W T c j).sub_mem (Pp_γ W T c j τ hτ) hτ)
    rw [φpow_smul]
    exact Pp_gen W T c j (PhiPowers.φA_pow_mem_AΔ W hC.hπ j) (InNΔi_of W T c hz hzc)

  have hX' := InFNc_of_FP W T A c hfirst hX
  have hq := InFNc_of_FP W T A c hfirst (phij_pi0pow W T c hC.hπ hC.Tr2 j _ M hM hx)
  have e2 : Formalism.MainNotions.ArcLiftingSetup.lA W ^ (κ' + κ) • V =
      -(W.γ T (Formalism.MainNotions.ArcLiftingSetup.lA W ^ κ' • (Formalism.MainNotions.ArcLiftingSetup.lA W ^ κ • τ -
          Formalism.MainNotions.ArcLiftingSetup.lA W ^ σ • ((W.φD T) ^ j) S)) -
        Formalism.MainNotions.ArcLiftingSetup.lA W ^ κ' • (Formalism.MainNotions.ArcLiftingSetup.lA W ^ κ • τ - Formalism.MainNotions.ArcLiftingSetup.lA W ^ σ • ((W.φD T) ^ j) S)) -
      Formalism.MainNotions.ArcLiftingSetup.lA W ^ (κ' + σ) • ((W.φD T) ^ j) (W.π₀ ^ M • x) := by
    have eφ := congrArg ((W.φD T) ^ j) eS
    rw [map_sub, map_sub, φpow_lsmul, map_sub] at eφ
    simp only [hV, map_sub, γ_lsmul]
    have g1 : W.γ T (((W.φD T) ^ j) w) = ((W.φD T) ^ j) (W.γ T w) := γ_φpow W T W.gam j w
    have g2 : W.γ T (((W.φD T) ^ j) S) = ((W.φD T) ^ j) (W.γ T S) := γ_φpow W T W.gam j S
    rw [g1, g2]
    exact lin_gam _ _ _ _ _ _ _ _ _ _ _ eφ
  have hlV : Formalism.MainNotions.ArcLiftingSetup.InFNc W T c' (W.π₀ ^ M) (Formalism.MainNotions.ArcLiftingSetup.lA W ^ (κ' + κ) • V) := by
    rw [e2]
    exact InFNc_sub W T c' _ (InFNc_neg W T c' _ (InFNc_γ W T hC c' M hX'))
      (InFNc_smul W T c' _ (W.AΔ.pow_mem (lA_mem W) _) hq)

  have hPr : (∏ s ∈ Finset.range j, Formalism.MainNotions.ArcLiftingSetup.ps W s ^ A.G₀) ∈ Formalism.MainNotions.ArcLiftingSetup.PiPs W :=
    Submonoid.prod_mem _ fun s _ => Submonoid.pow_mem _
      (Submonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self s))) _
  have hπM : W.π₀ ^ M ∈ Formalism.MainNotions.ArcLiftingSetup.PiPs W :=
    Submonoid.pow_mem _ (Submonoid.subset_closure (Set.mem_insert _ _)) _
  obtain ⟨yv, hyv, hyvc⟩ := (hfirst V hVP).2
  have hfV : (∏ s ∈ Finset.range j, Formalism.MainNotions.ArcLiftingSetup.ps W s ^ A.G₀) • V ∈ W.NΔ T := by
    rw [hyvc.2, one_smul]; exact hyv
  obtain ⟨u, hu, hle⟩ := hlV
  obtain ⟨y, hy, hyV⟩ := hSAT hA T (W.π₀ ^ M) _ hT hπM hPr V hfV ⟨κ' + κ, u, hu, hle.2⟩
  refine ⟨y, hy, ?_, hyV⟩
  have hVc : (letE c' : LetA O n) • V = V := Pp_letter W T c j V hVP
  have h0 : (letE c' : LetA O n) • y - y = 0 :=
    Formalism.MainNotions.LiftingTheory.frame_π₀_inj W T hC.hw M _ (by rw [smul_sub, smul_comm, ← hyV, hVc, sub_self])
  exact sub_eq_zero.1 h0
end Formalism.MainNotions.UnusedSlot80.Relay2
