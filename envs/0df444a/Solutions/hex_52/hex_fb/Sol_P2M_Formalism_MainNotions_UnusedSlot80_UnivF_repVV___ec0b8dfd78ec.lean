-- Prove2me | solution 1 for P2M_Formalism_MainNotions_UnusedSlot80_UnivF_repVV___ec0b8dfd78ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:01:53.893435+00:00
-- url     : https://prove2.me/submissions/dddb2753-a637-4e6a-ac9d-ac7e64229bdb

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_84.hex_81.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_lA_mem
import Theorems.hex_77.hex_9c.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivF_lin___id_5fb911944f6c
import Theorems.hex_8a.hex_1e.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivF___horTr_75f26e682d48
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_18.hex_4b.Thm_Formalism_MainNotions_UnusedSlot80_KL_lA_mem
import Theorems.hex_8d.hex_2f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_add
import Theorems.hex_76.hex_72.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_smul
import Theorems.hex_8a.hex_24.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_sum
import Theorems.hex_27.hex_c7.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lA_mem
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_62.hex_a5.Thm_P2M_Formalism_MainNotions_LiftingTheory_frame__D_smul_3a05b8273bec
import Theorems.hex_41.hex_86.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InFP___3e6ca307442d
import Theorems.hex_48.hex_55.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2____pow_17f41cde73b2
import Theorems.hex_32.hex_53.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2___lsmul_4ceb4910f2ae
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
open Module Submodule
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
    (T : LocLat G Qp LL O) {d : ℕ} (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL)
variable {T b sol}
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution {c' : ZMod n} {e M : ℕ} {Λ : LetA O n}
    (hsol : ∀ k, Formalism.MainNotions.LiftingTheory.IsSol W T c' b 0 (sol k))
    (hJJ : ∀ x', Formalism.MainNotions.LiftingTheory.InNΔi W T c' x' →
      InFP W T c' e (W.π₀ * Λ ^ 2) (((W.φD T) ^ e) (W.π₀ ^ M • x')))
    {w w' : LetA O n} (hw : w ∈ W.AΔ) (hw' : w' ∈ W.AΔ) (hww : w' * w = 1)
    (hΛ : W.γA W.gam Λ = w * Λ)
    (hπΛ : ∃ u, W.γA W.gam (W.π₀ * Λ ^ 2) = u * (W.π₀ * Λ ^ 2) ∧ u ∈ W.AΔ)
    {x : W.DD T} {f : Fin d → W.EE} (h : RepVV W T c' e M Λ b sol x f) :
    RepVV W T c' e M Λ b sol (W.γ T x) (fun k => W.γE W.gam (f k)) := by
  obtain ⟨κ, κ', Hh, a, hHh, ha, hD⟩ := h
  refine ⟨κ, κ', Hh, fun k => w' * W.γA W.gam (a k), hHh,
    fun k => ⟨W.AΔ.mul_mem hw' (Formalism.MainNotions.LiftingTheory.tr_γA_mem W W.gam (ha k).1), ?_⟩, ?_⟩
  · have h1 := congrArg (W.γE W.gam) (ha k).2
    rw [map_mul, W.γE_ext, W.γE_ext] at h1
    change algebraMap (LetA O n) W.EE (W.γA W.gam Λ) * W.γE W.gam (f k) =
      algebraMap (LetA O n) W.EE (W.γA W.gam (a k)) at h1
    rw [hΛ] at h1
    calc algebraMap (LetA O n) W.EE Λ * W.γE W.gam (f k)
        = algebraMap (LetA O n) W.EE (w' * w) * (algebraMap (LetA O n) W.EE Λ * W.γE W.gam (f k)) := by
          rw [hww, map_one, one_mul]
      _ = algebraMap (LetA O n) W.EE w' *
          (algebraMap (LetA O n) W.EE (w * Λ) * W.γE W.gam (f k)) := by
          simp only [map_mul]; ring
      _ = _ := by rw [h1, map_mul]
  ·
    have hX : InFP W T c' e (W.π₀ * Λ ^ 2)
        (W.γ T (lA W ^ κ' • (lA W ^ κ • Λ • x - ∑ k, a k • ((W.φD T) ^ e) (Hh k)))) :=
      Relay2.InFP_γ W T c' e hπΛ hD
    have hY : InFP W T c' e (W.π₀ * Λ ^ 2) (lA W ^ κ' • ∑ k, (w' * W.γA W.gam (a k)) •
        (((W.φD T) ^ e) (W.γ T (Hh k)) - ((W.φD T) ^ e) (Hh k))) := by
      refine Relay2.inMultiple_smul W T c' e _ (W.AΔ.pow_mem (lA_mem W) _)
        (Relay2.inMultiple_sum W T c' e _ _ _ fun k _ => ?_)
      refine Relay2.inMultiple_smul W T c' e _ (W.AΔ.mul_mem hw' (Formalism.MainNotions.LiftingTheory.tr_γA_mem W W.gam (ha k).1)) ?_
      obtain ⟨x', hx', he⟩ := γ_horTr W T b sol (hsol k) (hHh k)
      rw [← map_sub, he]
      exact hJJ x' hx'
    have hγD : W.γ T (lA W ^ κ' • (lA W ^ κ • Λ • x - ∑ k, a k • ((W.φD T) ^ e) (Hh k))) =
        lA W ^ κ' • (lA W ^ κ • ((w * Λ) • W.γ T x) -
          ∑ k, W.γA W.gam (a k) • ((W.φD T) ^ e) (W.γ T (Hh k))) := by
      rw [Relay2.γ_lsmul, map_sub, Relay2.γ_lsmul, map_sum]
      show lA W ^ κ' • (lA W ^ κ • W.γD T W.gam (Λ • x) -
        ∑ k, W.γD T W.gam (a k • ((W.φD T) ^ e) (Hh k))) = _
      rw [Formalism.MainNotions.LiftingTheory.frame_γD_smul, hΛ]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Formalism.MainNotions.LiftingTheory.frame_γD_smul, Relay2.γ_φpow]
      rfl
    set P := (w * Λ) • W.γ T x with hP
    have hPΛ : Λ • W.γ T x = w' • P := by
      rw [hP, smul_smul, ← mul_assoc, hww, one_mul]
    set S1 := ∑ k, (w' * W.γA W.gam (a k)) • ((W.φD T) ^ e) (Hh k)
    set S2 := ∑ k, W.γA W.gam (a k) • ((W.φD T) ^ e) (W.γ T (Hh k))
    set S3 := ∑ k, (w' * W.γA W.gam (a k)) •
        (((W.φD T) ^ e) (W.γ T (Hh k)) - ((W.φD T) ^ e) (Hh k))
    have hS : S1 = w' • S2 - S3 := by
      simp only [S1, S2, S3, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_sub, smul_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      abel
    have e1 : lA W ^ κ' • (lA W ^ κ • Λ • W.γ T x - S1) =
        w' • (lA W ^ κ' • (lA W ^ κ • P - S2)) + lA W ^ κ' • S3 := by
      rw [hPΛ, hS]
      exact lin_γ_id (lA W) w' κ κ' P S2 S3
    show InFP W T c' e (W.π₀ * Λ ^ 2) (lA W ^ κ' • (lA W ^ κ • Λ • W.γ T x - S1))
    rw [e1]
    refine Relay2.inMultiple_add W T c' e _ (Relay2.inMultiple_smul W T c' e _ hw' ?_) hY
    rw [← hγD]
    exact hX
end Formalism.MainNotions.UnusedSlot80.UnivF
