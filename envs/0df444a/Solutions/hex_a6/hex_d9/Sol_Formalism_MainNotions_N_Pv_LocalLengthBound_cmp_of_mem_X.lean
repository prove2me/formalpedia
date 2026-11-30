-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.cmp_of_mem_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:20:16.798739+00:00
-- url     : https://prove2.me/submissions/f8b6023b-7708-463a-96e9-01941cc43e2e

import Definitions.hex_70.hex_cd.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FrobeniusUniformizerPowDvd
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_21.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_CmpOfMemX
import Theorems.hex_ef.hex_bd.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_zero
import Theorems.hex_22.hex_eb.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_osmul_comm
import Theorems.hex_27.hex_56.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_aself_comm
import Theorems.hex_88.hex_9a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_letter_phi
import Theorems.hex_33.hex_55.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmp_qpphi
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_02.hex_32.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_add
import Theorems.hex_a2.hex_7b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_osmul
import Theorems.hex_15.hex_cd.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_smul_letter
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_add
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_75.hex_ac.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_____cc_4ec2a86900b2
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [IsDomain O] (hs : W.s = 1) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W)
    (h3 : Formalism.MainNotions.DeltaInvariantLattices.p3 W T) {c : ZMod n} {B : ℕ}
    (hM : ∀ z ∈ W.Nl T (c - 1), W.Q ^ B • W.φD T z ∈ W.N T) {x : W.DD T}
    (hX : x ∈ (Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T c).map (W.π₀ • (LinearMap.id : W.DD T →ₗ[O] W.DD T)) ⊔
      (Formalism.MainNotions.RamifiedCoefficientChains.S9.PhiPullΔ W T c).map
        ((Formalism.MainNotions.LiftingTheory.qp W ^ B) • (LinearMap.id : W.DD T →ₗ[O] W.DD T))) :
    ∃ y ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1), Formalism.MainNotions.ArcLiftingSetup.cmpD W T x =
      (PD.p : LL) ^ B • φVB PD (LL := LL) (V := T.V) (Formalism.MainNotions.ArcLiftingSetup.cmpD W T y) := by
  obtain ⟨u', hu', v', hv', huv⟩ := Submodule.mem_sup.1 hX
  obtain ⟨y₀, hy₀, rfl⟩ := Submodule.mem_map.1 hu'
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hv'
  have hy₀' : y₀ ∈ W.N T ∧ Formalism.MainNotions.CrystallineLiftingInputs.DL W T c y₀ := hy₀
  have key : ∀ z ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.PhiPullΔ W T c, Formalism.MainNotions.LiftingTheory.qp W ^ B • z ∈ W.N T ∧
      ∃ y ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1), Formalism.MainNotions.ArcLiftingSetup.cmpD W T (Formalism.MainNotions.LiftingTheory.qp W ^ B • z) =
        (PD.p : LL) ^ B • φVB PD (LL := LL) (V := T.V) (Formalism.MainNotions.ArcLiftingSetup.cmpD W T y) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, x', hx', rfl⟩ := hz
      have hx'' : x' ∈ W.N T ∧ Formalism.MainNotions.CrystallineLiftingInputs.DL W T (c - 1) x' := hx'
      obtain ⟨hN, hcmp⟩ := cmp_qpphi W T hs hR h3 hM hx''.1 hx''.2.1
      have e : Formalism.MainNotions.LiftingTheory.qp W ^ B • (a • W.φD T x') = a • (Formalism.MainNotions.LiftingTheory.qp W ^ B • W.φD T x') :=
        aself_comm W T _ _ _
      have hl : (letE c : LetA O n) • (Formalism.MainNotions.LiftingTheory.qp W ^ B • W.φD T x') =
          Formalism.MainNotions.LiftingTheory.qp W ^ B • W.φD T x' := by
        rw [aself_comm W T, letter_phi W T c hx''.2.1]
      refine ⟨e ▸ (W.N T).smul_mem a hN, PowerSeries.constantCoeff (a c) • x',
        (Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1)).smul_mem _ hx', ?_⟩
      rw [e, cmpD_smul_letter W T c a hN hl, hcmp, cmpD_osmul W T _ hx''.1, map_smul, smul_comm]
    | zero =>
      refine ⟨by rw [smul_zero]; exact (W.N T).zero_mem, 0, (Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1)).zero_mem, ?_⟩
      rw [smul_zero, cmpD_zero W T, map_zero, smul_zero]
    | add z₁ z₂ _ _ h₁ h₂ =>
      obtain ⟨hN₁, y₁, hy₁, e₁⟩ := h₁
      obtain ⟨hN₂, y₂, hy₂, e₂⟩ := h₂
      refine ⟨by rw [smul_add]; exact (W.N T).add_mem hN₁ hN₂, y₁ + y₂,
        (Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1)).add_mem hy₁ hy₂, ?_⟩
      have hy₁' : y₁ ∈ W.N T ∧ Formalism.MainNotions.CrystallineLiftingInputs.DL W T (c - 1) y₁ := hy₁
      have hy₂' : y₂ ∈ W.N T ∧ Formalism.MainNotions.CrystallineLiftingInputs.DL W T (c - 1) y₂ := hy₂
      rw [smul_add, cmpD_add W T hN₁ hN₂, e₁, e₂, cmpD_add W T hy₁'.1 hy₂'.1, map_add, smul_add]
    | smul o z _ h =>
      obtain ⟨hN, y, hy, e⟩ := h
      have hy' : y ∈ W.N T ∧ Formalism.MainNotions.CrystallineLiftingInputs.DL W T (c - 1) y := hy
      have ec : Formalism.MainNotions.LiftingTheory.qp W ^ B • (o • z) = o • (Formalism.MainNotions.LiftingTheory.qp W ^ B • z) := osmul_comm W T _ _ _
      have hoN : o • (Formalism.MainNotions.LiftingTheory.qp W ^ B • z) ∈ W.N T := by
        rw [← algebraMap_smul (LetA O n) o]; exact (W.N T).smul_mem _ hN
      refine ⟨ec ▸ hoN, o • y, (Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1)).smul_mem o hy, ?_⟩
      rw [ec, cmpD_osmul W T o hN, e, cmpD_osmul W T o hy'.1, map_smul, smul_comm]
  obtain ⟨hN, y, hy, e⟩ := key z hz
  refine ⟨y, hy, ?_⟩
  rw [← huv]
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  have hπN : W.π₀ • y₀ ∈ W.N T := (W.N T).smul_mem _ hy₀'.1
  rw [cmpD_add W T hπN hN, e, cmpD_smul_letter W T c W.π₀ hy₀'.1 hy₀'.2.1]
  have h0 : PowerSeries.constantCoeff (W.π₀ c) = 0 := Formalism.MainNotions.UnusedSlot80.ToolsR.π₀₁_cc hR
  rw [h0, map_zero, zero_smul, zero_add]
end Formalism.MainNotions.N.Pv.LocalLengthBound
