-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.wach_frobenius_lattice_at_functor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:34:55.900924+00:00
-- url     : https://prove2.me/submissions/062934ef-6b86-4dc4-be84-35fa1d622c0d

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_1c.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM_sub
import Theorems.hex_42.hex_10.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM___b61be1fe8fdf
import Theorems.hex_4e.hex_55.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM__K_f98d7a627b28
import Theorems.hex_3c.hex_bf.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM_add
import Theorems.hex_d8.hex_0c.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM_map
import Theorems.hex_6c.hex_40.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_wach_frobenius_divisibility_ringA
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_ea.hex_43.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_map_mem_Z1D__0bf81113516b
import Theorems.hex_73.hex_32.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_mem_Z1D__480100e2035b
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


attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.latD_φ
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.latD_γ

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
open Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
namespace Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice
theorem _root_.solution [IsDomain O] (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (h2a : Formalism.MainNotions.DeltaInvariantLattices.HerrComplexFirstProperty W) (hnat : Formalism.MainNotions.DeltaInvariantLattices.ClKNatG W)
    (hcomp : IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O) : Formalism.MainNotions.ArcLiftingSetup.FirstWachFiltration W := by
  intro hA h M hM
  replace hnat : W.ClKNat := hnat (fun hp => absurd hp hA.2.2)
  have hg : W.gamK = W.gam := W.gamK_eq_one hA.2.1 hA.2.2
  have hJL : ∀ T : LocLat G Qp LL O, Formalism.MainNotions.ArcLiftingSetup.JumpsLe PD T h →
      Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T (fun _ => h) (fun _ => h) :=
    fun T hJ τ _ _ a ha => Set.mem_Icc.2 (abs_le.1 (hJ τ a ha))
  refine ⟨fun T hT hJ => ?_, fun T T' f hT hT' hJ hJ' c y x hy hcls => ?_⟩
  · obtain ⟨hR, c1, c2⟩ := wach_frobenius_divisibility_ringA hA h5 h9 hcomp T hT h M hM (hJL T hJ)
    refine ⟨c1, fun z hz => ?_, ?_, ?_, ?_⟩
    · obtain ⟨x, ⟨hx, hφ⟩, hu⟩ := c2 z hz
      exact ⟨x, hx, hφ, fun x' hx' he => hu x' ⟨hx', he⟩⟩
    · rintro c y - hyΔ ⟨y', hy', -, hw⟩
      obtain ⟨z, ⟨hz, hφz⟩, -⟩ := c2 _ ⟨y', hy', hw⟩
      have hmem : (y, z) ∈ W.wachCocyclesDelta T := (mem_Z1DΔ y z).2 ⟨by rw [hg, hφz]; rfl, hyΔ, inPM_Δ hR hz⟩
      exact ⟨_, z, hmem, hz, rfl⟩
    · rintro c y₁ y₂ x₁ x₂ - - ⟨z₁, h₁, hz₁, rfl⟩ ⟨z₂, h₂, hz₂, rfl⟩
      exact ⟨z₁ + z₂, (W.wachCocyclesDelta T).add_mem h₁ h₂, inPM_add hz₁ hz₂, (W.clK T).map_add ⟨(y₁, z₁), h₁⟩ ⟨(y₂, z₂), h₂⟩⟩
    · rintro c y - hyΔ ⟨y', hy', -, hyy⟩
      obtain ⟨m, ⟨hm, hφm⟩, -⟩ := c2 y ⟨y', hy', hyy⟩
      have hzm : InPM T M (W.γD T W.gamK m - m) := inPM_sub (inPM_γK hR hg hm) hm
      have hmem : (y, W.γD T W.gamK m - m) ∈ W.wachCocyclesDelta T := by
        refine (mem_Z1DΔ _ _).2 ⟨?_, hyΔ, inPM_Δ hR hzm⟩
        rw [map_sub, W.φγ_comm, ← hφm, map_sub]
        abel
      exact ⟨_, hmem, hzm, (((h2a T hT).2 hA.2.1 hA.2.2).2 _).2 ⟨m, inPM_Δ hR hm, Prod.ext hφm.symm rfl⟩⟩
  · obtain ⟨z, hz, hzN, rfl⟩ := hcls
    exact ⟨W.map f z, map_mem_Z1DΔ f ⟨(y, z), hz⟩, inPM_map f hT hT' hzN,
      (hnat f ⟨(y, z), hz⟩ ⟨_, map_mem_Z1DΔ f ⟨(y, z), hz⟩⟩ rfl).symm⟩
end Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice
