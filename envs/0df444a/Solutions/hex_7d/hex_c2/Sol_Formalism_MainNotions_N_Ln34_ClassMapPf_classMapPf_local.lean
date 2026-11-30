-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.ClassMapPf.classMapPf_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:47:26.714135+00:00
-- url     : https://prove2.me/submissions/64bed9a3-249a-4cbb-84ef-e87ef63f4b8a

import Definitions.hex_c6.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionFree
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_7e.hex_17.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ClassMapPf
import Theorems.hex_e7.hex_a8.Thm_P2M_Formalism_MainNotions_N_Ln34_ClassMapPf_classMapPf_mem_Z1D__c34346959b41
import Theorems.hex_05.hex_58.Thm_Formalism_MainNotions_N_Ln34_ClassMapPf_classMapPf_cocycle
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_f3.hex_de.Thm_Formalism_ZetaNonvanishing_EisensteinCokernelLengthsFacts_FactorialValuationBoundsFacts_key
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.ClassMapPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.N.Ln34.ClassMapPf
theorem _root_.solution (π' Eπ : LetA O n) (h' M : ℕ) (c : ZMod n)
    (hF : FrobPiN W T π' M)
    (hγ : ∀ x ∈ PiNS W T π' M, W.γD T W.gamK x ∈ PiNS W T π' M)
    (hker : ∀ w : ↥(W.wachCocyclesDelta T), (∃ m : W.DD T, Formalism.MainNotions.DeltaInvariantLattices.DInv W T m ∧
        (w : W.DD T × W.DD T) = (W.φD T m - m, W.γD T W.gamK m - m)) → W.clK T w = 0)
    (hf : ∀ pr : ↥(W.wachCocyclesDelta T), pr.1.1 ∈ InvS W T π' Eπ h' M c → pr.1.2 ∈ PiNS W T π' M →
        W.clK T pr ∈ latticeFiniteCohomology PD T.L) :
    ClassMap W T π' Eπ h' M c := by
  have hPiDel : ∀ x ∈ PiNS W T π' M, x ∈ DelS W T := fun x hx =>
    (Submodule.mem_inf.mp (show x ∈ (Formalism.MainNotions.DeltaInvariantLattices.aN W T (π' ^ M)).restrictScalars O ⊓ DelS W T from hx)).2
  have hPiD : ∀ x ∈ PiNS W T π' M, ∀ δ ∈ W.DelF, W.γD T δ x = x := by
    intro x hx
    simpa [DelS, sub_eq_zero] using hPiDel x hx
  refine ⟨fun w hw => ?_, fun pr pr' hy hz hy' hz' hdiff => ?_, fun pr hy hz => ?_⟩
  · simp only [InvS, LamPS, Submodule.mem_inf, Submodule.mem_comap] at hw
    obtain ⟨⟨⟨_, hwD⟩, _⟩, hwP⟩ := hw
    have hb : W.γD T W.gamK w - w ∈ PiNS W T π' M := by simpa using hwP
    obtain ⟨x, ⟨hxP, hx⟩, _⟩ := hF.2 _ hb
    exact ⟨x, hxP, classMapPf_mem_Z1DΔ W T w x hwD (hPiDel x hxP) hx.symm⟩
  · have hc := classMapPf_cocycle W T pr.2
    have hc' := classMapPf_cocycle W T pr'.2
    obtain ⟨m, ⟨hmP, hm⟩, _⟩ := hF.2 _ hdiff
    have hm' : W.φD T m = (pr.1.1 - pr'.1.1) + m := by rw [← hm, sub_add_cancel]
    have hvP : pr.1.2 - pr'.1.2 ∈ PiNS W T π' M := Submodule.sub_mem _ hz hz'
    have hwP : W.γD T W.gamK m - m - (pr.1.2 - pr'.1.2) ∈ PiNS W T π' M :=
      Submodule.sub_mem _ (Submodule.sub_mem _ (hγ m hmP) hmP) hvP
    have hφw : W.φD T (W.γD T W.gamK m - m - (pr.1.2 - pr'.1.2)) -
        (W.γD T W.gamK m - m - (pr.1.2 - pr'.1.2)) = 0 := by
      have key : (W.γD T W.gamK pr.1.1 - pr.1.1 - (W.φD T pr.1.2 - pr.1.2)) -
          (W.γD T W.gamK pr'.1.1 - pr'.1.1 - (W.φD T pr'.1.2 - pr'.1.2)) = 0 := by
        rw [hc, hc']; abel
      simp only [map_sub, map_add, W.φγ_comm, hm']
      rw [← key]
      abel
    have hw0 : W.γD T W.gamK m - m - (pr.1.2 - pr'.1.2) = 0 := by
      obtain ⟨x0, _, hu0⟩ := hF.2 0 (Submodule.zero_mem _)
      have a1 := hu0 _ ⟨hwP, hφw⟩
      have a2 := hu0 0 ⟨Submodule.zero_mem _, by simp⟩
      exact a1.trans a2.symm
    have hk := hker (pr - pr') ⟨m, fun δ hδ => hPiD m hmP δ hδ, by
      refine Prod.ext ?_ ?_ <;>
        simp only [Submodule.coe_sub, Prod.fst_sub, Prod.snd_sub, hm, sub_eq_zero.mp hw0]⟩
    have hsub : W.clK T (pr - pr') = W.clK T pr - W.clK T pr' := by
      first
        | exact map_sub (W.clK T) pr pr'
        | exact (W.clK T).map_sub pr pr'
        | exact LinearMap.map_sub _ _ _
        | simp
    rw [hsub, sub_eq_zero] at hk
    exact hk
  · have h1 := hf pr hy hz
    obtain ⟨κ0, hκ0, hκeq⟩ := Submodule.mem_map.mp h1
    exact ⟨κ0.1, Submodule.mem_comap.mp hκ0, κ0.2, hκeq⟩
end Formalism.MainNotions.N.Ln34.ClassMapPf
