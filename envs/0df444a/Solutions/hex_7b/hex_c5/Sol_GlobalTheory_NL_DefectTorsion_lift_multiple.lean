-- Prove2me | solution 1 for GlobalTheory.NL.DefectTorsion.lift_multiple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:48:28.013479+00:00
-- url     : https://prove2.me/submissions/8e52b04c-d15a-4557-983b-ce4ed759f0a7

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_4f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrAAndNatural
import Definitions.hex_ce.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneNotMemFilOne
import Definitions.hex_cb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeGaloisTrivialModUniformizer
import Definitions.hex_24.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fKsOntoUpToPow
import Definitions.hex_aa.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumpsStatement
import Definitions.hex_18.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNOfMapMemSaturatedStatement
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNCokernelKilledByPowerStatement
import Definitions.hex_98.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachIntegralComplexCocycleClassFiniteStatement
import Definitions.hex_4e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fClassWachPairJumpsStatement
import Definitions.hex_9d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DefectTorsionSecondCohomologyKernel
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_NL_DefectTorsion_mem_aN
import Theorems.hex_5c.hex_ae.Thm_GlobalTheory_NL_DefectTorsion_mem_invN
import Theorems.hex_26.hex_79.Thm_GlobalTheory_NL_DefectTorsion_map_smulA
import Theorems.hex_b8.hex_ad.Thm_GlobalTheory_NL_DefectTorsion_mem_Z1D
import Theorems.hex_d9.hex_0a.Thm_Bridge_TateSpanAlt_smul_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_0e.hex_6b.Thm_GlobalTheory_AdmLoc_SameSS_congr
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_9b.hex_ce.Thm_GlobalTheory_HlCoc_sndHom_apply
import Theorems.hex_5f.hex_f4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaloisLatticeModuleActions_coe_latAct
import Theorems.hex_90.hex_a3.Thm_GlobalTheory_NL_NygaardFrobeniusPower_map_smulA
import Theorems.hex_db.hex_a5.Thm_GlobalTheory_NL_PhiSpanKer_map_smulA
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.CrysExt.incl_tmul
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] GlobalTheory.HlCoc.sndHom_apply
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.GaloisLatticeModuleActions.coe_latAct
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
namespace GlobalTheory.NL.DefectTorsion
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {T₀ T₁ T₂ : LocLat G Qp LL O} (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L)
set_option maxHeartbeats 1000000 in
private theorem lift_multiple_lemma (l M : ℕ) (c₁ : IsCrys PD T₁.ρ) (c₂ : IsCrys PD T₂.ρ)
    (hnat : W.ClNat) (h2 : p2 W T₁) (hφ : ∀ x ∈ W.N T₁, W.Q ^ M • W.φD T₁ x ∈ W.N T₁)
    (hc : p2c W T₂ M)
    (hcok : ∃ c : ℕ, ∀ z ∈ W.N T₂, ∃ y ∈ W.N T₁, W.map π y = ((l : ℕ) : LetA O n) ^ c • z)
    (hrex : ∀ κ₂ ∈ H1fIntegralCyclotomicLayer W T₂, ∃ (c : ℕ), ∃ κ₁ ∈ H1fIntegralCyclotomicLayer W T₁,
      (resHom π W.GKs).H1map κ₁ = (l ^ c : ℕ) • κ₂)
    (hc3 : ∀ κ ∈ H1fIntegralCyclotomicLayer W T₁, ∃ (c : ℕ) (y z : W.DD T₁) (hyz : (y, z) ∈ W.divisibleCocycles T₁),
      y ∈ invN W T₁ (W.Q ^ M) ∧ z ∈ aN W T₁ W.X ∧ W.cl T₁ ⟨(y, z), hyz⟩ = (l ^ c : ℕ) • κ)
    (y₂ z₂ : W.DD T₂) (hy₂ : y₂ ∈ invN W T₂ (W.Q ^ M)) (hz₂ : z₂ ∈ aN W T₂ W.X)
    (hyz₂ : (y₂, z₂) ∈ W.divisibleCocycles T₂) :
    ∃ (k : ℕ) (y z : W.DD T₁), (y, z) ∈ W.divisibleCocycles T₁ ∧ y ∈ invN W T₁ (W.Q ^ M) ∧ z ∈ aN W T₁ W.X ∧
      W.map π y = (l ^ k : ℕ) • y₂ ∧ W.map π z = (l ^ k : ℕ) • z₂ := by
  obtain ⟨-, hc'⟩ := hc
  have mγ : ∀ {S S' : LocLat G Qp LL O} (f : LatHom S.L S'.L) (x : W.DD S),
      W.map f (W.γ S x) = W.γ S' (W.map f x) := fun f x => W.map_γ f W.gam x
  have mφ : ∀ {S S' : LocLat G Qp LL O} (f : LatHom S.L S'.L) (x : W.DD S),
      W.map f (W.φD S x) = W.φD S' (W.map f x) := fun f x => W.map_φ f x
  obtain ⟨hκ₂, -⟩ := hc' y₂ z₂ hy₂ hz₂ hyz₂
  obtain ⟨c, κ₁, hκ₁, hres⟩ := hrex _ hκ₂
  obtain ⟨c', y, z, hyz, hy, hz, hcl⟩ := hc3 κ₁ hκ₁
  obtain ⟨c'', hcok'⟩ := hcok
  have hyz' : (W.map π y, W.map π z) ∈ W.divisibleCocycles T₂ := by
    rw [mem_Z1D]
    have h0 := (mem_Z1D W T₁ y z).1 hyz
    rw [← mγ, ← mφ, ← map_sub, ← map_sub, ← map_sub, h0, map_zero]
  have hnat' := hnat π ⟨(y, z), hyz⟩ ⟨(W.map π y, W.map π z), hyz'⟩ rfl
  have hD : (W.map π y - (l ^ c' * l ^ c) • y₂, W.map π z - (l ^ c' * l ^ c) • z₂) ∈ W.divisibleCocycles T₂ := by
    have h := Submodule.sub_mem _ hyz' (Submodule.smul_of_tower_mem _ (l ^ c' * l ^ c) hyz₂)
    rwa [Prod.smul_mk, Prod.mk_sub_mk] at h
  have hcl0 : W.cl T₂ ⟨(W.map π y - (l ^ c' * l ^ c) • y₂, W.map π z - (l ^ c' * l ^ c) • z₂), hD⟩ = 0 := by
    have e2 : W.cl T₂ ⟨(W.map π y - (l ^ c' * l ^ c) • y₂, W.map π z - (l ^ c' * l ^ c) • z₂), hD⟩ =
        W.cl T₂ ⟨(W.map π y, W.map π z), hyz'⟩ - (l ^ c' * l ^ c) • W.cl T₂ ⟨(y₂, z₂), hyz₂⟩ := by
      rw [← map_nsmul, ← map_sub]
      congr 1
    have e3 : W.cl T₂ ⟨(W.map π y, W.map π z), hyz'⟩ = (l ^ c' * l ^ c) • W.cl T₂ ⟨(y₂, z₂), hyz₂⟩ := by
      have h1 : W.cl T₂ ⟨(W.map π y, W.map π z), hyz'⟩ =
          (resHom π W.GKs).H1map (W.cl T₁ ⟨(y, z), hyz⟩) := hnat'.symm
      rw [h1, hcl, map_nsmul, hres, smul_smul]
    rw [e2, e3, sub_self]
  have hyD : W.map π y - (l ^ c' * l ^ c) • y₂ ∈ invN W T₂ (W.Q ^ M) := by
    rw [mem_invN, smul_sub, ← map_smulA, smul_comm (W.Q ^ M) (l ^ c' * l ^ c)]
    exact Submodule.sub_mem _ (W.map_N π c₁ c₂ _ ((mem_invN W T₁ _ _).1 hy))
      (Submodule.smul_of_tower_mem _ _ ((mem_invN W T₂ _ _).1 hy₂))
  have hπz : W.map π z ∈ aN W T₂ W.X := by
    obtain ⟨m, hm, rfl⟩ := (mem_aN W T₁ W.X z).1 hz
    exact (mem_aN W T₂ W.X _).2 ⟨_, W.map_N π c₁ c₂ _ hm, (map_smulA W π _ _).symm⟩
  have hzD : W.map π z - (l ^ c' * l ^ c) • z₂ ∈ aN W T₂ W.X :=
    Submodule.sub_mem _ hπz (Submodule.smul_of_tower_mem _ _ hz₂)
  obtain ⟨m, hm, hym, hzm⟩ := (hc' _ _ hyD hzD hD).2 hcl0
  obtain ⟨m₁, hm₁, hπm₁⟩ := hcok' m hm
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hπm₁
  refine ⟨c'' + (c' + c), (l ^ c'' : ℕ) • y - (W.φD T₁ m₁ - m₁), (l ^ c'' : ℕ) • z - (W.γ T₁ m₁ - m₁),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_Z1D]
    have h0 := (mem_Z1D W T₁ y z).1 hyz
    have hc0 : W.φD T₁ (W.γ T₁ m₁) = W.γ T₁ (W.φD T₁ m₁) := W.φγ_comm T₁ W.gam m₁
    have e0 : W.γ T₁ y = y + (W.φD T₁ z - z) := by
      rw [← sub_eq_zero, ← h0]
      abel
    simp only [map_sub, map_nsmul, hc0, e0]
    simp only [smul_add, smul_sub]
    abel
  · rw [mem_invN, smul_sub, smul_sub, smul_comm (W.Q ^ M) (l ^ c'')]
    exact Submodule.sub_mem _ (Submodule.smul_of_tower_mem _ _ ((mem_invN W T₁ _ _).1 hy))
      (Submodule.sub_mem _ (hφ m₁ hm₁) (Submodule.smul_mem _ _ hm₁))
  · exact Submodule.sub_mem _ (Submodule.smul_of_tower_mem _ _ hz) (h2.2.2 m₁ hm₁)
  · simp only [map_sub, map_nsmul, mφ, hπm₁]
    rw [← smul_sub, ← smul_sub, ← hym, sub_sub_cancel, smul_smul, pow_add, pow_add]
  · simp only [map_sub, map_nsmul, mγ, hπm₁]
    rw [← smul_sub, ← smul_sub, ← hzm, sub_sub_cancel, smul_smul, pow_add, pow_add]
end Generic
end GlobalTheory.NL.DefectTorsion
end

set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.DefectTorsion
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {T₀ T₁ T₂ : LocLat G Qp LL O} (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L)
namespace GlobalTheory.NL.DefectTorsion
theorem _root_.solution (l M : ℕ) (c₁ : IsCrys PD T₁.ρ) (c₂ : IsCrys PD T₂.ρ)
    (hnat : W.ClNat) (h2 : p2 W T₁) (hφ : ∀ x ∈ W.N T₁, W.Q ^ M • W.φD T₁ x ∈ W.N T₁)
    (hc : p2c W T₂ M)
    (hcok : ∃ c : ℕ, ∀ z ∈ W.N T₂, ∃ y ∈ W.N T₁, W.map π y = ((l : ℕ) : LetA O n) ^ c • z)
    (hrex : ∀ κ₂ ∈ H1fIntegralCyclotomicLayer W T₂, ∃ (c : ℕ), ∃ κ₁ ∈ H1fIntegralCyclotomicLayer W T₁,
      (resHom π W.GKs).H1map κ₁ = (l ^ c : ℕ) • κ₂)
    (hc3 : ∀ κ ∈ H1fIntegralCyclotomicLayer W T₁, ∃ (c : ℕ) (y z : W.DD T₁) (hyz : (y, z) ∈ W.divisibleCocycles T₁),
      y ∈ invN W T₁ (W.Q ^ M) ∧ z ∈ aN W T₁ W.X ∧ W.cl T₁ ⟨(y, z), hyz⟩ = (l ^ c : ℕ) • κ)
    (y₂ z₂ : W.DD T₂) (hy₂ : y₂ ∈ invN W T₂ (W.Q ^ M)) (hz₂ : z₂ ∈ aN W T₂ W.X)
    (hyz₂ : (y₂, z₂) ∈ W.divisibleCocycles T₂) :
    ∃ (k : ℕ) (y z : W.DD T₁), (y, z) ∈ W.divisibleCocycles T₁ ∧ y ∈ invN W T₁ (W.Q ^ M) ∧ z ∈ aN W T₁ W.X ∧
      W.map π y = (l ^ k : ℕ) • y₂ ∧ W.map π z = (l ^ k : ℕ) • z₂ := by
  exact lift_multiple_lemma W π l M c₁ c₂ hnat h2 hφ hc hcok hrex hc3 y₂ z₂ hy₂ hz₂ hyz₂
end GlobalTheory.NL.DefectTorsion
