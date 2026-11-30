-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UnivLinkPf.univLinkPf_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:24:23.24955+00:00
-- url     : https://prove2.me/submissions/ebfd0536-ddee-4b79-9f08-d1f2c40d09c0

import Definitions.hex_0e.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfA
import Definitions.hex_d9.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfB
import Theorems.hex_4c.hex_3b.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_map_osmul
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
import Theorems.hex_78.hex_6f.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_map_InvS
import Theorems.hex_d3.hex_19.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_map_PiNS
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_11.hex_98.Thm_P2M_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_map_Z1D__56d36f3fd733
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UnivLinkPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Ln34.UnivLinkPf
theorem _root_.solution {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (hc₁ : IsCrys PD T₁.ρ) (hc₂ : IsCrys PD T₂.ρ) (hK : W.ClKNat)
    {π' Eπ : LetA O n} {h' M σ N : ℕ} {c : ZMod n}
    (hR₁ : InvLift W T₁ π' Eπ h' M σ c) (hR₂ : InvLift W T₂ π' Eπ h' M σ c)
    (hC₁ : ClassMap W T₁ π' Eπ h' M c) (hC₂ : ClassMap W T₂ π' Eπ h' M c)
    {r : ℕ} (Yb : Fin r → W.DD T₂) (Ybb : Fin r → W.DD T₂)
    (hYbb : ∀ i, Ybb i ∈ InvS W T₂ π' Eπ h' M c)
    (hYbbR : ∀ i, ((PD.p : ℕ) : O) ^ σ • Yb i - Ybb i ∈ PiNS W T₂ π' 1)
    (Pb : Fin r → ↥(W.wachCocyclesDelta T₂)) (hPb1 : ∀ i, (Pb i : W.DD T₂ × W.DD T₂).1 = Ybb i)
    (hPb2 : ∀ i, (Pb i : W.DD T₂ × W.DD T₂).2 ∈ PiNS W T₂ π' M)
    (pr : ↥(W.wachCocyclesDelta T₂)) (hpr1 : (pr : W.DD T₂ × W.DD T₂).1 ∈ InvS W T₂ π' Eπ h' M c)
    (hpr2 : (pr : W.DD T₂ × W.DD T₂).2 ∈ PiNS W T₂ π' M)
    (w₁ : W.DD T₁) (hw₁ : w₁ ∈ InvS W T₁ π' Eπ h' 1 c) (o : Fin r → O)
    (hrel : ((PD.p : ℕ) : O) ^ N • (pr : W.DD T₂ × W.DD T₂).1 - W.map F w₁ - ∑ i, o i • Yb i ∈
      PiNS W T₂ π' 1) :
    ∃ pr₁ : ↥(W.wachCocyclesDelta T₁), (pr₁ : W.DD T₁ × W.DD T₁).1 ∈ InvS W T₁ π' Eπ h' M c ∧
      (pr₁ : W.DD T₁ × W.DD T₁).2 ∈ PiNS W T₁ π' M ∧
      ((PD.p : ℕ) : O) ^ (σ + N) • W.clK T₂ pr =
        LatHom.H1map F (W.clK T₁ pr₁) + ∑ i, o i • W.clK T₂ (Pb i) := by
  obtain ⟨wb, hwbM, hwbR⟩ := hR₁.1 w₁ hw₁
  obtain ⟨z₁, hz₁M, hz₁Z⟩ := hC₁.1 wb hwbM
  have hFZ := univLinkPf_map_Z1DΔ W F hz₁Z
  have hnat : LatHom.H1map F (W.clK T₁ ⟨(wb, z₁), hz₁Z⟩) =
      W.clK T₂ ⟨(W.map F wb, W.map F z₁), hFZ⟩ :=
    hK F ⟨(wb, z₁), hz₁Z⟩ ⟨(W.map F wb, W.map F z₁), hFZ⟩ rfl
  have hE : ((PD.p : ℕ) : O) ^ (σ + N) • (pr : W.DD T₂ × W.DD T₂).1 -
      (W.map F wb + ∑ i, o i • Ybb i) ∈ PiNS W T₂ π' M := by
    apply hR₂.2
    · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hpr1)
        (Submodule.add_mem _ (univLinkPf_map_InvS W F hc₁ hc₂ π' Eπ h' M c hwbM)
          (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hYbb i)))
    · have e1 := (Submodule.Quotient.mk_eq_zero (PiNS W T₂ π' 1)).2 hrel
      have e2 := (Submodule.Quotient.mk_eq_zero (PiNS W T₂ π' 1)).2
        (univLinkPf_map_PiNS W F hc₁ hc₂ π' 1 hwbR)
      have e3 : ∀ i, (PiNS W T₂ π' 1).mkQ (Ybb i) =
          ((PD.p : ℕ) : O) ^ σ • (PiNS W T₂ π' 1).mkQ (Yb i) := by
        intro i
        have h := (Submodule.Quotient.mk_eq_zero (PiNS W T₂ π' 1)).2 (hYbbR i)
        rw [← Submodule.mkQ_apply, map_sub, map_smul, sub_eq_zero] at h
        exact h.symm
      rw [← Submodule.mkQ_apply] at e1 e2
      simp only [map_sub, map_sum, map_smul] at e1
      rw [sub_sub, sub_eq_zero] at e1
      rw [map_sub, map_sub, univLinkPf_map_osmul, map_smul, sub_eq_zero] at e2
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
      simp only [map_sub, map_add, map_sum, map_smul, e3]
      rw [pow_add, mul_smul, e1, ← e2, smul_add, Finset.smul_sum]
      simp only [smul_smul, mul_comm (((PD.p : ℕ) : O) ^ σ)]
      abel
  let Pc : ↥(W.wachCocyclesDelta T₂) := ⟨(W.map F wb, W.map F z₁), hFZ⟩ + ∑ i, o i • Pb i
  have hPc1 : (Pc : W.DD T₂ × W.DD T₂).1 = W.map F wb + ∑ i, o i • Ybb i := by
    simp only [Pc, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul,
      Prod.fst_add, Prod.fst_sum, Prod.smul_fst, hPb1]
  have hPc2 : (Pc : W.DD T₂ × W.DD T₂).2 =
      W.map F z₁ + ∑ i, o i • (Pb i : W.DD T₂ × W.DD T₂).2 := by
    simp only [Pc, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul,
      Prod.snd_add, Prod.snd_sum, Prod.smul_snd]
  have hcl := hC₂.2.1 (((PD.p : ℕ) : O) ^ (σ + N) • pr) Pc
    (by rw [Submodule.coe_smul, Prod.smul_fst]; exact Submodule.smul_mem _ _ hpr1)
    (by rw [Submodule.coe_smul, Prod.smul_snd]; exact Submodule.smul_mem _ _ hpr2)
    (by rw [hPc1]; exact Submodule.add_mem _ (univLinkPf_map_InvS W F hc₁ hc₂ π' Eπ h' M c hwbM)
          (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hYbb i)))
    (by rw [hPc2]; exact Submodule.add_mem _ (univLinkPf_map_PiNS W F hc₁ hc₂ π' M hz₁M)
          (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hPb2 i)))
    (by rw [Submodule.coe_smul, Prod.smul_fst, hPc1]; exact hE)
  refine ⟨⟨(wb, z₁), hz₁Z⟩, hwbM, hz₁M, ?_⟩
  calc ((PD.p : ℕ) : O) ^ (σ + N) • W.clK T₂ pr
        = W.clK T₂ (((PD.p : ℕ) : O) ^ (σ + N) • pr) := (map_smul (W.clK T₂) _ pr).symm
    _ = W.clK T₂ Pc := hcl
    _ = W.clK T₂ ⟨(W.map F wb, W.map F z₁), hFZ⟩ + W.clK T₂ (∑ i, o i • Pb i) :=
        map_add (W.clK T₂) _ _
    _ = LatHom.H1map F (W.clK T₁ ⟨(wb, z₁), hz₁Z⟩) + ∑ i, o i • W.clK T₂ (Pb i) :=
        congrArg₂ (· + ·) hnat.symm ((map_sum (W.clK T₂) _ _).trans
          (Finset.sum_congr rfl fun i _ => map_smul (W.clK T₂) _ _))
end Formalism.MainNotions.N.Ln34.UnivLinkPf
