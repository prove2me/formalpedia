-- Prove2me | solution 2 for GlobalTheory.NL.CompD.mu_iota_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:44:38.764485+00:00
-- url     : https://prove2.me/submissions/977e3348-f687-462e-ac3a-1eebe263e8df

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_76.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamDieudonneSpansTensorDeRhamPeriods
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Theorems.hex_6e.hex_99.Thm_GlobalTheory_NL_CompD_mu_mu
import Theorems.hex_e3.hex_88.Thm_GlobalTheory_NL_CompD_exists_sum
import Theorems.hex_c1.hex_95.Thm_GlobalTheory_NL_CompD_mem_DcrisL
import Theorems.hex_0c.hex_5d.Thm_GlobalTheory_NL_CompD_mem_DdRE
import Theorems.hex_21.hex_6b.Thm_GlobalTheory_NL_CompD_iota_mem
import Theorems.hex_e6.hex_ae.Thm_GlobalTheory_NL_CompD_iota_mu
import Theorems.hex_bd.hex_b1.Thm_GlobalTheory_NL_CompD_mu_mem_Dcris
import Theorems.hex_12.hex_0d.Thm_GlobalTheory_NL_CompD_mu_mem_others
import Theorems.hex_ca.hex_0d.Thm_GlobalTheory_NL_CompD_exists_part
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_d0.hex_33.Thm_GlobalTheory_DRFil_mem_DdRE
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_bd.hex_57.Thm_GlobalTheory_DeRhamCompare_mem_DdRE
import Theorems.hex_ce.hex_f6.Thm_GlobalTheory_DeRhamSplit_mul_mem_DdR
import Theorems.hex_d7.hex_d3.Thm_GlobalTheory_FontCmp_mem_DcrisL
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_fc.hex_43.Thm_GlobalTheory_MemLoc_LogEx_exists_sum
import Theorems.hex_6c.hex_82.Thm_GlobalTheory_MemLoc_Model_exists_part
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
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



set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CompD
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] (T : LocLat G Qp LL O)
namespace GlobalTheory.NL.CompD
theorem _root_.solution [FiniteDimensional Qp K] [FiniteDimensional Qp K₀]
    (hc : Fintype.card (K →ₐ[Qp] LL) = finrank Qp K) (hc0 : Fintype.card (K₀ →ₐ[Qp] LL) = finrank Qp K₀)
    (τ : K →ₐ[Qp] LL) (k : K) (d : T.V ⊗[Qp] B) (hd : d ∈ Dcris PD T.ρ) :
    mu Qp LL T.V (algebraMap K BdR k) (ιV PD (LL := LL) (V := T.V) d) ∈
      (DcrisL PD T.ρ (τ.comp (IsScalarTower.toAlgHom Qp K₀ K))).map (ιV PD (LL := LL) (V := T.V)) ⊔
        others PD T τ := by
  obtain ⟨y, h1, h2⟩ := exists_sum hc0 _ (mu_mem_Dcris PD T) d hd
  rw [← h1, map_sum, map_sum]
  refine Submodule.sum_mem _ fun σ _ => ?_
  let N : Submodule LL (T.V ⊗[Qp] BdR) := DdR PD T.ρ ⊓ ⨅ c : K₀,
    LinearMap.ker (mu Qp LL T.V (algebraMap K BdR (algebraMap K₀ K c)) - σ c • LinearMap.id)
  have hN : ∀ x, x ∈ N ↔ x ∈ DdR PD T.ρ ∧
      ∀ c, mu Qp LL T.V (algebraMap K BdR (algebraMap K₀ K c)) x = σ c • x := by
    simp [N, Submodule.mem_iInf, sub_eq_zero]
  obtain ⟨z, hz1, hz2, hz3⟩ := exists_part PD T hc τ N inf_le_left (fun c x hx => by
      rw [hN] at hx ⊢
      refine ⟨GlobalTheory.DeRhamSplit.mul_mem_DdR PD T.ρ c x hx.1, fun c' => ?_⟩
      rw [mu_mu, mul_comm, ← mu_mu, hx.2, map_smul])
    (ιV PD (LL := LL) (V := T.V) (y σ)) (by
      rw [hN]
      exact ⟨iota_mem PD T _ (h2 σ).1, fun c => by rw [← iota_mu, (h2 σ).2, map_smul]⟩)
  by_cases hσ : σ = τ.comp (IsScalarTower.toAlgHom Qp K₀ K)
  · have e : mu Qp LL T.V (algebraMap K BdR k) (ιV PD (LL := LL) (V := T.V) (y σ)) =
        τ k • ιV PD (LL := LL) (V := T.V) (y σ) +
          (mu Qp LL T.V (algebraMap K BdR k) (ιV PD (LL := LL) (V := T.V) (y σ) - z) -
            τ k • (ιV PD (LL := LL) (V := T.V) (y σ) - z)) := by
      rw [map_sub, ((mem_DdRE PD T τ z).1 hz2).2 k, smul_sub]
      abel
    rw [e]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_map_of_mem ?_))
      (Submodule.sub_mem _ (mu_mem_others PD T τ k _ hz3) (Submodule.smul_mem _ _ hz3))
    rw [← hσ, mem_DcrisL]
    exact h2 σ
  · obtain ⟨c, hc⟩ : ∃ c, σ c - τ (algebraMap K₀ K c) ≠ 0 := by
      by_contra h
      push Not at h
      exact hσ (AlgHom.ext fun c => sub_eq_zero.1 (h c))
    have hz : z = 0 := by
      rw [← smul_eq_zero_iff_right hc, sub_smul, ← ((hN z).1 hz1).2 c, ((mem_DdRE PD T τ z).1 hz2).2, sub_self]
    rw [hz, sub_zero] at hz3
    exact Submodule.mem_sup_right (mu_mem_others PD T τ k _ hz3)
end GlobalTheory.NL.CompD
