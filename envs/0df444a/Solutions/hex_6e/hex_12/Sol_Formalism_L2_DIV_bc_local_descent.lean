-- Prove2me | solution 1 for Formalism.L2.DIV.bc_local_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:15:52.352238+00:00
-- url     : https://prove2.me/submissions/6d1b9db6-9fa8-414b-aa6c-5ceb7d7dba97

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_93.hex_c6.Thm_Formalism_L2_DIV_bc_map_smul
import Theorems.hex_c1.hex_dc.Thm_Formalism_L2_DIV_bc_descent_span
import Theorems.hex_93.hex_ef.Thm_Formalism_L2_DIV_bc_linearIndependent_map
import Theorems.hex_46.hex_62.Thm_Formalism_L2_DIV_bc_local_basis
import Theorems.hex_89.hex_86.Thm_Formalism_L2_DIV_map_mem_localized_one
import Theorems.hex_29.hex_57.Thm_Formalism_L2_DIV_mem_localized_one_of_map_mem
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_67.hex_5f.Thm_Formalism_L2_DIV_lc_le_locP
import Theorems.hex_98.hex_a2.Thm_Formalism_L2_DIV_lc_mem_locP
import Theorems.hex_24.hex_ea.Thm_Formalism_L2_DIV_lc_ne_zero_of_notMem
import Theorems.hex_6a.hex_57.Thm_Formalism_L2_DIV_smul_mem_localized_iff
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K')
namespace Formalism.L2.DIV
theorem _root_.solution {σ : Type} {T : Submodule (𝓞 K) (MvPolynomial σ K)} (hfg : T.FG)
    (w' : HeightOneSpectrum (𝓞 K')) (P : MvPolynomial σ K)
    (h : MvPolynomial.map j P ∈ Formalism.HermitianLatticesTheory.localization₂ w'.asIdeal (bcPol j T)) :
    P ∈ Formalism.HermitianLatticesTheory.localization₂ (bcBelow j w').asIdeal T := by
  classical
  obtain ⟨κ, _, β, hβ, hT⟩ := bc_local_basis (bcBelow j w') hfg
  have hA : ∀ y ∈ bcPol j T, ∃ c : κ → K', (∀ i, c i ∈ Formalism.HermitianLatticesTheory.localization₂ w'.asIdeal (1 : Submodule (𝓞 K') K')) ∧
      y = ∑ i, c i • MvPolynomial.map j (β i) := by
    intro y hy
    unfold bcPol at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t, ht, rfl⟩ := hy
      obtain ⟨c, hc, rfl⟩ := (hT t).1 (lc_le_locP _ _ ht)
      refine ⟨fun i => j (c i), fun i => map_mem_localized_one j w' (hc i), ?_⟩
      simp only [map_sum, bc_map_smul]
    | zero => exact ⟨0, fun i => Submodule.zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨d, hd, rfl⟩ := hy
      refine ⟨c + d, fun i => Submodule.add_mem _ (hc i) (hd i), ?_⟩
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    | smul r x _ hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      refine ⟨fun i => r • c i, fun i => Submodule.smul_mem _ r (hc i), ?_⟩
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (smul_assoc r (c i) _).symm
  obtain ⟨s, hs, hsx⟩ := (lc_mem_locP _ _ _).1 h
  obtain ⟨c, hc, hcs⟩ := hA _ hsx
  have hs0 : algebraMap (𝓞 K') K' s ≠ 0 := by
    intro h0
    exact lc_ne_zero_of_notMem w' hs (FaithfulSMul.algebraMap_injective (𝓞 K') K' (by rw [h0, map_zero]))
  have h1 : MvPolynomial.map j P = ∑ i, ((algebraMap (𝓞 K') K' s)⁻¹ * c i) • MvPolynomial.map j (β i) := by
    have h2 : algebraMap (𝓞 K') K' s • MvPolynomial.map j P = ∑ i, c i • MvPolynomial.map j (β i) := by
      rw [← hcs, algebraMap_smul]
    simp only [mul_smul]
    rw [← Finset.smul_sum, ← h2, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  obtain ⟨d, hd⟩ := bc_descent_span j β _ P h1
  have h3 : ∑ i, (j (d i) - (algebraMap (𝓞 K') K' s)⁻¹ * c i) • MvPolynomial.map j (β i) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← h1, hd, sub_eq_zero]
    simp only [map_sum, bc_map_smul]
  have h4 := Fintype.linearIndependent_iff.1 (bc_linearIndependent_map j β hβ) _ h3
  refine (hT P).2 ⟨d, fun i => mem_localized_one_of_map_mem j w' ?_, hd⟩
  rw [sub_eq_zero.1 (h4 i)]
  refine (smul_mem_localized_iff w' _ hs _).1 ?_
  rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
  exact hc i
end Formalism.L2.DIV
