-- Prove2me | solution 1 for Formalism.L2.DIV.nb_scaleW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:18:24.146461+00:00
-- url     : https://prove2.me/submissions/967448c4-c75f-4f29-a874-644f6379ab51

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_6b.hex_27.Thm_Formalism_L2_DIV_nb_blockAct_smul
import Theorems.hex_d4.hex_a7.Thm_Formalism_L2_DIV_nb_wsmul
import Theorems.hex_8e.hex_fb.Thm_Formalism_L2_DIV_nb_nabW_le_VV
import Theorems.hex_10.hex_f0.Thm_Formalism_L2_DIV_nb_det_scale
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_30.hex_af.Thm_Formalism_GradedWeylDivisibility_blockActTensor
import Theorems.hex_e5.hex_c4.Thm_Formalism_GradedWeylDivisibility_dualWeylRowStable
import Theorems.hex_00.hex_8f.Thm_Formalism_GradedWeylDivisibility_ldtwist_map_rowAct
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
namespace Formalism.L2.DIV
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (lam : ι → DomWeight n) (d : K) (g : ι → GL (Fin n) K)
    (h1 : ∀ τ a b, d * (g τ : Matrix (Fin n) (Fin n) K) a b ∈ (algebraMap (Ow w) K).range)
    (h2 : ∀ τ a b, d * (((g τ)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b ∈ (algebraMap (Ow w) K).range)
    (x : Pol K ι n) (hx : x ∈ nbNabW w lam) : d ^ nbN lam • actP lam g x ∈ nbNabW w lam := by
  have hxV := nb_nabW_le_VV w lam x hx
  have e1 : d ^ nbN lam • actP lam g x =
      ((∏ τ, d ^ (n * (lam τ).detShift.natAbs) * detPow K n (g τ) (lam τ).detShift)) •
        Formalism.GradedWeylDivisibility.blockAct K (fun τ => d • ((g τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ) x := by
    rw [nb_blockAct_smul lam d _ x hxV, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    simp only [actP, trAct, detTwK, nbN, LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_smul, pow_add]
    congr 1
    ring
  rw [e1]
  have h3 : (∏ τ, d ^ (n * (lam τ).detShift.natAbs) * detPow K n (g τ) (lam τ).detShift) ∈
      (algebraMap (Ow w) K).range :=
    Subring.prod_mem _ fun τ _ => nb_det_scale w d (g τ) (h1 τ) (h2 τ) _
  obtain ⟨r, hr⟩ := h3
  rw [← hr, ← nb_wsmul]
  refine Submodule.smul_mem _ r ?_
  refine (Formalism.GradedWeylDivisibility.blockActTensor (Ow w) K ι n n _).2 _ _ ?_ x hx
  rintro τ _ ⟨f0, hf0, rfl⟩
  choose U hU using h1 τ
  have e : d • ((g τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = ((Matrix.of U)ᵀ).map (algebraMap (Ow w) K) := by
    ext a b
    simp [hU]
  refine ⟨Formalism.GradedWeylDivisibility.rowAct (Ow w) (Matrix.of U)ᵀ f0, Formalism.GradedWeylDivisibility.dualWeylRowStable (Ow w) n n _ _ f0 hf0, ?_⟩
  rw [e]
  exact Formalism.GradedWeylDivisibility.ldtwist_map_rowAct (algebraMap (Ow w) K) _ f0
end Formalism.L2.DIV
