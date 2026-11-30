-- Prove2me | solution 1 for Formalism.L2.DIV.pairingPositive_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:48:11.798951+00:00
-- url     : https://prove2.me/submissions/7cf3590f-e8b3-45f3-8b11-24efe7a96217

import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Theorems.hex_f6.hex_73.Thm_Formalism_L2_DIV_ps_factor
import Theorems.hex_54.hex_43.Thm_Formalism_L2_DIV_ps_blockAct_injective
import Theorems.hex_80.hex_27.Thm_Formalism_L2_DIV_ps_nfL_pos
import Theorems.hex_53.hex_da.Thm_Formalism_L2_DIV_ps_nfL_symm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_91.hex_7f.Thm_Formalism_L2_Col_linearIndependent_map
import Theorems.hex_9f.hex_9b.Thm_Formalism_L2_Col_map_pairP
import Theorems.hex_7c.hex_82.Thm_Formalism_L2_Col_nfL_apply
import Theorems.hex_c6.hex_34.Thm_Formalism_L2_DIV_bVV_coe
import Theorems.hex_5e.hex_b6.Thm_Formalism_L2_DIV_bVVfun_int
import Theorems.hex_a3.hex_29.Thm_Formalism_L2_DIV_pairK_apply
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
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
namespace Formalism.L2.DIV
theorem _root_.solution : PairPos := by
  classical
  intro K _ _ ι _ n lam G φ hG
  choose B hBu hB using fun τ => ps_factor (hG τ).transpose
  set P : VVIdx lam → MvPolynomial (ι × Fin n × Fin n) ℂ :=
    fun i => Formalism.GradedWeylDivisibility.blockAct ℂ B (map φ (bVVfun K lam i)) with hP
  set c : ℂ := ∏ τ, ((G τ).map φ).det ^ (lam τ).detShift with hc
  have hM : ∀ i j, φ (pairK lam G (bVV K lam i) (bVV K lam j)) = c * Formalism.L2.Col.nfL lam (P i) (P j) := by
    intro i j
    rw [pairK_apply, bVV_coe, bVV_coe, Formalism.L2.Col.map_pairP φ lam G B hB _ _ ?_, Formalism.L2.Col.nfL_apply]
    intro m
    obtain ⟨Q, hQ⟩ := bVVfun_int K lam i
    rw [hQ, coeff_map]
    simp
  have hli : LinearIndependent ℂ P := by
    have h1 := Formalism.L2.Col.linearIndependent_map φ (bVVfun K lam) (bVVfun_spec K lam).1
    exact h1.map' (Formalism.GradedWeylDivisibility.blockAct ℂ B).toLinearMap (LinearMap.ker_eq_bot.mpr (ps_blockAct_injective B hBu))
  have hcpos : 0 < c := Finset.prod_pos fun τ _ => zpow_pos (hG τ).det_pos _
  have hcs : star c = c := (IsSelfAdjoint.of_nonneg hcpos.le).star_eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, hM, hM, star_mul', hcs, ps_nfL_symm]
  · intro x hx
    have e : star x ⬝ᵥ (Matrix.of fun i j : VVIdx lam => φ (pairK lam G (bVV K lam i) (bVV K lam j))) *ᵥ x =
        c * Formalism.L2.Col.nfL lam (∑ i, x i • P i) (∑ j, x j • P j) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, hM, map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ,
        LinearMap.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum, Pi.star_apply, starRingEnd_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    refine mul_pos hcpos (ps_nfL_pos lam _ ?_)
    intro h0
    exact hx (funext fun i => Fintype.linearIndependent_iff.mp hli x h0 i)
end Formalism.L2.DIV
