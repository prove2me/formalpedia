-- Prove2me | solution 1 for PIW.MassDataColumns.theta_eps_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:49:56.163684+00:00
-- url     : https://prove2.me/submissions/ae3ba0a0-ff27-430f-8dff-f43a35e82ecf

import Definitions.hex_a6.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_QtoPInvMulVec
import Definitions.hex_8e.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_SecondProjWeightVectorZero
import Theorems.hex_8c.hex_5e.Thm_PIW_MassDataColumns_gOf_nonunit
import Theorems.hex_cd.hex_c7.Thm_PIW_MassDataColumns_coords_weight_vector
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_be.hex_55.Thm_MassDataIdxSteps_imA_bw_eps
import Theorems.hex_c4.hex_84.Thm_P2M_MassDataIdxSteps_imA_eps__eq_a0830c732af1
import Theorems.hex_00.hex_fa.Thm_PIW_MassDataColumns_crd_smul
import Theorems.hex_ad.hex_9f.Thm_PIW_MassDataColumns_psiV_sigA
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
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}
variable (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (Q : GL (Idx D.R.rS D.R.k) (FpX X p))
namespace PIW.MassDataColumns
theorem _root_.solution (hθ : IsSplitEquiv X p θ) (hW : WClause X hb u p θ Q) (i : Fin D.R.k) :
    θ (epsP X p) = (1, 0) := by
  have hσ : sigR (FpX X p) X.B.I.cm.sig (epsP X p) = 1 - epsP X p :=
    (psiV_sigA X p X.ew).symm.trans (imA_eps'_eq (X := X) p).symm
  have hsw := hθ (epsP X p)
  rw [hσ, map_sub, map_one] at hsw
  have key : ∀ N : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p),
      crd X p θ Q (N *ᵥ PI.FinKW.vecV X.B.I p.1 (X.bw i)) =
        (θ (epsP X p)).1 • crd X p θ Q (N *ᵥ PI.FinKW.vecV X.B.I p.1 (X.bw i)) := by
    intro N
    rw [← crd_smul, ← Matrix.mulVec_smul, imA_bw_eps]
  obtain ⟨c, hc⟩ := coords_weight_vector X hb u p θ Q hW i
  have h2 := hc
  rw [key] at h2
  rw [hc] at h2
  have h3 := congrFun h2 (wI i)
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul] at h3
  have ha : (θ (epsP X p)).1 = 1 := by
    by_contra hne
    have h5 : ((θ (epsP X p)).1 - 1) *
        (1 - ((gOf p : ℕ) : FpX X p) * ((c (wI i) : p.1.adicCompletionIntegers X.B.I.F) : FpX X p)) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.1 h5 with h | h
    · exact hne (sub_eq_zero.1 h)
    · apply gOf_nonunit X p
      refine isUnit_iff_exists_inv.2 ⟨c (wI i), ?_⟩
      apply Subtype.ext
      push_cast
      linear_combination -h
  have h6 := congrArg Prod.fst hsw
  simp only [Prod.fst_sub, Prod.fst_one, Prod.fst_swap, ha, sub_self] at h6
  exact Prod.ext ha h6.symm
end PIW.MassDataColumns
