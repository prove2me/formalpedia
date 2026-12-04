-- Prove2me | solution 1 for PositivityTheory.RgBcC.mtLaws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:24:35.532906+00:00
-- url     : https://prove2.me/submissions/a43204fb-7115-41e4-98f1-76858f5af41f

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_ae.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ConjugateTransposeDerivatives_CfSandwich
import Theorems.hex_17.hex_7e.Thm_PositivityTheory_RgBcC_cf_apply
import Theorems.hex_54.hex_ab.Thm_PositivityTheory_RgBcC_cfPair
import Theorems.hex_af.hex_4c.Thm_PositivityTheory_RgBcC_cf_sandwich
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2d.hex_54.Thm_PositivityTheory_RgBcC_Cxa_hbM_eq
import Theorems.hex_9a.hex_82.Thm_PositivityTheory_RgBcC_Cxa_hb_herm
import Theorems.hex_f9.hex_26.Thm_PositivityTheory_RgBcC_Cxa_hb_ortho
import Theorems.hex_3b.hex_6c.Thm_PositivityTheory_RgBcC_Cxa_herm_sandwich
import Theorems.hex_26.hex_77.Thm_PositivityTheory_RgBcC_Cxa_trace_re_of_herm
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
namespace PositivityTheory.RgBcC.Cxa
end PositivityTheory.RgBcC.Cxa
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


section
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
open Cxa
private theorem cf_eq_trace_mul_hbM_of_isHermitian {n : ℕ} (H : Mat n) (hH : H.IsHermitian) (m : Md n) :
    cf n H m = (H * hbM m).trace := by
  rw [cf_apply]
  exact trace_re_of_herm hH (by rw [hbM_eq]; exact hb_herm _)
end PositivityTheory.RgBcC
end
end

set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
open Cxa
namespace PositivityTheory.RgBcC
theorem _root_.solution : MtLaws := by
  intro n
  have hM : ∀ r : Md n, (hbM r).IsHermitian := fun r => by rw [hbM_eq]; exact hb_herm _
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext p q
    show (cf n) (1 * hbM q * (1 : Mat n)ᴴ) p = (1 : Matrix (Md n) (Md n) ℂ) p q
    rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul, cf_eq_trace_mul_hbM_of_isHermitian _ (hM q), hbM_eq, hbM_eq,
      hb_ortho, Matrix.one_apply]
    by_cases h : p = q
    · subst h
      simp
    · have h' : finProdFinEquiv.symm q ≠ finProdFinEquiv.symm p := fun e => h (finProdFinEquiv.symm.injective e).symm
      rw [if_neg h', if_neg h]
  · intro x y
    ext p q
    rw [Matrix.mul_apply]
    show (cf n) (x * y * hbM q * (x * y)ᴴ) p = ∑ r, (cf n) (x * hbM r * xᴴ) p * (cf n) (y * hbM q * yᴴ) r
    have e : x * y * hbM q * (x * y)ᴴ = x * (y * hbM q * yᴴ) * xᴴ := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e, cf_sandwich x _ (herm_sandwich y _ (hM q)) p]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  · intro x H hH
    ext p
    simp only [Matrix.mulVec, dotProduct]
    rw [cf_sandwich x H hH p]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  · intro x H hH
    ext p
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hs : (xᴴ * H * x).IsHermitian := by
      have := herm_sandwich xᴴ H hH
      rwa [conjTranspose_conjTranspose] at this
    refine Eq.trans (cfPair n (x * hbM p * xᴴ) H (herm_sandwich _ _ (hM p)) hH) ?_
    rw [cf_eq_trace_mul_hbM_of_isHermitian _ hs p, Matrix.mul_assoc (x * hbM p), trace_mul_comm (x * hbM p)]
    simp only [Matrix.mul_assoc]
end PositivityTheory.RgBcC
