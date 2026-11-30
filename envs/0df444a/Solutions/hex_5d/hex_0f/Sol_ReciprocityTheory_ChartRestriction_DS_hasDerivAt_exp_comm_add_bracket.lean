-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.hasDerivAt_exp_comm_add_bracket
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:17:47.171453+00:00
-- url     : https://prove2.me/submissions/8efe7d07-1414-4488-904a-e5c5e9e9add6

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_ab.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HasDerivAtMexpCommAddBracket
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (A V X : R) (h : Commute A V) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (A + s • (V + (X * A - A * X))))
      (NormedSpace.exp A * V + (X * NormedSpace.exp A - NormedSpace.exp A * X)) 0 := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  have hdiff : DifferentiableAt ℝ NormedSpace.exp A :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) A).differentiableAt
  have hchain : ∀ B : R, HasDerivAt (fun s : ℝ => NormedSpace.exp (A + s • B))
      (fderiv ℝ NormedSpace.exp A B) 0 := by
    intro B
    have hl : HasDerivAt (fun s : ℝ => A + s • B) B 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const B).const_add A
    exact hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hV : fderiv ℝ NormedSpace.exp A V = NormedSpace.exp A * V := by
    have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (A + s • V)) (NormedSpace.exp A * V) 0 := by
      have h3 : (fun s : ℝ => NormedSpace.exp (A + s • V)) =
          fun s => NormedSpace.exp A * NormedSpace.exp (s • V) := by
        funext s
        exact NormedSpace.exp_add_of_commute (h.smul_right s)
      rw [h3]
      have h4 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) V (0 : ℝ)).const_mul (NormedSpace.exp A)
      simpa using h4
    exact (hchain V).unique h2
  have hinv : ∀ s : ℝ, NormedSpace.exp (s • X) * NormedSpace.exp (s • (-X)) = 1 ∧
      NormedSpace.exp (s • (-X)) * NormedSpace.exp (s • X) = 1 := by
    intro s
    constructor
    · rw [smul_neg, ← NormedSpace.exp_add_of_commute ((Commute.refl (s • X)).neg_right),
        add_neg_cancel, NormedSpace.exp_zero]
    · rw [smul_neg, ← NormedSpace.exp_add_of_commute ((Commute.refl (s • X)).neg_left),
        neg_add_cancel, NormedSpace.exp_zero]
  have hFG : (fun s : ℝ => NormedSpace.exp (NormedSpace.exp (s • X) * A * NormedSpace.exp (s • (-X)))) =
      fun s => NormedSpace.exp (s • X) * NormedSpace.exp A * NormedSpace.exp (s • (-X)) := by
    funext s
    exact NormedSpace.exp_units_conj
      ⟨NormedSpace.exp (s • X), NormedSpace.exp (s • (-X)), (hinv s).1, (hinv s).2⟩ A
  have hd1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have hd2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hd1 hd2
  have hc : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) * A * NormedSpace.exp (s • (-X)))
      (X * A - A * X) 0 := by
    have := (hd1.mul_const A).mul hd2
    refine this.congr_deriv ?_
    simp [sub_eq_add_neg]
  have hF : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) * NormedSpace.exp A * NormedSpace.exp (s • (-X)))
      (X * NormedSpace.exp A - NormedSpace.exp A * X) 0 := by
    have := (hd1.mul_const (NormedSpace.exp A)).mul hd2
    refine this.congr_deriv ?_
    simp [sub_eq_add_neg]
  have hG : HasDerivAt (fun s : ℝ => NormedSpace.exp (NormedSpace.exp (s • X) * A * NormedSpace.exp (s • (-X))))
      (fderiv ℝ NormedSpace.exp A (X * A - A * X)) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
  rw [hFG] at hG
  have hB : fderiv ℝ NormedSpace.exp A (X * A - A * X) = X * NormedSpace.exp A - NormedSpace.exp A * X :=
    hG.unique hF
  have key := hchain (V + (X * A - A * X))
  rw [map_add, hV, hB] at key
  exact key
end ReciprocityTheory.ChartRestriction.DS
