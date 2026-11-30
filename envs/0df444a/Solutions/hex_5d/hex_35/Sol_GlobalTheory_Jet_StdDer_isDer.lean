-- Prove2me | solution 1 for GlobalTheory.Jet.StdDer.isDer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:07:29.661848+00:00
-- url     : https://prove2.me/submissions/a4b339fb-9f78-4737-b2e5-aba6cecc0282

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_39.hex_20.Def_Formalism_RealPlaceAnalysis_StatementU
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Theorems.hex_bb.hex_96.Thm_GlobalTheory_Jet_StdDer_act_coe
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_61.Thm_GlobalTheory_Dec_stdRep_apply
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Jet
open GlobalTheory.Jet.StdDer
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.Jet.StdDer
theorem _root_.solution (n : ℕ) :
    IsDer (allPos n) stdRep ⊤ (fun a b => act (Matrix.single a b 1)) := by
  have hmul : ∀ x y : Matrix (Fin n) (Fin n) ℂ, act x * act y = act (x * y) := by
    intro x y
    ext w : 1
    apply Subtype.ext
    simp [act_coe, stdRep, map_mul]
  have hsub : ∀ x y : Matrix (Fin n) (Fin n) ℂ, act x - act y = act (x - y) := by
    intro x y
    ext w : 1
    apply Subtype.ext
    simp [act_coe, stdRep, map_sub]
  have hzero : act (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    ext w : 1
    apply Subtype.ext
    simp [act_coe, stdRep]
  unfold IsDer
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d
    have key : Matrix.single a b (1 : ℂ) * Matrix.single c d 1 - Matrix.single c d 1 * Matrix.single a b 1 =
        (if b = c then Matrix.single a d 1 else 0) - (if d = a then Matrix.single c b 1 else 0) := by
      by_cases hbc : b = c <;> by_cases hda : d = a
      · subst hbc hda
        simp
      · subst hbc
        simp [hda]
      · subst hda
        simp [hbc]
      · simp [hbc, hda]
    rw [hmul, hmul, hsub, key, ← hsub]
    split_ifs <;> simp [hzero]
  · intro a b x y
    have hs : sgn (allPos n) a b = 1 := by simp [sgn, allPos]
    have hadj : ContinuousLinearMap.adjoint (stdRep (Matrix.single a b (1 : ℂ))) = stdRep (Matrix.single b a 1) := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      simp [stdRep, ← map_star, Matrix.star_eq_conjTranspose]
    rw [hs, Submodule.coe_inner, Submodule.coe_inner, act_coe, act_coe, ← hadj,
      ContinuousLinearMap.adjoint_inner_right]
    simp
  · intro X _ w
    have hX : X = ∑ a, ∑ b, X a b • Matrix.single a b (1 : ℂ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single X]
      simp [Matrix.smul_single]
    have hsum : ((∑ a, ∑ b, X a b • act (Matrix.single a b (1 : ℂ)) w : (⊤ : Submodule ℂ _)) :
        EuclideanSpace ℂ (Fin n)) = stdRep X w := by
      rw [Submodule.coe_sum]
      conv_rhs => rw [hX, stdRep, map_sum, _root_.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Submodule.coe_sum, map_sum, _root_.sum_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Submodule.coe_smul, act_coe, map_smul, _root_.smul_apply, stdRep]
    have hfun : (fun t : ℝ => stdRep (NormedSpace.exp ((t : ℂ) • X)) (w : EuclideanSpace ℂ (Fin n))) =
        fun t : ℝ => NormedSpace.exp ((t : ℂ) • stdRep X) (w : EuclideanSpace ℂ (Fin n)) := by
      funext t
      simp only [stdRep]
      have key : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • X)) =
          NormedSpace.exp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) ((t : ℂ) • X)) := by
        rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
        exact ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv.map_tsum).trans
          (tsum_congr fun k => by
            change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) _ = _
            rw [map_smul, map_pow])
      rw [key, map_smul]
    have h1 : HasDerivAt (fun u : ℂ => NormedSpace.exp (u • stdRep X))
        (NormedSpace.exp ((0 : ℂ) • stdRep X) * stdRep X) 0 := hasDerivAt_exp_smul_const _ _
    have h2 : HasDerivAt (fun u : ℂ => NormedSpace.exp (u • stdRep X) (w : EuclideanSpace ℂ (Fin n)))
        (stdRep X w) ((0 : ℝ) : ℂ) := by
      simpa using h1.clm_apply (hasDerivAt_const (0 : ℂ) (w : EuclideanSpace ℂ (Fin n)))
    have h3 := h2.scomp (0 : ℝ) Complex.ofRealCLM.hasDerivAt
    simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at h3
    rw [hsum, hfun]
    exact h3
  · intro v y g₀ _
    refine ⟨Set.univ, fun g => ⟪y, stdRep g (v : EuclideanSpace ℂ (Fin n))⟫_ℂ, isOpen_univ, Set.mem_univ _, ?_,
      fun _ _ _ => rfl⟩
    have hF : (fun g : Matrix (Fin n) (Fin n) ℂ => ⟪y, stdRep g (v : EuclideanSpace ℂ (Fin n))⟫_ℂ) =
        fun g => ∑ i, (starRingEnd ℂ) (y i) * ∑ j, g i j * (v : EuclideanSpace ℂ (Fin n)) j := by
      funext g
      simp [PiLp.inner_apply, stdRep_apply, mul_comm]
    rw [hF]
    apply ContDiff.contDiffOn
    exact ContDiff.sum fun i _ => contDiff_const.mul
      (ContDiff.sum fun j _ => (contDiff_apply_apply ℝ ℂ i j).mul contDiff_const)
end GlobalTheory.Jet.StdDer
