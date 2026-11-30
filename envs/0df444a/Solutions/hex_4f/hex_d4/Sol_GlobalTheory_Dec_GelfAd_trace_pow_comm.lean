-- Prove2me | solution 1 for GlobalTheory.Dec.GelfAd.trace_pow_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:52:10.842069+00:00
-- url     : https://prove2.me/submissions/6dd53223-bfa1-4e84-8e09-ba7f6a96ffb5

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_0e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceTransposePow
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantCommRightTranslation
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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


section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
namespace GlobalTheory.Dec.GelfAd
variable {n : ℕ}
private lemma conj_apply_lemma {A : Type} [Ring A] [Algebra ℂ A] (P Q : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) A) (a b : Fin n) :
    (P.map (algebraMap ℂ A) * X * Q.map (algebraMap ℂ A)) a b = ∑ c, ∑ d, (P a c * Q d b) • X c d := by
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Algebra.smul_def, map_mul, mul_assoc, ← Algebra.commutes (Q d b) (X c d), ← mul_assoc]
private lemma sum_diag_conj_eq_sum_diag {A : Type} [Ring A] [Algebra ℂ A] (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hQP : Q * P = 1) (X : Matrix (Fin n) (Fin n) A) :
    ∑ a, (P.map (algebraMap ℂ A) * X * Q.map (algebraMap ℂ A)) a a = ∑ a, X a a := by
  simp only [conj_apply_lemma]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have hd : ∀ d, ∑ a, P a c * Q d a = (1 : Matrix (Fin n) (Fin n) ℂ) d c := fun d => by
    rw [← hQP, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  simp [hd, Matrix.one_apply]
private lemma conj_pow_of_mul_eq_one' {A : Type} [Ring A] [Algebra ℂ A] (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hQP : Q * P = 1) (X : Matrix (Fin n) (Fin n) A) (m : ℕ) :
    (P.map (algebraMap ℂ A) * X * Q.map (algebraMap ℂ A)) ^ m =
      P.map (algebraMap ℂ A) * X ^ m * Q.map (algebraMap ℂ A) := by
  have hPQ : P * Q = 1 := mul_eq_one_comm.mp hQP
  have h1 : Q.map (algebraMap ℂ A) * P.map (algebraMap ℂ A) = 1 := by
    rw [← Matrix.map_mul, hQP]
    simp
  have h2 : P.map (algebraMap ℂ A) * Q.map (algebraMap ℂ A) = 1 := by
    rw [← Matrix.map_mul, hPQ]
    simp
  induction m with
  | zero => rw [pow_zero, pow_zero, mul_one, h2]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc (Q.map (algebraMap ℂ A)) (P.map (algebraMap ℂ A)), h1, one_mul]
private lemma pow_apply_mul_eq_mul_pow_apply {A : Type} [Ring A] (M N : Matrix (Fin n) (Fin n) A) (R : A)
    (h : ∀ a b, M a b * R = R * N a b) (m : ℕ) :
    ∀ a b, (M ^ m) a b * R = R * (N ^ m) a b := by
  induction m with
  | zero =>
    intro a b
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  | succ m ih =>
    intro a b
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_assoc, h c b, ← mul_assoc ((M ^ m) a c), ih a c, mul_assoc]
end GlobalTheory.Dec.GelfAd
end
end

set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.GelfAd
variable {n : ℕ}
namespace GlobalTheory.Dec.GelfAd
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] (E : Fin n → Fin n → A) (R : A)
    (P Q : Matrix (Fin n) (Fin n) ℂ) (hQP : Q * P = 1)
    (h : ∀ a b, E a b * R = R * ∑ c, ∑ d, (P a c * Q d b) • E c d) (m : ℕ) :
    (∑ c, (Matrix.of E ^ m) c c) * R = R * ∑ c, (Matrix.of E ^ m) c c := by
  have hN : ∀ a b, Matrix.of E a b * R =
      R * (P.map (algebraMap ℂ A) * Matrix.of E * Q.map (algebraMap ℂ A)) a b := by
    intro a b
    rw [conj_apply_lemma]
    exact h a b
  calc (∑ c, (Matrix.of E ^ m) c c) * R
      = ∑ c, R * ((P.map (algebraMap ℂ A) * Matrix.of E * Q.map (algebraMap ℂ A)) ^ m) c c := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => pow_apply_mul_eq_mul_pow_apply _ _ R hN m c c
    _ = R * ∑ c, (Matrix.of E ^ m) c c := by
        rw [← Finset.mul_sum, conj_pow_of_mul_eq_one' P Q hQP, sum_diag_conj_eq_sum_diag P Q hQP]
end GlobalTheory.Dec.GelfAd
