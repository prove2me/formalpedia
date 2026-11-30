-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RCalc.trPw_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:23:29.413083+00:00
-- url     : https://prove2.me/submissions/4e895150-b633-475c-85ba-bc8ea9b7e559

import Mathlib
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_d3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
import Theorems.hex_41.hex_3c.Thm_GlobalTheory_CompanionTheory_RCalc_Pw_eq_pow
import Theorems.hex_34.hex_63.Thm_GlobalTheory_CompanionTheory_RCalc_TX_expand
import Theorems.hex_61.hex_55.Thm_GlobalTheory_CompanionTheory_RCalc_pow_conj
import Theorems.hex_4c.hex_60.Thm_GlobalTheory_CompanionTheory_RCalc_trace_conj
import Theorems.hex_64.hex_e7.Thm_GlobalTheory_CompanionTheory_RCalc_conj_single_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_CompanionTheory_RCalc_mulL_apply
import Theorems.hex_5f.hex_2a.Thm_GlobalTheory_CompanionTheory_RCalc_mulR_apply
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
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulL_apply
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulR_apply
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
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {A : Type*} [Ring A] [Algebra ℂ A] {D : Mat n →+ A}
namespace GlobalTheory.CompanionTheory.RCalc
theorem _root_.solution (hs : ∀ (r : ℝ) X, D ((r : ℂ) • X) = (r : ℂ) • D X) (s : Bool) (m : ℕ) {ρ : A} {y x : Mat n}
    (hyx : y * x = 1) (hρ : ∀ X, D X * ρ = ρ * D (y * X * x)) :
    (∑ c, Pw (Tc D s) m c c) * ρ = ρ * ∑ c, Pw (Tc D s) m c c := by
  have hxy : x * y = 1 := mul_eq_one_comm.mp hyx
  have hT : ∀ X, TX D s X * ρ = ρ * TX D s (y * X * x) := by
    intro X
    have e : y * (Complex.I • X) * x = Complex.I • (y * X * x) := by simp [Matrix.mul_smul, Matrix.smul_mul]
    simp only [TX, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hρ, e]
  set S₀ : Matrix (Fin n) (Fin n) ℂ := ((cs s).mapMatrix y)ᵀ with hS₀
  set S₁ : Matrix (Fin n) (Fin n) ℂ := ((cs s).mapMatrix x)ᵀ with hS₁
  have h10 : S₁ * S₀ = 1 := by
    rw [hS₀, hS₁, ← Matrix.transpose_mul, ← map_mul, hyx]; simp
  have h01 : S₀ * S₁ = 1 := by
    rw [hS₀, hS₁, ← Matrix.transpose_mul, ← map_mul, hxy]; simp
  set S := S₀.map (algebraMap ℂ A) with hS
  set S' := S₁.map (algebraMap ℂ A) with hS'
  have g10 : S' * S = 1 := by
    have := congrArg (algebraMap ℂ A).mapMatrix h10
    simpa [map_mul] using this
  have g01 : S * S' = 1 := by
    have := congrArg (algebraMap ℂ A).mapMatrix h01
    simpa [map_mul] using this
  set r : Matrix (Fin n) (Fin n) A := Matrix.diagonal fun _ => ρ with hr
  have hmain : Matrix.of (Tc D s) * r = r * (S * Matrix.of (Tc D s) * S') := by
    ext a b
    rw [hr, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.of_apply]
    rw [Tc, hT, TX_expand hs]
    congr 1
    simp only [conj_single_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul, hS, hS', Matrix.map_apply, Matrix.of_apply, hS₀, hS₁,
      Matrix.transpose_apply, RingHom.mapMatrix_apply, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    symm
    rw [mul_assoc, ← Algebra.commutes, ← mul_assoc, ← map_mul, ← Algebra.smul_def]
  have hp := pow_conj hmain g10 g01 m
  have ht := trace_conj S₀ S₁ h10 (Matrix.of (Tc D s) ^ m)
  calc (∑ c, Pw (Tc D s) m c c) * ρ = ∑ a, ((Matrix.of (Tc D s)) ^ m * r) a a := by
        simp [Finset.sum_mul, hr, Matrix.mul_diagonal, Pw_eq_pow]
    _ = ∑ a, (r * (S * Matrix.of (Tc D s) ^ m * S')) a a := by rw [hp]
    _ = ρ * ∑ a, (S * Matrix.of (Tc D s) ^ m * S') a a := by
        simp [Finset.mul_sum, hr, Matrix.diagonal_mul]
    _ = ρ * ∑ c, Pw (Tc D s) m c c := by rw [ht]; simp [Pw_eq_pow]
end GlobalTheory.CompanionTheory.RCalc
