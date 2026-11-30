-- Prove2me | solution 1 for UpperTheory.TP.RP.exists_act1_equivariant_nablaSq_map_hitting_joint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:24:32.705126+00:00
-- url     : https://prove2.me/submissions/22a25c0f-36af-4234-8916-4b391c25c864

import Definitions.hex_ba.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_RightSub
import Definitions.hex_57.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_ExistsAct1EquivariantNablaSqMapHittingJoint
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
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


section
open MvPolynomial Formalism.BasicNotions UpperTheory.TP.RP
namespace UpperTheory.TP.RP
private theorem sAlg_rowAct {n d : ℕ} (h : n ≤ d) (g : Matrix (Fin n) (Fin n) ℂ)
    (f : MvPolynomial (Fin n × Fin n) ℂ) :
    sAlg h (Formalism.GradedWeylDivisibility.rowAct ℂ (n := n) g.transpose f) = leftSub g (sAlg h f) := by
  have key : (sAlg h).comp (Formalism.GradedWeylDivisibility.rowAct ℂ (n := n) g.transpose) = (leftSub g).comp (sAlg h) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp [sAlg, Formalism.GradedWeylDivisibility.rowAct, leftSub, xv, Matrix.transpose_apply, map_sum, aeval_X, MvPolynomial.algebraMap_eq]
  exact congrArg (fun φ => φ f) key
private theorem rowAct_lp {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) :
    Formalism.GradedWeylDivisibility.rowAct ℂ (n := n) g.transpose (Formalism.GradedWeylDivisibility.lpMinor ℂ n le_rfl le_rfl) =
      C g.det * Formalism.GradedWeylDivisibility.lpMinor ℂ n le_rfl le_rfl := by
  unfold Formalism.GradedWeylDivisibility.lpMinor
  rw [AlgHom.map_det]
  have hM : (Formalism.GradedWeylDivisibility.rowAct ℂ (n := n) g.transpose).mapMatrix
      (Matrix.of fun p q : Fin n => (X (Fin.castLE le_rfl p, Fin.castLE le_rfl q) : MvPolynomial (Fin n × Fin n) ℂ)) =
      (g.map C).transpose * Matrix.of fun p q : Fin n => (X (Fin.castLE le_rfl p, Fin.castLE le_rfl q) : MvPolynomial (Fin n × Fin n) ℂ) := by
    ext p q
    simp [Formalism.GradedWeylDivisibility.rowAct, Matrix.mul_apply, aeval_X, Matrix.transpose_apply, MvPolynomial.algebraMap_eq]
  rw [hM, Matrix.det_mul, Matrix.det_transpose]
  congr 1
  exact (RingHom.map_det (C : ℂ →+* MvPolynomial (Fin n × Fin n) ℂ) g).symm
private theorem sAlg_lp {n d : ℕ} (h : n ≤ d) (k : ℕ) (hk : k ≤ n) :
    sAlg h (Formalism.GradedWeylDivisibility.lpMinor ℂ k hk hk) = ofTall (Formalism.GradedWeylDivisibility.lpMinor ℂ k (hk.trans h) hk) := by
  unfold Formalism.GradedWeylDivisibility.lpMinor
  rw [AlgHom.map_det, AlgHom.map_det, ← Matrix.det_transpose]
  congr 1
  ext p q
  simp [sAlg, ofTall, xv, aeval_X, rename_X, Matrix.transpose_apply, Fin.castLE_castLE]
private theorem key_succ {m d : ℕ} (h : m + 1 ≤ d) (ν μ : Fin (m + 1) → ℕ) (t : ℕ)
    (hν : ∀ k, μ k = ν k + t) (hl : ν (Fin.last m) = 0) :
    sAlg h (Formalism.GradedWeylDivisibility.hw ℂ le_rfl ν) * sAlg h (Formalism.GradedWeylDivisibility.lpMinor ℂ (m + 1) le_rfl le_rfl) ^ t = joint h μ := by
  have h1 : ∀ ρ : Fin (m + 1) → ℕ, sAlg h (Formalism.GradedWeylDivisibility.hw ℂ le_rfl ρ) = ofTall (Formalism.GradedWeylDivisibility.hw ℂ h ρ) := by
    intro ρ
    simp only [Formalism.GradedWeylDivisibility.hw, map_prod, map_pow]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [sAlg_lp]
  rw [h1, sAlg_lp, ← map_pow, ← map_mul]
  unfold joint
  congr 1
  simp only [Formalism.GradedWeylDivisibility.hw]
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  have e1 : ∀ i : Fin m, μ (Fin.castSucc i) - Formalism.GradedWeylDivisibility.nuNext μ (Fin.castSucc i) =
      ν (Fin.castSucc i) - Formalism.GradedWeylDivisibility.nuNext ν (Fin.castSucc i) := by
    intro i
    have hi : (Fin.castSucc i : ℕ) + 1 < m + 1 := by simp
    simp only [Formalism.GradedWeylDivisibility.nuNext, dif_pos hi, hν]
    omega
  have e2 : Formalism.GradedWeylDivisibility.nuNext μ (Fin.last m) = 0 := by simp [Formalism.GradedWeylDivisibility.nuNext]
  have e3 : Formalism.GradedWeylDivisibility.nuNext ν (Fin.last m) = 0 := by simp [Formalism.GradedWeylDivisibility.nuNext]
  simp only [e1, e2, e3, hl, Nat.sub_zero, pow_zero, mul_one]
  rw [hν, hl, zero_add]
  simp
private theorem main_gen {n d : ℕ} (h : n ≤ d) (lam : DomWeight n) (c : ℤ) (μ : Fin n → ℕ) (t : ℕ)
    (ht : ∀ g : GL (Fin n) ℂ, detPow ℂ n g lam.detShift = detPow ℂ n g c * g.1.det ^ t)
    (hj : sAlg h (Formalism.GradedWeylDivisibility.hw ℂ le_rfl lam.natW) * sAlg h (Formalism.GradedWeylDivisibility.lpMinor ℂ n le_rfl le_rfl) ^ t = joint h μ) :
    ∃ i : nablaSq ℂ n lam →ₗ[ℂ] PP n d, (∀ g x, i (GlobalTheory.Branching.sqRep ℂ n lam g x) = act1 c g (i x)) ∧ ∃ x₀, i x₀ = joint h μ := by
  set s := sAlg h (Formalism.GradedWeylDivisibility.lpMinor ℂ n le_rfl le_rfl) with hs
  refine ⟨((LinearMap.mulRight ℂ (s ^ t)).comp (sAlg h).toLinearMap).comp (nablaSq ℂ n lam).subtype, ?_, ?_⟩
  · intro g x
    have hx : ((GlobalTheory.Branching.sqRep ℂ n lam g x : nablaSq ℂ n lam) : MvPolynomial (Fin n × Fin n) ℂ) =
        detPow ℂ n g lam.detShift • Formalism.GradedWeylDivisibility.rowAct ℂ (n := n) (g : Matrix (Fin n) (Fin n) ℂ).transpose x := rfl
    have hsg : leftSub (g : Matrix (Fin n) (Fin n) ℂ) s = C (g : Matrix (Fin n) (Fin n) ℂ).det * s := by
      rw [hs, ← sAlg_rowAct, rowAct_lp, map_mul]
      simp [sAlg, MvPolynomial.algebraMap_eq]
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.mulRight_apply,
      AlgHom.toLinearMap_apply, hx, act1, LinearMap.smul_apply]
    rw [map_smul, sAlg_rowAct, ht g, map_mul, map_pow, hsg]
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_pow]
    ring
  · have hanti : Antitone lam.natW := by
      intro a b hab
      have := lam.anti hab
      unfold DomWeight.natW
      exact Int.toNat_le_toNat (by omega)
    refine ⟨⟨Formalism.GradedWeylDivisibility.hw ℂ le_rfl lam.natW, Formalism.GradedWeylDivisibility.hwMem ℂ n n le_rfl _ hanti⟩, ?_⟩
    simpa using hj
end UpperTheory.TP.RP
end

set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions UpperTheory.TP.RP
namespace UpperTheory.TP.RP
theorem _root_.solution :
    ∀ {n d : ℕ} (h : n ≤ d) (lam : DomWeight n) (c : ℤ) (μ : Fin n → ℕ), (∀ k, (μ k : ℤ) + c = lam.w k) →
      ∃ i : nablaSq ℂ n lam →ₗ[ℂ] PP n d, (∀ g x, i (GlobalTheory.Branching.sqRep ℂ n lam g x) = act1 c g (i x)) ∧ ∃ x₀, i x₀ = joint h μ := by
  intro n d h lam c μ hμ
  cases n with
  | zero =>
    refine main_gen h lam c μ 0 ?_ ?_
    · intro g
      have hg : Matrix.GeneralLinearGroup.det g = 1 := Units.ext (by simp [Matrix.det_isEmpty])
      simp [detPow, DomWeight.detShift, hg]
    · simp [Formalism.GradedWeylDivisibility.hw, joint]
  | succ m =>
    have hd : lam.detShift = lam.w (Fin.last m) := by
      unfold DomWeight.detShift
      rw [dif_pos (by omega)]
      congr 1
    have hk : ∀ k, ((lam.natW k : ℕ) : ℤ) = (μ k : ℤ) - μ (Fin.last m) := by
      intro k
      have hle := lam.anti (Fin.le_last k)
      rw [← hμ k, ← hμ (Fin.last m)] at hle
      unfold DomWeight.natW
      rw [hd, ← hμ k, ← hμ (Fin.last m), Int.toNat_of_nonneg (by omega)]
      ring
    refine main_gen h lam c μ (μ (Fin.last m)) ?_ ?_
    · intro g
      have hs : lam.detShift = c + ((μ (Fin.last m) : ℕ) : ℤ) := by
        rw [hd, ← hμ (Fin.last m)]
        ring
      simp only [detPow, hs, zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val,
        Matrix.GeneralLinearGroup.val_det_apply]
    · apply key_succ h
      · intro k
        have := hk k
        omega
      · have := hk (Fin.last m)
        omega
end UpperTheory.TP.RP
