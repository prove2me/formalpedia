-- Prove2me | solution 1 for GlobalTheory.WindowIso.window_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:47:33.418344+00:00
-- url     : https://prove2.me/submissions/f749fd08-b1e2-4c31-9d08-ac91eeb6c54f

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ef.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrobeniusSemilinearEquationExistsUniqueStatement
import Definitions.hex_e1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoWindowsOfMatrixCongrModTau
import Theorems.hex_64.hex_5d.Thm_GlobalTheory_WindowIso_kron_mulVec
import Theorems.hex_a4.hex_b6.Thm_GlobalTheory_WindowIso_isNil_kron
import Theorems.hex_3e.hex_14.Thm_GlobalTheory_WindowIso_isNil_lift
import Theorems.hex_fb.hex_08.Thm_P2M_GlobalTheory_WindowIso_____a49d8576621b
import Theorems.hex_70.hex_fa.Thm_P2M_GlobalTheory_WindowIso_____d3fd8f096863
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_74.hex_6b.Thm_GlobalTheory_PDivGroup_resOne_succ
import Theorems.hex_67.hex_e1.Thm_GlobalTheory_PDivGroup_resOne_zero
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_d9.hex_cb.Thm_GlobalTheory_PDivGroup_rigLevel_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_10.hex_f0.Thm_GlobalTheory_PDiv_CocycleSum_mul_apply
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_PDiv_CocycleSum_val_tmul
import Theorems.hex_bf.hex_a9.Thm_GlobalTheory_PDiv_SemiBialgHom_levelRig_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_5c.hex_6b.Thm_GlobalTheory_T_ainf_frobenius_semilinear_equation_existsUnique
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.PDiv.CocycleSum.val_tmul
attribute [local simp] GlobalTheory.PDiv.SemiBialgHom.levelRig_mk
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.resOne_succ
attribute [local simp] GlobalTheory.PDivGroup.resOne_zero
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.rigLevel_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.WindowIso
namespace GlobalTheory.WindowIso
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ F : BFrame ε, ∀ (d k : ℕ) (U U' : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) F.B), IsUnit U → IsUnit U' → (∀ i j, F.τ ∣ U i j - U' i j) → IsNil F.θ F.σ (U * blk d k (p : F.B) 1) → ∃ X : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) F.B, (∀ i j, F.τ ∣ X i j - (1 : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) F.B) i j) ∧ X * (U' * blk d k (p : F.B) 1) = U * blk d k (p : F.B) 1 * X.map F.σ := by
  intro p _ C _ _ _ v O _ _ _ _ _ hv ε hε F d k U U' hU _ hUU' hnil
  classical
  haveI : Nontrivial O := ⟨⟨p, 1, fun h => (Fact.out : ¬IsUnit (p : O)) (h ▸ isUnit_one)⟩⟩
  haveI : IsLocalRing O := by
    refine IsLocalRing.of_nonunits_add fun x y hx hy => ?_
    rw [mem_nonunits_iff, hv.isUnit_iff_valuation_eq_one] at hx hy ⊢
    have hx' := lt_of_le_of_ne (hv.map_le_one x) hx
    have hy' := lt_of_le_of_ne (hv.map_le_one y) hy
    rw [map_add]
    exact ne_of_lt (lt_of_le_of_lt (v.map_add _ _) (max_lt hx' hy'))
  set P : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) F.B := blk d k (p : F.B) 1 with hP
  set Pd : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) F.B := blk d k 1 (p : F.B) with hPd
  have hPP : Pd * P = (p : F.B) • 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [hP, hPd, blk, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  have hUi : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U ((Matrix.isUnit_iff_isUnit_det U).1 hU)
  choose E hE using hUU'
  set M := U * P with hM
  set N := Pd * U⁻¹ with hN
  set c := Matrix.of E * U⁻¹ with hc
  set K := kron M N with hK
  set I : Ideal F.B := Ideal.span {F.τ} with hI
  have hσI : ∀ x ∈ I, F.σ x ∈ I := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul, σ_τ F]
    exact Ideal.mem_span_singleton'.2 ⟨F.σ y * p, by ring⟩
  have hθI : ∀ x ∈ I, F.θ x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul, θ_τ F hε, mul_zero]
  have hτI : ∀ x ∈ I, F.τ * x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    linear_combination y * F.τ_sq
  choose g h hg using F.gen
  have hgI : ∀ b, b - F.a (g b) ∈ I := fun b => by
    rw [show b - F.a (g b) = F.a (h b) * F.τ by linear_combination hg b]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  set KA : Matrix (_ × _) (_ × _) (Ainf p O) := Matrix.of fun x y => g (K x y) with hKA
  have hnilA : IsNil (WittVector.fontaineTheta O p) (WittVector.frobenius : Ainf p O →+* Ainf p O) KA :=
    isNil_lift F.θ F.σ _ _ F.a I F.θ_a F.σ_a hθI hσI K KA (fun i j => hgI _)
      (isNil_kron F.θ F.σ M N hnil)
  obtain ⟨vA, hvA⟩ := (GlobalTheory.T.ainf_frobenius_semilinear_equation_existsUnique p C v O hv ε hε _ KA hnilA).1 (fun y => g (c y.1 y.2))
  set Z : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) F.B := Matrix.of fun j m => F.a (vA (j, m)) with hZ
  have hΔ : ∀ i l, (Z - M * Z.map F.σ * N - c) i l ∈ I := by
    intro i l
    have h1 := congrArg F.a (hvA (i, l))
    have h2 : F.a ((KA.mulVec fun j => WittVector.frobenius (vA j)) (i, l)) =
        (KA.map F.a).mulVec (fun j => F.σ (F.a (vA j))) (i, l) := by
      simp [Matrix.mulVec, dotProduct, map_sum, map_mul, F.σ_a]
    have h3 : (M * Z.map F.σ * N) i l = K.mulVec (fun y => F.σ (F.a (vA y))) (i, l) :=
      (kron_mulVec F.σ M N Z (i, l)).symm
    rw [map_sub, h2] at h1
    have e : (Z - M * Z.map F.σ * N - c) i l =
        (F.a (vA (i, l)) - (KA.map F.a).mulVec (fun j => F.σ (F.a (vA j))) (i, l) - F.a (g (c i l)))
          - (K - KA.map F.a).mulVec (fun j => F.σ (F.a (vA j))) (i, l) + (F.a (g (c i l)) - c i l) := by
      rw [Matrix.sub_apply, Matrix.sub_apply, h3, Matrix.sub_mulVec, Pi.sub_apply]
      simp only [hZ, Matrix.of_apply]
      ring
    rw [e, h1, sub_self, zero_sub]
    refine I.add_mem (I.neg_mem ?_) ?_
    · simp only [Matrix.mulVec, dotProduct]
      exact Ideal.sum_mem _ fun y _ => I.mul_mem_right _ (by simpa [hKA] using hgI (K (i, l) y))
    · have := I.neg_mem (hgI (c i l))
      rwa [neg_sub] at this
  set R := Z * (U * P) - (p : F.B) • (M * Z.map F.σ) - Matrix.of E * P with hR
  have hDR : (Z - M * Z.map F.σ * N - c) * (U * P) = R := by
    have hN' : N * (U * P) = (p : F.B) • 1 := by
      rw [hN, Matrix.mul_assoc, ← Matrix.mul_assoc U⁻¹ U P, hUi, Matrix.one_mul, hPP]
    have hc' : c * (U * P) = Matrix.of E * P := by
      rw [hc, Matrix.mul_assoc, ← Matrix.mul_assoc U⁻¹ U P, hUi, Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc (M * Z.map F.σ), hN', hc', Matrix.mul_smul,
      Matrix.mul_one]
  have hR0 : F.τ • R = 0 := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, ← hDR]
    apply hτI
    rw [Matrix.mul_apply]
    exact Ideal.sum_mem _ fun m _ => I.mul_mem_right _ (hΔ i m)
  refine ⟨1 + F.τ • Z, fun i j => ⟨Z i j, by simp⟩, ?_⟩
  have hU' : U' = U - F.τ • Matrix.of E := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    linear_combination -(hE i j)
  have hXσ : (1 + F.τ • Z).map F.σ = 1 + ((p : F.B) * F.τ) • Z.map F.σ := by
    ext i j
    simp [Matrix.one_apply, apply_ite F.σ, σ_τ F]
  rw [hU', hXσ, ← sub_eq_zero]
  have e : (1 + F.τ • Z) * ((U - F.τ • Matrix.of E) * P) - U * P * (1 + ((p : F.B) * F.τ) • Z.map F.σ) =
      F.τ • R - (F.τ * F.τ) • (Z * (Matrix.of E * P)) := by
    simp only [hR, hM, mul_add, add_mul, mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, smul_sub, smul_smul]
    module
  rw [e, hR0, F.τ_sq, zero_smul, sub_zero]
end GlobalTheory.WindowIso
