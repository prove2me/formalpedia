-- Prove2me | solution 1 for GlobalTheory.ResSel.AltSpan.symm_of_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:47:38.209679+00:00
-- url     : https://prove2.me/submissions/7fdf6ab1-9c9c-4716-abf5-6d2dd9bc3a85

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanTwoOfGaloisHypothesis
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open Matrix
open GlobalTheory GlobalTheory.ResSel GlobalTheory.ResSel.AltSpan
variable {G K : Type} [Group G] [Field K] {r : ℕ} (T : G →* Matrix (Fin r) (Fin r) K)
namespace GlobalTheory.ResSel.AltSpan
theorem _root_.solution (hr : Odd r) (ε : G → K) (hspan : Submodule.span K (Set.range T) = ⊤) (σ : G → G)
    (hσ : ∀ g, σ (σ g) = g) (hεσ : ∀ g, ε (σ g) = ε g) (A : Matrix (Fin r) (Fin r) K) (hA : IsUnit A)
    (hAT : ∀ g, (T (σ g))ᵀ * A * T g = ε g • A) :
    Aᵀ = A := by
  obtain ⟨U, rfl⟩ := hA
  have hAT' : ∀ g, (T (σ g))ᵀ * (U : Matrix (Fin r) (Fin r) K)ᵀ * T g = ε g • (U : Matrix (Fin r) (Fin r) K)ᵀ := fun g => by
    have := congrArg transpose (hAT (σ g))
    rw [hσ, hεσ, transpose_mul, transpose_mul, transpose_transpose, ← mul_assoc, transpose_smul] at this
    exact this
  have hcomm : ∀ g, Commute (T g) ((↑U⁻¹ : Matrix (Fin r) (Fin r) K) * (U : Matrix (Fin r) (Fin r) K)ᵀ) := fun g => by
    have hi : (T (σ g)⁻¹)ᵀ * (T (σ g))ᵀ = 1 := by
      rw [← transpose_mul, ← map_mul, mul_inv_cancel, map_one, transpose_one]
    have a1 : (U : Matrix (Fin r) (Fin r) K) * T g = (ε g • (T (σ g)⁻¹)ᵀ) * U := by
      rw [Matrix.smul_mul, ← Matrix.mul_smul, ← hAT g, mul_assoc (T (σ g))ᵀ, ← mul_assoc (T (σ g)⁻¹)ᵀ, hi, one_mul]
    have a2 : (U : Matrix (Fin r) (Fin r) K)ᵀ * T g = (ε g • (T (σ g)⁻¹)ᵀ) * (U : Matrix (Fin r) (Fin r) K)ᵀ := by
      rw [Matrix.smul_mul, ← Matrix.mul_smul, ← hAT' g, mul_assoc (T (σ g))ᵀ, ← mul_assoc (T (σ g)⁻¹)ᵀ, hi, one_mul]
    have a3 : T g * (↑U⁻¹ : Matrix (Fin r) (Fin r) K) = (↑U⁻¹ : Matrix (Fin r) (Fin r) K) * (ε g • (T (σ g)⁻¹)ᵀ) := by
      rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, ← a1, Units.inv_mul_cancel_left]
    show _ * _ = _ * _
    rw [← mul_assoc, a3, mul_assoc, ← a2, mul_assoc]
  have hall : ∀ M : Matrix (Fin r) (Fin r) K,
      Commute M ((↑U⁻¹ : Matrix (Fin r) (Fin r) K) * (U : Matrix (Fin r) (Fin r) K)ᵀ) := fun M => by
    have hM : M ∈ Submodule.span K (Set.range T) := hspan ▸ Submodule.mem_top
    induction hM using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact hcomm g
    | zero => exact Commute.zero_left _
    | add x y _ _ hx hy => exact hx.add_left hy
    | smul a x _ hx => exact hx.smul_left a
  obtain ⟨e, he⟩ := Matrix.mem_range_scalar_of_commute_single (fun a b _ => hall (single a b 1))
  have e1 : (U : Matrix (Fin r) (Fin r) K)ᵀ = e • (U : Matrix (Fin r) (Fin r) K) := by
    have := congrArg (fun M => (U : Matrix (Fin r) (Fin r) K) * M) he
    simp only [Units.mul_inv_cancel_left] at this
    rw [← this, scalar_apply, ← smul_eq_mul_diagonal]
  have e2 : (U : Matrix (Fin r) (Fin r) K) = (e * e) • (U : Matrix (Fin r) (Fin r) K) := by
    have := congrArg transpose e1
    rw [transpose_transpose, transpose_smul, e1, smul_smul] at this
    exact this
  have hdet : (U : Matrix (Fin r) (Fin r) K).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 U.isUnit).ne_zero
  have e3 : e ^ r = 1 := by
    have := congrArg det e1
    rw [det_transpose, det_smul, Fintype.card_fin] at this
    exact (mul_eq_right₀ hdet).1 this.symm
  have e5 : e * e = 1 := by
    have h0 : (U : Matrix (Fin r) (Fin r) K) ≠ 0 := fun h => hdet (by
      have : Nonempty (Fin r) := ⟨⟨0, hr.pos⟩⟩
      rw [h, det_zero])
    have : (e * e - 1) • (U : Matrix (Fin r) (Fin r) K) = 0 := by rw [sub_smul, one_smul, ← e2, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right h0)
  have e6 : e = 1 := by
    obtain ⟨k, rfl⟩ := hr
    rw [pow_succ, pow_mul, sq, e5, one_pow, one_mul] at e3
    exact e3
  rw [e1, e6, one_smul]
end GlobalTheory.ResSel.AltSpan
