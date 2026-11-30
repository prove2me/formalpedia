-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_arch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:52:37.17312+00:00
-- url     : https://prove2.me/submissions/23b8c18b-0d02-4df5-a710-e975a54c033f

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_80.hex_ee.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_hadamard2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Module
variable {E : Type} [Field E] [StarRing E]
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (τ : E →+* ℂ) (hτ : ∀ x : E, τ (star x) = starRingEnd ℂ (τ x)) {e : ℕ}
    (a c : Fin e → E) (ra rc : Fin e → ℝ) (ha : ∀ i, τ (a i) = (ra i : ℂ)) (hc : ∀ i, τ (c i) = (rc i : ℂ))
    (pa : ∀ i, 0 < ra i) (pc : ∀ i, 0 < rc i) (B : Matrix (Fin e) (Fin e) E)
    (hb : ∀ (x : Fin e → E) (j : Fin e), ‖τ (∑ i, star (x i) * B i j)‖ ≤
      2 * Real.sqrt (∑ i, ‖τ (x i)‖ ^ 2 * ra i) * Real.sqrt (rc j)) :
    ‖τ B.det‖ ^ 2 ≤ 4 ^ e * (∏ i, ra i) * ∏ j, rc j := by

  have hcol : ∀ j, ∑ i, ‖τ (B i j)‖ ^ 2 / ra i ≤ 4 * rc j := by
    intro j
    have ha0 : ∀ i, a i ≠ 0 := by
      intro i h0
      have := ha i
      rw [h0, map_zero] at this
      have h1 : (ra i : ℂ) ≠ 0 := by exact_mod_cast (pa i).ne'
      exact h1 this.symm
    have h := hb (fun i => B i j / a i) j
    set σ : ℝ := ∑ i, ‖τ (B i j)‖ ^ 2 / ra i with hσ
    have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun i _ => div_nonneg (by positivity) (pa i).le
    have e1 : τ (∑ i, star (B i j / a i) * B i j) = (σ : ℂ) := by
      rw [map_sum, hσ]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, hτ, map_div₀, ha, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
        mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    have e2 : ∑ i, ‖τ (B i j / a i)‖ ^ 2 * ra i = σ := by
      rw [hσ]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_div₀, ha, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pa i)]
      have := (pa i).ne'
      field_simp
    rw [e1, e2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ0] at h
    by_contra hlt
    rw [not_le] at hlt
    have hσpos : 0 < σ := lt_trans (by have := pc j; positivity) hlt
    have h2 : σ ^ 2 ≤ (2 * Real.sqrt σ * Real.sqrt (rc j)) ^ 2 := pow_le_pow_left₀ hσ0 h 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hσ0, Real.sq_sqrt (pc j).le] at h2
    nlinarith

  let K : Matrix (Fin e) (Fin e) ℂ :=
    Matrix.diagonal (fun i => ((Real.sqrt (ra i))⁻¹ : ℂ)) * B.map τ *
      Matrix.diagonal (fun j => ((Real.sqrt (rc j))⁻¹ : ℂ))
  have hK : ∀ i j, K i j = ((Real.sqrt (ra i))⁻¹ : ℂ) * τ (B i j) * ((Real.sqrt (rc j))⁻¹ : ℂ) := by
    intro i j
    simp [K, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hKcol : ∀ j, ∑ i, ‖K i j‖ ^ 2 ≤ 4 := by
    intro j
    have : ∑ i, ‖K i j‖ ^ 2 = (∑ i, ‖τ (B i j)‖ ^ 2 / ra i) / rc j := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [hK, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, inv_pow, inv_pow,
        Real.sq_sqrt (pa i).le, Real.sq_sqrt (pc j).le]
      field_simp
    rw [this, div_le_iff₀ (pc j)]
    exact hcol j
  have hdet := j_hadamard2 e K hKcol
  have hKdet : K.det = (∏ i, ((Real.sqrt (ra i))⁻¹ : ℂ)) * τ B.det * ∏ j, ((Real.sqrt (rc j))⁻¹ : ℂ) := by
    simp only [K, Matrix.det_mul, Matrix.det_diagonal]
    rw [RingHom.map_det]
    rfl
  rw [hKdet, norm_mul, norm_mul, norm_prod, norm_prod, mul_pow, mul_pow] at hdet
  have n1 : (∏ i, ‖((Real.sqrt (ra i))⁻¹ : ℂ)‖) ^ 2 = (∏ i, ra i)⁻¹ := by
    rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (pa i).le]
  have n2 : (∏ i, ‖((Real.sqrt (rc i))⁻¹ : ℂ)‖) ^ 2 = (∏ i, rc i)⁻¹ := by
    rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (pc i).le]
  rw [n1, n2] at hdet
  have P1 : 0 < ∏ i, ra i := Finset.prod_pos fun i _ => pa i
  have P2 : 0 < ∏ i, rc i := Finset.prod_pos fun i _ => pc i
  have : ‖τ B.det‖ ^ 2 = ((∏ i, ra i)⁻¹ * ‖τ B.det‖ ^ 2 * (∏ i, rc i)⁻¹) * ((∏ i, ra i) * ∏ j, rc j) := by
    field_simp
  rw [this, mul_assoc (4 ^ e : ℝ)]
  exact mul_le_mul_of_nonneg_right hdet (by positivity)
end Formalism.MainNotions.LatticeGluingRadicals
