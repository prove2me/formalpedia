-- Prove2me | solution 1 for GlobalTheory.RatEquiv.exp_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:33:25.663374+00:00
-- url     : https://prove2.me/submissions/a558015a-d994-4c0c-9a4d-754da3da2ef4

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_49.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordsAlongOrthonormalRealSubfieldBasis
import Definitions.hex_3f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthoProductThetaMemThetaSpaceOfLattice
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDual
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_98.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOrthonormalBasisFamily
import Theorems.hex_ca.hex_03.Thm_GlobalTheory_RatEquiv_sum_eq_zero_of_prod
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg
import Theorems.hex_a0.hex_24.Thm_GlobalTheory_OnCoord_embT_conj
import Theorems.hex_c1.hex_ae.Thm_GlobalTheory_OnCoord_indep
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
noncomputable section
open GlobalTheory GlobalTheory.RatEquiv
variable {D : D7}
namespace GlobalTheory.RatEquiv
theorem _root_.solution (hG : admG1 D) (m : D.what₂.Tau → ℤ)
    (h : ∀ y : D.host.E, y ≠ 0 → IsOfFinOrder (∏ τ, embT D τ (y / D.host.conj y) ^ m τ)) (τ : D.what₂.Tau) :
    m τ = 0 := by
  set w := NumberField.Units.torsionOrder D.host.E
  have hw : w ≠ 0 := NumberField.Units.torsionOrder_ne_zero _
  have h1 : ∀ y : D.host.E, y ≠ 0 → ∏ τ, embT D τ (y / D.host.conj y) ^ (m τ * w) = 1 := by
    intro y hy
    have e : ∏ τ, embT D τ (y / D.host.conj y) ^ m τ = D.host.φ₀
        (∏ τ, D.host.sigmaOf (D.eTau τ : D.R.GG) (y / D.host.conj y) ^ m τ) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun τ _ => ?_
      rw [map_zpow₀]; rfl
    have h2 := h y hy
    simp only [zpow_mul, zpow_natCast, Finset.prod_pow]
    rw [e] at h2 ⊢
    generalize (∏ τ, D.host.sigmaOf (D.eTau τ : D.R.GG) (y / D.host.conj y) ^ m τ) = x at h2 ⊢
    obtain ⟨k, hk, hx⟩ := isOfFinOrder_iff_pow_eq_one.1 h2
    have hx' : x ^ k = 1 := D.host.φ₀.injective (by rw [map_pow, hx, map_one])
    have hint : IsIntegral ℤ x := IsIntegral.of_pow hk (hx' ▸ isIntegral_one)
    have hx'' : (⟨x, hint⟩ : 𝓞 D.host.E) ^ k = 1 := Subtype.ext hx'
    let u : (𝓞 D.host.E)ˣ := Units.ofPowEqOne _ k hx'' hk.ne'
    have hu : u ∈ NumberField.Units.torsion D.host.E :=
      (CommGroup.mem_torsion _).2 (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, Units.ext hx''⟩)
    rw [← NumberField.Units.rootsOfUnity_eq_torsion, mem_rootsOfUnity] at hu
    have hu' := congrArg (fun v : (𝓞 D.host.E)ˣ => ((v : 𝓞 D.host.E) : D.host.E)) hu
    have : x ^ w = 1 := hu'
    rw [← map_pow, this, map_one]
  have h2 : ∀ y : D.host.E, ∑ τ, embT D τ (y - D.host.conj y) * (m τ : ℂ) = 0 := by
    intro y
    have := sum_eq_zero_of_prod (fun τ => embT D τ y) (fun τ => embT D τ (D.host.conj y)) (fun τ => m τ * w) (by
      obtain ⟨k0, hk0⟩ := exists_nat_gt ‖D.host.φ₀ y‖
      filter_upwards [Filter.eventually_ge_atTop k0] with k hk
      have hk1 : ‖D.host.φ₀ y‖ < k := hk0.trans_le (by exact_mod_cast hk)
      have hk2 : (k : D.host.E) ≠ 0 := by
        have : (0 : ℝ) < k := (norm_nonneg _).trans_lt hk1
        exact_mod_cast this.ne'
      have hne : 1 + (k : D.host.E)⁻¹ * y ≠ 0 := by
        intro h0
        have : y = -k := by field_simp at h0; linear_combination h0
        simp [this] at hk1
      simpa using h1 _ hne)
    apply mul_left_cancel₀ (show (w : ℂ) ≠ 0 by exact_mod_cast hw)
    rw [mul_zero, ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    push_cast [map_sub]
    ring
  have hb : D.host.sqrtMinusD ^ 2 = -(D.host.d : D.host.E) := D.host.sqd_sq
  have hd : 0 < D.host.d := D.host.hyp.2.1.pos
  let s : D.host.K := ⟨D.host.sqrtMinusD, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have hs : ∀ τ, embT D τ D.host.sqrtMinusD = D.host.φ₀ D.host.sqrtMinusD := fun τ => hG.1 τ s
  have hs2 : D.host.φ₀ D.host.sqrtMinusD ^ 2 = -(D.host.d : ℂ) := by rw [← map_pow, hb]; simp
  have hs0 : D.host.φ₀ D.host.sqrtMinusD ≠ 0 := by
    intro h0
    rw [h0] at hs2
    have : D.host.d = 0 := by simpa using hs2
    omega
  have hc : D.host.conj D.host.sqrtMinusD = -D.host.sqrtMinusD := by
    have e := congrArg D.host.conj hb
    rw [map_pow, map_neg, map_natCast, ← hb] at e
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 e).resolve_left fun h0 => ?_
    have e2 := GlobalTheory.OnCoord.embT_conj τ D.host.sqrtMinusD
    rw [h0, hs] at e2
    have e3 := Complex.mul_conj' (D.host.φ₀ D.host.sqrtMinusD)
    rw [← e2, ← pow_two, hs2] at e3
    have e4 : -(D.host.d : ℝ) = ‖D.host.φ₀ D.host.sqrtMinusD‖ ^ 2 := by exact_mod_cast e3
    have : (0 : ℝ) < D.host.d := by exact_mod_cast hd
    nlinarith [sq_nonneg ‖D.host.φ₀ D.host.sqrtMinusD‖]
  have := GlobalTheory.OnCoord.indep (fun τ => (m τ : ℂ)) (fun x => by
    have a := h2 x
    have b := h2 (x * D.host.sqrtMinusD)
    simp only [map_sub, map_mul, hc, map_neg, hs] at a b
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs0)
    have c : D.host.φ₀ D.host.sqrtMinusD * _ + _ = _ := congrArg₂ (fun u v => D.host.φ₀ D.host.sqrtMinusD * u + v) a b
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, mul_zero, add_zero] at c
    rw [mul_zero, ← c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => by ring) τ
  exact_mod_cast this
end GlobalTheory.RatEquiv
