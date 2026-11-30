-- Prove2me | solution 1 for GlobalTheory.RatEquiv.oddEq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:04:04.052412+00:00
-- url     : https://prove2.me/submissions/8c6e1c54-ecf9-4fde-a1f8-19724065e030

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
import Theorems.hex_7a.hex_31.Thm_GlobalTheory_RatEquiv_sc_La
import Theorems.hex_9a.hex_c4.Thm_GlobalTheory_RatEquiv_pull_sc
import Theorems.hex_4b.hex_2d.Thm_GlobalTheory_RatEquiv_det_smul
import Theorems.hex_dd.hex_de.Thm_GlobalTheory_RatEquiv_vac_sc
import Theorems.hex_35.hex_94.Thm_GlobalTheory_RatEquiv_split_char
import Theorems.hex_8d.hex_83.Thm_GlobalTheory_RatEquiv_exp_eq_zero
import Theorems.hex_b3.hex_49.Thm_GlobalTheory_RatEquiv_scalar_unitary
import Theorems.hex_61.hex_ac.Thm_GlobalTheory_RatEquiv_div_conj_unit
import Theorems.hex_b5.hex_e8.Thm_GlobalTheory_RatEquiv_det_scalar
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_HomDual_conj_conj
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_c3.hex_4d.Thm_GlobalTheory_NormSum_PtsMem_exists_isRat
import Theorems.hex_c2.hex_eb.Thm_GlobalTheory_NormSum_VacMove_conj_conj
import Theorems.hex_52.hex_1e.Thm_GlobalTheory_NormSum_exists_lattice_of_adelic_point
import Theorems.hex_a0.hex_24.Thm_GlobalTheory_OnCoord_embT_conj
import Theorems.hex_b8.hex_94.Thm_GlobalTheory_ThetaLine_theta_line
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_50.hex_30.Thm_PI_PrimeLogOverPWork_l3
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
theorem _root_.solution (D : D7) (hP : admissible_poisson D) (hG : admG1 D) (hU : IntertwinerUnitary D) (hM : GaussSumTripleConstant D) (hL : LemmaCGaussConstant D)
    (h4 : odd4 D) (cc : Ideal (𝓞 D.host.K)) (δ t0 : ℂ) (N N' : ℕ) (e0 : VC D N N' → ℂ) (hC : Crv D cc δ)
    (ht : GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0) (hN : Even (N * N')) (hv : oddE0 D cc δ t0 N N' e0) :
    oddEq D cc δ N N' e0 := by
  intro W γA γA' γ γ' a a' hγ hγ' ha' ha F hF
  obtain ⟨b, b', hb⟩ := hP cc δ hC N N' hN e0 hv.1 W
  obtain ⟨Lt, l1, l2, -, l3, -⟩ := exists_lattice_of_adelic_point D N
  obtain ⟨Lt', l1', l2', -, l3', -⟩ := exists_lattice_of_adelic_point D N'
  have hK0 : KLat D (tor0 D cc δ) (La0 D (tor0 D cc δ) N N') :=
    Or.inr ⟨_, _, l2 ▸ (l1 1).2, l2' ▸ (l1' 1).2, rfl⟩
  have hT : e0 ∈ TT D (tor0 D cc δ) N N' := ⟨hv.1.1, 1, one_pos, fun x hx => by
    rw [one_smul, (GlobalTheory.ThetaLine.theta_line D hG cc δ hC N N' _ hK0).2.1 x hx]
    exact funext (hv.1.2 x hx)⟩
  have key : ∀ y y' : D.host.E, y ≠ 0 → y' ≠ 0 → IsOfFinOrder
      ((∏ τ, embT D τ (y / D.host.conj y) ^ (2 * N * (a τ - b τ))) *
        ∏ τ, embT D τ (y' / D.host.conj y') ^ (2 * N' * (a' τ - b' τ))) := by
    intro y y' hy hy'
    have hd := div_conj_unit hy
    have hd' := div_conj_unit hy'
    obtain ⟨g, hg⟩ := PtsMem.exists_isRat D _ (scalar_unitary N hd)
    obtain ⟨g', hg'⟩ := PtsMem.exists_isRat D _ (scalar_unitary N' hd')
    obtain ⟨z, x, hz, hx, hχ⟩ := split_char (pow_ne_zero N hy) _ (det_scalar hg)
    obtain ⟨z', x', hz', hx', hχ'⟩ := split_char (pow_ne_zero N' hy') _ (det_scalar hg')
    replace hχ := hχ _ W.chV'
    replace hχ' := hχ' _ W.chV
    simp only [map_pow (D.host.conj), ← div_pow] at hχ hχ'
    generalize y / D.host.conj y = d at *
    generalize y' / D.host.conj y' = d' at *
    have hs : d' * D.host.conj d * D.host.conj (d' * D.host.conj d) = 1 := by
      rw [map_mul, VacMove.conj_conj]
      linear_combination (d * D.host.conj d) * hd' + hd
    have hl : ∀ x, x ∈ stdL D N ↔ d • x ∈ Lt g := fun x => by
      simpa [l2, Matrix.smul_mulVec] using l3 g 1 _ hg x
    have hl' : ∀ x, x ∈ stdL D N' ↔ d' • x ∈ Lt' g' := fun x => by
      simpa [l2', Matrix.smul_mulVec] using l3' g' 1 _ hg' x
    obtain ⟨c, ζ, hζ, hc, hvac⟩ := vac_sc hG hU hM hL hC ht W.nz hv.2.2.2.1 hK0 hs
      (Or.inr ⟨_, _, (l1 g).2, (l1' g').2, rfl⟩) (sc_La hs cc δ hd hd' rfl hl hl')
    have hOm := hb g g' _ _ hg hg' e0 hT
    simp only [pull_sc hs cc δ rfl, hvac, ← mul_assoc] at hOm
    obtain ⟨sg, hsg, hsq⟩ := (h4 cc δ hC N N' hN e0 hv.1 W.nz W g g' _ _ _ (l1 g).1 (l1' g').1 hOm).1
      z z' x x' hz hz' hx hx'
    have hd0 : ∀ τ, embT D τ d ≠ 0 := fun τ => left_ne_zero_of_mul_eq_one (emb_unit τ hd)
    have hd0' : ∀ τ, embT D τ d' ≠ 0 := fun τ => left_ne_zero_of_mul_eq_one (emb_unit τ hd')
    have hcd : ∀ τ, embT D τ (D.host.conj d) = (embT D τ d)⁻¹ := fun τ => by
      rw [GlobalTheory.OnCoord.embT_conj]; exact eq_inv_of_mul_eq_one_right (emb_unit τ hd)
    have hζ0 : ζ ≠ 0 := hζ.isUnit.ne_zero
    have hsgf : IsOfFinOrder sg := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rcases hsg with rfl | rfl <;> simp⟩
    have hζi : IsOfFinOrder ζ⁻¹ := by
      obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hζ
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, by rw [inv_pow, h, inv_one]⟩
    refine Eq.mpr (congrArg IsOfFinOrder (?_ : _ = sg * ζ⁻¹)) (hsgf.mul hζi)
    rw [eq_mul_inv_iff_mul_eq₀ hζ0]
    have e1 := eq_inv_of_mul_eq_one_left hχ
    have e2 := eq_inv_of_mul_eq_one_left hχ'
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val] at hsq
    rw [e1, e2, mul_pow, hc] at hsq
    have hne : (∏ τ, embT D τ (d' ^ N') ^ W.chV.n τ)⁻¹ ^ W.ep * (∏ τ, embT D τ (d ^ N) ^ W.chV'.n τ)⁻¹ ^ W.ep' ≠ 0 := by
      rw [← e1, ← e2]
      exact mul_ne_zero (zpow_ne_zero _ (pow_ne_zero _ (Units.ne_zero _))) (zpow_ne_zero _ (pow_ne_zero _ (Units.ne_zero _)))
    apply mul_right_cancel₀ hne
    rw [← hsq, mul_right_comm, mul_left_comm _ ζ, mul_comm _ ζ]
    refine congrArg (fun t : ℂ => ζ * t) ?_
    simp only [← Finset.prod_inv_distrib, ← Finset.prod_zpow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    simp only [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, map_pow, map_mul, hcd, mul_pow]
    simp only [← zpow_natCast, ← zpow_neg_one, ← zpow_mul]
    have hA : ∀ (u v : ℂ), u ≠ 0 → v ≠ 0 → ∀ i1 i2 i3 i4 j1 j2 j3 j4 : ℤ, i1 + i2 = i3 + i4 → j1 + j2 = j3 + j4 →
        u ^ i1 * v ^ j1 * (v ^ j2 * u ^ i2) = u ^ i3 * v ^ j3 * (v ^ j4 * u ^ i4) := by
      intro u v hu hv i1 i2 i3 i4 j1 j2 j3 j4 hi hj
      calc _ = u ^ (i1 + i2) * v ^ (j1 + j2) := by rw [zpow_add₀ hu, zpow_add₀ hv]; ring
        _ = _ := by rw [hi, hj, zpow_add₀ hu, zpow_add₀ hv]; ring
    apply hA _ _ (hd0 τ) (hd0' τ)
    · push_cast
      linear_combination (N : ℤ) * ha τ
    · push_cast
      linear_combination (N' : ℤ) * ha' τ
  have k1 := exp_eq_zero hG (fun τ => 2 * N * (a τ - b τ)) fun y hy => by simpa using key y 1 hy one_ne_zero
  have k2 := exp_eq_zero hG (fun τ => 2 * N' * (a' τ - b' τ)) fun y hy => by simpa using key 1 y one_ne_zero hy
  rw [hb γA γA' γ γ' hγ hγ' F hF]
  funext z
  congr 1
  refine Finset.prod_congr rfl fun τ _ => ?_
  congr 1
  · rcases Nat.eq_zero_or_pos N with rfl | h
    · simp
    · have : a τ = b τ := by simpa [h.ne', sub_eq_zero] using k1 τ
      rw [this]
  · rcases Nat.eq_zero_or_pos N' with rfl | h
    · simp
    · have : a' τ = b' τ := by simpa [h.ne', sub_eq_zero] using k2 τ
      rw [this]
end GlobalTheory.RatEquiv
