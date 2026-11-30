-- Prove2me | solution 1 for GlobalTheory.EisensteinCongruence.residue_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:16:20.950962+00:00
-- url     : https://prove2.me/submissions/4a42cb34-31a0-4f7a-9363-cd1a6ac382de

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsWeierstrassPMulOde
import Definitions.hex_d0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuotientEqLinearPowCharOfDerivativeEqZero
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Definitions.hex_61.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThreeDistinctRoots
import Definitions.hex_ab.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPComplexMultiplicationCongruenceModPr
import Theorems.hex_84.hex_69.Thm_GlobalTheory_EisensteinCongruence_coeff_of_dvd
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_6f.hex_36.Thm_GlobalTheory_quotient_eq_linear_pow_char_of_derivative_eq_zero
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.EisensteinCongruence
namespace GlobalTheory.EisensteinCongruence
theorem _root_.solution {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (g₂ g₃ : k) (A D : k[X])
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (hd : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (h0 : A ≠ 0 ∨ D ≠ 0) (hA : A.natDegree ≤ p) (hD : D.natDegree < p)
    (x y : ℕ → k) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ j, A.eval (x j) = y j * D.eval (x j))
    (hode : (derivative A * D - A * derivative D) ^ 2 * (4 * X ^ 3 - C g₂ * X - C g₃) = 0)
    (hdvd : (4 * X ^ 3 - C g₂ * X - C g₃ : k[X]) ∣
      D * (4 * A ^ 3 - C g₂ * A * D ^ 2 - C g₃ * D ^ 3)) :
    ∃ a c : k, a ≠ 0 ∧ c ≠ 0 ∧ D = C c ∧ A = C c * (C a * X ^ p) ∧
      g₂ = a ^ 2 * g₂ ^ p ∧ g₃ = a ^ 3 * g₃ ^ p := by
  have hD0 : D ≠ 0 := by
    rintro rfl
    have hA0 : A ≠ 0 := by simpa using h0
    apply hA0
    apply eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective hx).mono ?_
    rintro _ ⟨j, rfl⟩
    simpa using hxy j
  have hf : (4 * X ^ 3 - C g₂ * X - C g₃ : k[X]) ≠ 0 := by
    intro h
    have := congrArg (fun q : k[X] => q.coeff 3) h
    have h4 : (4 : k[X]) = C 4 := rfl
    simp only [h4, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at this
    simp at this
    apply mul_ne_zero h2 h2
    linear_combination this
  have hder : derivative A * D = A * derivative D :=
    sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp hode).resolve_right hf))
  have hnc : ¬ ∃ c : k, A = C c * D := by
    rintro ⟨c, rfl⟩
    apply hD0
    apply eq_zero_of_infinite_isRoot
    have hfin : {j | y j = c}.Finite := (Set.finite_singleton c).preimage hy.injOn
    refine (hfin.infinite_compl.image hx.injOn).mono ?_
    rintro _ ⟨j, hj, rfl⟩
    have h := hxy j
    rw [eval_mul, eval_C] at h
    by_contra hne
    exact hj (mul_right_cancel₀ hne h).symm
  obtain ⟨a, b, c, ha, hc, rfl, rfl⟩ :=
    quotient_eq_linear_pow_char_of_derivative_eq_zero k p A D hD0 hA hD hder hnc
  have hu : IsUnit (C c ^ 4 : k[X]) := (isUnit_C.mpr (Ne.isUnit hc)).pow 4
  have : (4 * X ^ 3 - C g₂ * X - C g₃ : k[X]) ∣
      4 * (C a * X ^ p + C b) ^ 3 - C g₂ * (C a * X ^ p + C b) - C g₃ := by
    rw [← hu.dvd_mul_left]
    convert hdvd using 1
    ring
  obtain ⟨rfl, e2, e3⟩ := coeff_of_dvd p g₂ g₃ a b h2 h3 hd ha this
  exact ⟨a, c, ha, hc, rfl, by simp, e2, e3⟩
end GlobalTheory.EisensteinCongruence
