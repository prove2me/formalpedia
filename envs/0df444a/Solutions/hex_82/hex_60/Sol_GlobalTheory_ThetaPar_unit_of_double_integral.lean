-- Prove2me | solution 1 for GlobalTheory.ThetaPar.unit_of_double_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:44:39.513947+00:00
-- url     : https://prove2.me/submissions/2207b4a5-a451-46ec-803a-e05913d8166f

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_ba.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLe
import Definitions.hex_99.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormTangentDenominatorEqOneOfUnitDiscrDouble
import Theorems.hex_52.hex_99.Thm_GlobalTheory_ThetaPar_padicComplex_norm_le_max_norm_add_norm
import Theorems.hex_a0.hex_81.Thm_GlobalTheory_ThetaPar_unit_of_double_integral_sub
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_92.hex_85.Thm_GlobalTheory_ThetaPar_disc_small
import Theorems.hex_a5.hex_6b.Thm_GlobalTheory_ThetaPar_it_add
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_ThetaPar_it_mul
import Theorems.hex_87.hex_b0.Thm_GlobalTheory_ThetaPar_norm_natCast_le
import Theorems.hex_6d.hex_c4.Thm_GlobalTheory_ThetaPar_sm_mul
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaPar
namespace GlobalTheory.ThetaPar
theorem _root_.solution {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℂ_[p]) (x y m : ℂ_[p])
    (h1 : ‖W.a₁‖ ≤ 1) (h2 : ‖W.a₂‖ ≤ 1) (h3 : ‖W.a₃‖ ≤ 1) (h4 : ‖W.a₄‖ ≤ 1) (h6 : ‖W.a₆‖ ≤ 1)
    (hΔ : ‖W.Δ‖ = 1) (he : W.toAffine.Equation x y) (hx : ‖x‖ ≤ 1)
    (_hη : 2 * y + W.a₁ * x + W.a₃ ≠ 0)
    (hm : m * (2 * y + W.a₁ * x + W.a₃) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y)
    (hm2 : ‖m ^ 2 + W.a₁ * m - W.a₂ - 2 * x‖ ≤ 1) :
    ‖2 * y + W.a₁ * x + W.a₃‖ = 1 := by
  have he' := he
  rw [WeierstrassCurve.Affine.equation_iff] at he'
  have n2 : ‖(2 : ℂ_[p])‖ ≤ 1 := by simpa using norm_natCast_le (p := p) 2

  have hy : ‖y‖ ≤ 1 := by
    by_contra hy
    push_neg at hy
    have hR : ‖x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆‖ ≤ 1 := by
      refine it_add (it_add (it_add ?_ (it_mul h2 ?_)) (it_mul h4 hx)) h6
      · rw [show x ^ 3 = x * x * x by ring]; exact it_mul (it_mul hx hx) hx
      · rw [sq]; exact it_mul hx hx
    have hS : ‖(W.a₁ * x + W.a₃) * y‖ ≤ ‖y‖ := by
      rw [norm_mul]
      calc ‖W.a₁ * x + W.a₃‖ * ‖y‖ ≤ 1 * ‖y‖ :=
            mul_le_mul_of_nonneg_right (it_add (it_mul h1 hx) h3) (norm_nonneg _)
        _ = ‖y‖ := one_mul _
    have hyy : ‖y‖ < ‖y ^ 2‖ := by
      rw [norm_pow, sq]; nlinarith
    have key := padicComplex_norm_le_max_norm_add_norm (a := y ^ 2) (b := (W.a₁ * x + W.a₃) * y)
    have hsum : y ^ 2 + (W.a₁ * x + W.a₃) * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
      linear_combination he'
    rw [hsum] at key
    have : ‖y ^ 2‖ ≤ 1 := by
      rcases le_max_iff.mp key with h | h
      · exact h.trans hR
      · exact absurd (h.trans hS) (not_le.mpr hyy)
    linarith
  have hηle : ‖2 * y + W.a₁ * x + W.a₃‖ ≤ 1 :=
    it_add (it_add (it_mul n2 hy) (it_mul h1 hx)) h3
  refine le_antisymm hηle (not_lt.mp fun hlt => ?_)

  have hmi : ‖m‖ ≤ 1 := by
    by_contra hmg
    push_neg at hmg
    have hT : ‖W.a₁ * m - W.a₂ - 2 * x‖ ≤ ‖m‖ := by
      have hm1 : (1 : ℝ) ≤ ‖m‖ := hmg.le
      refine le_trans (unit_of_double_integral_sub _ _) (max_le ?_ ?_)
      · refine le_trans (unit_of_double_integral_sub _ _) (max_le ?_ (h2.trans hm1))
        rw [norm_mul]
        calc ‖W.a₁‖ * ‖m‖ ≤ 1 * ‖m‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = ‖m‖ := one_mul _
      · exact (it_mul n2 hx).trans hm1
    have hmm : ‖m‖ < ‖m ^ 2‖ := by rw [norm_pow, sq]; nlinarith
    have key := padicComplex_norm_le_max_norm_add_norm (a := m ^ 2) (b := W.a₁ * m - W.a₂ - 2 * x)
    rw [show m ^ 2 + (W.a₁ * m - W.a₂ - 2 * x) = m ^ 2 + W.a₁ * m - W.a₂ - 2 * x by ring] at key
    have : ‖m ^ 2‖ ≤ 1 := by
      rcases le_max_iff.mp key with h | h
      · exact h.trans hm2
      · exact absurd (h.trans hT) (not_le.mpr hmm)
    nlinarith [norm_nonneg m, show ‖m ^ 2‖ = ‖m‖ * ‖m‖ by rw [norm_pow, sq]]
  have hsmall : ‖3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y‖ < 1 := by
    rw [← hm]; exact sm_mul hmi hlt
  have := disc_small W x y h1 h2 hx he hlt hsmall
  linarith
end GlobalTheory.ThetaPar
