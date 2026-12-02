-- Prove2me | solution 1 for GlobalTheory.ThetaPar.par_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:56:48.692888+00:00
-- url     : https://prove2.me/submissions/b1f65813-b0b8-4759-8a1d-0d66de93f85d

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
import Definitions.hex_ba.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLe
import Definitions.hex_00.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormThetaTranslateValueAtZeroPadicPeriodicStatement
import Definitions.hex_73.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubAbscissaEqOneOfUnitDiscrIntegralChordsStatement
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormTangentDenominatorEqOneOfUnitDiscrDoubleStatement
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelEquationTangentAtLatticeParameterStatement
import Definitions.hex_94.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelChordLawSumAndDifferenceStatement
import Definitions.hex_8f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelTangentLawAtDoubleStatement
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateModifiedSigmaAddMulSubAtZeroStatement
import Definitions.hex_23.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateModifiedSigmaTwoMulAtZeroStatement
import Definitions.hex_c3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOtherHalfPeriodStatement
import Definitions.hex_f8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateLogNormParallelogramLaw
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_ThetaPar_tors_laq
import Theorems.hex_1d.hex_c8.Thm_GlobalTheory_ThetaPar_tors_neg
import Theorems.hex_44.hex_21.Thm_GlobalTheory_ThetaPar_tors_two
import Theorems.hex_80.hex_83.Thm_GlobalTheory_ThetaPar_generic
import Theorems.hex_ea.hex_1b.Thm_GlobalTheory_ThetaPar_doubling
import Theorems.hex_91.hex_72.Thm_GlobalTheory_ThetaPar_logc_per
import Theorems.hex_8d.hex_84.Thm_GlobalTheory_ThetaPar_logc_neg
import Theorems.hex_c6.hex_1b.Thm_GlobalTheory_ThetaPar_half
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open GlobalTheory.EvenTheta GlobalTheory.ThetaTransl
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.ThetaPar
theorem _root_.solution : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p),
    GL3Theta.At D cc δ g → (∀ s : ℂ, GL3Theta.Tors1 p g.abelian₂ s → ‖GlobalTheory.EvenTheta.xAt g s‖ ≤ 1) →
    (∀ s : ℂ, GL3Theta.Tors1 p g.abelian₂ s → ∃ w : PowerSeries ℂ_[p], GlobalTheory.EvenTheta.IntSer w ∧
      PowerSeries.constantCoeff w = 1 ∧ GlobalTheory.ThetaTransl.tau g s = PowerSeries.C (GlobalTheory.ThetaTransl.cval g s) * w) →
    ∀ P Q : ℂ, (∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ (n : ℂ) * P ∈ g.abelian₂) → GL3Theta.Tors1 p g.abelian₂ Q →
      GlobalTheory.ThetaTransl.logc g (P + Q) + GlobalTheory.ThetaTransl.logc g (P - Q) =
        2 * GlobalTheory.ThetaTransl.logc g P + 2 * GlobalTheory.ThetaTransl.logc g Q := by
  intro D p _ cc δ g hg hx _ P Q hP hQ
  have lQ := tors_laq hQ.2
  by_cases hPl : P ∈ g.abelian₂
  · have h1 : P + Q = Q + P := add_comm P Q
    have h2 : P - Q = -Q + P := by ring
    have hQn : -Q ∉ g.abelian₂ := fun h => hQ.1 (by simpa using neg_mem h)
    rw [h1, h2, logc_per D cc δ g hg lQ hQ.1 hPl, logc_per D cc δ g hg (tors_laq (tors_neg hQ.2)) hQn hPl,
      logc_neg D cc δ g hg lQ hQ.1]
    simp only [logc, if_pos hPl]
    ring
  have tP : GL3Theta.Tors1 p g.abelian₂ P := ⟨hPl, hP⟩
  by_cases hS : P + Q ∈ g.abelian₂ <;> by_cases hD : P - Q ∈ g.abelian₂
  ·
    have h2 : 2 * P ∈ g.abelian₂ := by
      rw [two_mul, show P + P = (P + Q) + (P - Q) by ring]; exact add_mem hS hD
    have a2 : logc g Q = logc g P := by
      rw [show Q = P + -(P - Q) by ring]; exact logc_per D cc δ g hg (tors_laq hP) hPl (neg_mem hD)
    have a3 := half D cc δ g hg hx P tP h2
    have s1 : logc g (P + Q) = 0 := by simp [logc, hS]
    have s2 : logc g (P - Q) = 0 := by simp [logc, hD]
    linarith
  ·
    have h2 : 2 * P ∉ g.abelian₂ := fun h => hD (by
      rw [show P - Q = 2 * P - (P + Q) by ring]; exact sub_mem h hS)
    have a1 : logc g (P - Q) = logc g (2 * P) := by
      rw [show P - Q = 2 * P + -(P + Q) by ring]
      exact logc_per D cc δ g hg (tors_laq (tors_two hP)) h2 (neg_mem hS)
    have a2 : logc g Q = logc g P := by
      rw [show Q = -P + (P + Q) by ring,
        logc_per D cc δ g hg (tors_laq (tors_neg hP)) (fun h => hPl (by simpa using neg_mem h)) hS]
      exact logc_neg D cc δ g hg (tors_laq hP) hPl
    have a3 := doubling D cc δ g hg hx P tP h2
    have s1 : logc g (P + Q) = 0 := by simp [logc, hS]
    linarith
  ·
    have h2 : 2 * P ∉ g.abelian₂ := fun h => hS (by
      rw [show P + Q = 2 * P - (P - Q) by ring]; exact sub_mem h hD)
    have a1 : logc g (P + Q) = logc g (2 * P) := by
      rw [show P + Q = 2 * P + -(P - Q) by ring]
      exact logc_per D cc δ g hg (tors_laq (tors_two hP)) h2 (neg_mem hD)
    have a2 : logc g Q = logc g P := by
      rw [show Q = P + -(P - Q) by ring]; exact logc_per D cc δ g hg (tors_laq hP) hPl (neg_mem hD)
    have a3 := doubling D cc δ g hg hx P tP h2
    have s2 : logc g (P - Q) = 0 := by simp [logc, hD]
    linarith
  · exact generic D cc δ g hg hx P Q tP hQ hS hD
end GlobalTheory.ThetaPar
