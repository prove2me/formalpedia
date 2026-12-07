-- Prove2me | solution 2 for GlobalTheory.TorsionHeight.height_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:25:19.500079+00:00
-- url     : https://prove2.me/submissions/f04e0ab7-0fd4-4fca-a148-82972f735c92

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoundMeansPosLogAreaNormalisedTheta
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
import Definitions.hex_7d.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstMulLogEqNSer
import Definitions.hex_19.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaTwoTorsionBasicProperties
import Definitions.hex_9a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicTaylorTorsionTranslateEvenTheta
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormThetaTranslateValueAtZeroPadicPeriodic
import Definitions.hex_bb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelEquationTangentAtLatticeParameter
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaEqProdSigmaStarSquareQuotient
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Definitions.hex_23.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateModifiedSigmaTwoMulAtZeroStatement
import Definitions.hex_77.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DuplicationFormulaMaxNormEqCpUnitDiscriminantStatement
import Definitions.hex_b3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeTranslateHalfPeriodSigmaStarPowEightMulEqStatement
import Definitions.hex_74.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointLocalHeightEqOne
import Theorems.hex_1b.hex_83.Thm_GlobalTheory_TorsionHeight_mu_add
import Theorems.hex_c1.hex_7a.Thm_GlobalTheory_TorsionHeight_mu_pow_two
import Theorems.hex_34.hex_5c.Thm_GlobalTheory_TorsionHeight_mu_pos
import Theorems.hex_e2.hex_44.Thm_GlobalTheory_TorsionHeight_eq_one_of_pow_eq
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.TorsionHeight
namespace GlobalTheory.TorsionHeight
theorem _root_.solution : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p),
    GL3Theta.At D cc δ g → ∀ v : ℂ, InRationalLattice g.abelian₂ v → v ∉ g.abelian₂ →
      ‖GlobalTheory.ThetaTransl.cval g v‖ ^ 2 * max 1 ‖xAt g v‖ = 1 := by
  intro D p _ cc δ g hg v hv hv0
  obtain ⟨m, hm, hmv⟩ := hv
  have hv' : InRationalLattice g.abelian₂ v := ⟨m, hm, hmv⟩
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (2 : ZMod m) ^ k)
  have step : ∀ a b : ℕ, a < b → (2 : ZMod m) ^ a = (2 : ZMod m) ^ b → mu g v = 1 := by
    intro a b hlt hpow
    have hdvd : (m : ℤ) ∣ 2 ^ b - 2 ^ a := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hpow, sub_self]
    obtain ⟨c, hc⟩ := hdvd
    have hmem : (2 : ℂ) ^ b * v = (2 : ℂ) ^ a * v + c • ((m : ℂ) * v) := by
      have hc' : ((2 : ℂ) ^ b - 2 ^ a) = (m : ℂ) * c := by exact_mod_cast hc
      rw [zsmul_eq_mul]
      linear_combination v * hc'
    have hva : InRationalLattice g.abelian₂ ((2 : ℂ) ^ a * v) := by
      refine ⟨m, hm, ?_⟩
      rw [show (m : ℂ) * ((2 : ℂ) ^ a * v) = ((2 ^ a : ℕ) : ℤ) • ((m : ℂ) * v) by push_cast; ring]
      exact zsmul_mem hmv _
    have h1 := mu_add D p cc δ g hg _ _ hva (zsmul_mem hmv c)
    rw [← hmem, mu_pow_two D p cc δ g hg v hv', mu_pow_two D p cc δ g hg v hv'] at h1
    exact eq_one_of_pow_eq (mu_pos D p cc δ g hg v hv')
      (Nat.pow_lt_pow_right (by norm_num) hlt) h1.symm
  have h : mu g v = 1 := by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact step a b hlt he
    · exact step b a hlt he.symm
  rwa [mu, if_neg hv0] at h
end GlobalTheory.TorsionHeight
