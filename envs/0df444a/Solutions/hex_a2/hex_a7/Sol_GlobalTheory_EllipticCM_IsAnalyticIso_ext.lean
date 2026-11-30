-- Prove2me | solution 1 for GlobalTheory.EllipticCM.IsAnalyticIso.ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:53:02.895321+00:00
-- url     : https://prove2.me/submissions/338d03c0-701e-4bbc-acd4-1cf172896c8e

import Mathlib
import Definitions.hex_2f.hex_33.Def_ReciprocityTheory_NeutralLocalFields_Reciprocity
import Definitions.hex_c1.hex_cf.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ExistsMemIdealInvariants
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_a5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjLattice
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Theorems.hex_9c.hex_75.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_exists_mul
import Theorems.hex_03.hex_9c.Thm_GlobalTheory_EllipticCM_eq_zero_of_forall_div_mem
import Theorems.hex_80.hex_cc.Thm_GlobalTheory_exists_variableChange_eq_latticeCurve
import Theorems.hex_71.hex_d3.Thm_GlobalTheory_latticePoint_eq_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Neutral.B1 GlobalTheory.Idele GlobalTheory.ConjPoint Filter
open scoped nonZeroDivisors IntermediateField Topology
noncomputable section
open GlobalTheory GlobalTheory.EllipticCM
open WeierstrassCurve
variable {X : WeierstrassCurve ℂ} {Λ : AddSubgroup ℂ} {L : PeriodPair} {C : VariableChange ℂ}
namespace GlobalTheory.EllipticCM
namespace IsAnalyticIso
theorem _root_.solution [X.IsElliptic] {ξ ξ' : (ℂ ⧸ Λ) ≃+ X.toAffine.Point}
    (hξ : IsAnalyticIso ξ) (hξ' : IsAnalyticIso ξ')
    (e : ∀ n : ℕ, ξ ((n : ℂ)⁻¹ : ℂ) = ξ' ((n : ℂ)⁻¹ : ℂ)) : ξ = ξ' := by
  obtain ⟨L, C, h⟩ := exists_variableChange_eq_latticeCurve X
  obtain ⟨α, -, -, hα⟩ := hξ.exists_mul h
  obtain ⟨β, -, -, hβ⟩ := hξ'.exists_mul h
  obtain rfl : α = β := sub_eq_zero.1 <| eq_zero_of_forall_div_mem (L := L) fun n => by
    have := e n
    rw [hα, hβ, (variableChangePoint_bijective C h).1.eq_iff, latticePoint_eq_iff] at this
    rwa [div_eq_mul_inv, sub_mul]
  ext q
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [hα, hβ]
end IsAnalyticIso
end GlobalTheory.EllipticCM
