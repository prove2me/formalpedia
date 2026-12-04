-- Prove2me | solution 1 for P2M_GlobalTheory_WeberSplit_g__ne_zero_2e1b260abc39
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:34:58.429356+00:00
-- url     : https://prove2.me/submissions/c7077443-6169-4012-99f1-f89752d27704

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberInvariantCongruencesImaginaryQuadratic
import Definitions.hex_48.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberValuesFiniteAlgebraicPermutedStatement
import Definitions.hex_5d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NcardPrimesEqFinrankOfFrobeniusFixesStatement
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_62.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ModularJExpansionAndPolynomialAndIsIntegral
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_e2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRingEquivComplexCompEq
import Definitions.hex_78.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PrimesOneModNSplitCompletelyWeberField
import Theorems.hex_a3.hex_f3.Thm_GlobalTheory_WeberSplit_isCyclotomic_of_root
import Theorems.hex_eb.hex_dc.Thm_GlobalTheory_WeberSplit_mem_of_invariant
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.WeberSplit
variable (K : IntermediateField ℚ ℂ) [NumberField K] (h2 : Module.finrank ℚ K = 2) (L : PeriodPair)
  (hL : ∀ z, z ∈ L.lattice ↔ ∃ a : 𝓞 K, ((a : K) : ℂ) = z)
include h2 hL
namespace GlobalTheory.WeberSplit
theorem _root_.solution (hd : discr K < -4) : L.g₃ ≠ 0 := by
  intro h0
  have hm : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (4 : ℕ))) 4 :=
    Complex.isPrimitiveRoot_exp 4 (by norm_num)
  have hm0 : Complex.exp (2 * Real.pi * Complex.I / (4 : ℕ)) ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨a, ha⟩ := mem_of_invariant K L hL _ hm0 (by rw [hm.pow_eq_one, inv_one, one_mul])
    (by rw [h0, mul_zero])
  have haK4 : IsPrimitiveRoot a 4 := by
    rw [← ha] at hm
    exact IsPrimitiveRoot.coe_submonoidClass_iff.mp hm
  have haK : IsPrimitiveRoot a (2 ^ 2) := by norm_num; exact haK4
  haveI : IsCyclotomicExtension {2 ^ 2} ℚ K :=
    isCyclotomic_of_root h2 (cyclotomic.irreducible_rat (by norm_num))
      (by rw [Nat.totient_prime_pow Nat.prime_two (by norm_num)] <;> norm_num) haK
  have hdisc := IsCyclotomicExtension.Rat.discr_prime_pow 2 2 K
  rw [Nat.totient_prime_pow Nat.prime_two (by norm_num)] at hdisc
  norm_num at hdisc
  rw [hdisc] at hd
  norm_num at hd
end GlobalTheory.WeberSplit
