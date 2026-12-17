-- Prove2me | solution 1 for GlobalTheory.VdmPolar.apolar_mul_X_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:19:36.690486+00:00
-- url     : https://prove2.me/submissions/9c4ea669-6958-4077-85ca-219a340b371a

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeBoundaryTermSumIdentity
import Definitions.hex_a6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeSecondDerivativeStatement
import Definitions.hex_64.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDensitySymmetric
import Theorems.hex_8b.hex_b7.Thm_GlobalTheory_VdmPolar_apolar_comm
import Theorems.hex_bb.hex_86.Thm_P2M_GlobalTheory_VdmPolar_apolar_zero_left__598b1561e625
import Theorems.hex_cf.hex_27.Thm_P2M_GlobalTheory_VdmPolar_apolar_C_mul_left__a34a54c81361
import Theorems.hex_e6.hex_46.Thm_GlobalTheory_VdmPolar_pderiv_iterate_mul_X_pow
import Theorems.hex_12.hex_e2.Thm_GlobalTheory_VdmPolar_apolar_X_pow_mul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_89.hex_ae.Thm_GlobalTheory_FlagFormDeg_apolar_X_mul
import Theorems.hex_82.hex_53.Thm_P2M_GlobalTheory_VdmApolarPair_apolar_zero_left__7a4cbd7c87ec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens)
open GlobalTheory.FlagFibre (Low uni)
open GlobalTheory.FlagFormDeg (apolar)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VdmPolar
open MvPolynomial GlobalTheory.FlagFormDeg
variable {U : Type} [Fintype U]
namespace GlobalTheory.VdmPolar
theorem _root_.solution (x : U) (P Q : MvPolynomial U ℝ) (hP : pderiv x P = 0) (hQ : pderiv x Q = 0) (e n : ℕ) :
    apolar (P * X x ^ e) (X x ^ n * Q) = if n = e then e.factorial * apolar P Q else 0 := by
  rw [apolar_X_pow_mul, pderiv_iterate_mul_X_pow x P hP]
  rcases lt_trichotomy n e with h | rfl | h
  · rw [if_neg h.ne]
    obtain ⟨k, hk⟩ : ∃ k, e - n = k + 1 := ⟨e - n - 1, by omega⟩
    rw [hk, apolar_comm, show C (e.descFactorial n : ℝ) * P * X x ^ (k + 1) =
      X x * (C (e.descFactorial n : ℝ) * P * X x ^ k) by ring, apolar_X_mul, hQ, apolar_zero_left']
  · rw [if_pos rfl, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, apolar_C_mul_left']
  · rw [if_neg h.ne', (Nat.descFactorial_eq_zero_iff_lt).2 h, Nat.cast_zero, C_0, zero_mul, zero_mul,
      apolar_zero_left']
end GlobalTheory.VdmPolar
