-- Prove2me | solution 1 for GlobalTheory.LatAdelicBasis.exists_nat_multiples
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:07:44.959358+00:00
-- url     : https://prove2.me/submissions/1b2f9e7c-d228-486d-92ab-c29824a0723b

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_c8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPrincipalIdealRingLoc
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_5d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatMulIntegral
import Definitions.hex_61.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatAdelicBasis
open NumberField IsDedekindDomain
open scoped TensorProduct Matrix
namespace GlobalTheory.LatAdelicBasis
theorem _root_.solution {E : Type} [Field E] [NumberField E] (s : Finset E) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ s, ∃ o : 𝓞 E, (N : E) * x = algebraMap (𝓞 E) E o := by
  obtain ⟨y, hy, h⟩ := exists_integral_multiples ℤ ℚ s
  refine ⟨(y * y).toNat, by have := mul_self_pos.2 hy; omega, fun x hx => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : 𝓞 E, algebraMap (𝓞 E) E p = y • x := ⟨⟨y • x, h x hx⟩, rfl⟩
  refine ⟨(y : 𝓞 E) * p, ?_⟩
  have : (((y * y).toNat : ℕ) : E) = (y : E) * y := by
    have h0 : (((y * y).toNat : ℕ) : ℤ) = y * y := Int.toNat_of_nonneg (mul_self_nonneg y)
    rw [← Int.cast_natCast, h0, Int.cast_mul]
  rw [this, map_mul, map_intCast, hp, zsmul_eq_mul, mul_assoc]
end GlobalTheory.LatAdelicBasis
