-- Prove2me | solution 1 for GlobalTheory.FixedNormCls.key_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:47:45.649767+00:00
-- url     : https://prove2.me/submissions/57492abf-2454-4200-8c6e-d90a53733447

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitsFinitelyManyNorms
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FixedNormCls
namespace GlobalTheory.FixedNormCls
theorem _root_.solution {K L : Type} [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L] (a x y q : L) :
    ((1 : K) ⊗ₜ[ℚ] a) * ((1 : K) ⊗ₜ[ℚ] q * ((1 : K) ⊗ₜ[ℚ] x * (1 : K) ⊗ₜ[ℚ] y)) - 1 = (1 : K) ⊗ₜ[ℚ] (a * (q * (x * y)) - 1) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, one_mul, TensorProduct.tmul_sub, ← Algebra.TensorProduct.one_def]
end GlobalTheory.FixedNormCls
