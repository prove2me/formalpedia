-- Prove2me | solution 1 for GlobalTheory.FixedNormCls.algebraMap_rat_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:48:39.610432+00:00
-- url     : https://prove2.me/submissions/4bf3e7d3-cbd9-4a74-9494-bd7900a5116f

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitsFinitelyManyNorms
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution {K L : Type} [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L] (q : ℚ) :
    algebraMap K (K ⊗[ℚ] L) (algebraMap ℚ K q) = (1 : K) ⊗ₜ[ℚ] algebraMap ℚ L q := by
  rw [← IsScalarTower.algebraMap_apply ℚ K (K ⊗[ℚ] L),
      ← (Algebra.TensorProduct.includeRight (R := ℚ) (A := K) (B := L)).commutes q,
      Algebra.TensorProduct.includeRight_apply]
end GlobalTheory.FixedNormCls
