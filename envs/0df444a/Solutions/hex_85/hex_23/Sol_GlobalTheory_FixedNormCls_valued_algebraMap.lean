-- Prove2me | solution 1 for GlobalTheory.FixedNormCls.valued_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:48:10.728043+00:00
-- url     : https://prove2.me/submissions/86af8176-e43f-4093-9f4f-681773c6104b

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
theorem _root_.solution (v : HeightOneSpectrum ℤ) (x : ℚ) :
    Valued.v (algebraMap ℚ (v.adicCompletion ℚ) x) = v.valuation ℚ x :=
  v.valuedAdicCompletion_eq_valuation' x
end GlobalTheory.FixedNormCls
