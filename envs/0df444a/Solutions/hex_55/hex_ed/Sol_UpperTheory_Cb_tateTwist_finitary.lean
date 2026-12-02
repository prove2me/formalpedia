-- Prove2me | solution 1 for UpperTheory.Cb.tateTwist_finitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:02:42.415205+00:00
-- url     : https://prove2.me/submissions/e640d2db-4dbe-4dff-9e7a-5ef4e4da2ea7

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_6b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafOfRingFunctorIsFinitaryStatement
import Definitions.hex_8e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistRingFunctorPreservesFilteredColimitsStatement
import Definitions.hex_8a.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_TateTwistFinitary
import Theorems.hex_0d.hex_da.Thm_GlobalTheory_T_etaleSheafOfRingFunctor_isFinitary
import Theorems.hex_ff.hex_65.Thm_GlobalTheory_T_tateTwistRingFunctor_preservesFilteredColimits


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
namespace UpperTheory.Cb
theorem _root_.solution :
    ∀ (q : ℕ) (i : ℤ), Finitary (tw q i) := by
  intro q i
  exact GlobalTheory.T.etaleSheafOfRingFunctor_isFinitary (ZMod q) (twF q i) (GlobalTheory.T.tateTwistRingFunctor_preservesFilteredColimits q i)
end UpperTheory.Cb
