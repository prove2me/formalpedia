-- Prove2me | solution 1 for GlobalTheory.T.exists_int_smul_isAdicIntegralInTensorBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:38:16.466281+00:00
-- url     : https://prove2.me/submissions/8c33b03c-3f22-4b79-a0ff-86ccf0655ba3

import Mathlib
import Definitions.hex_a6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntSmulIsAdicIntegralInTensorBasis
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_ee.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntSmulIsAdicIntegralInTensorBasisStatement
import Theorems.hex_78.hex_4d.Thm_GlobalTheory_AdicSpan_exists_int_smul_isIntB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (M : Type) [AddCommGroup M] [Module ℚ M] (κ : Type) (b : Module.Basis κ ℚ M)
    (v : HeightOneSpectrum ℤ) (y : v.adicCompletion ℚ ⊗[ℚ] M), ∃ D : ℤ, D ≠ 0 ∧ IsIntB v b (D • y) := by
  first | (exact @GlobalTheory.AdicSpan.exists_int_smul_isIntB) | (exact GlobalTheory.AdicSpan.exists_int_smul_isIntB) | (intros; apply GlobalTheory.AdicSpan.exists_int_smul_isIntB  <;> assumption)
end _root_.GlobalTheory.T
