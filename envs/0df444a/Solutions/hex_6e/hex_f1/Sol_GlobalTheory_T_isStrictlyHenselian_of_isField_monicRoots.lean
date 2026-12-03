-- Prove2me | solution 1 for GlobalTheory.T.isStrictlyHenselian_of_isField_monicRoots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T00:31:10.324505+00:00
-- url     : https://prove2.me/submissions/83e112c2-c44e-44d6-aaf6-4859dc287db2

import Mathlib
import Definitions.hex_2f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictlyHenselianOfIsFieldMonicRoots
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_68.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictlyHenselianOfIsFieldMonicRootsStatement
import Theorems.hex_11.hex_de.Thm_GlobalTheory_EtC_isField_aic_sh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (T : Type) [CommRing T], IsField T → AIC T → SH T := by
  first | (exact @GlobalTheory.EtC.isField_aic_sh) | (exact GlobalTheory.EtC.isField_aic_sh) | (intros; apply GlobalTheory.EtC.isField_aic_sh  <;> assumption)
end _root_.GlobalTheory.T
