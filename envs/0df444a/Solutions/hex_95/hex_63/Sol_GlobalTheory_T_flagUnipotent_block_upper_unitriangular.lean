-- Prove2me | solution 1 for GlobalTheory.T.flagUnipotent_block_upper_unitriangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:07:12.347136+00:00
-- url     : https://prove2.me/submissions/9403a35c-3ca0-45eb-a48f-e98fc0eef5a3

import Mathlib
import Definitions.hex_e9.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentBlockUpperUnitriangular
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_75.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentBlockUpperUnitriangularStatement
import Theorems.hex_16.hex_8f.Thm_GlobalTheory_SnMass_VolN_DepOne_dep_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) (x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ), x ∈ Nset k r → Dep k r 1 (x - 1) := by
  first | exact @GlobalTheory.SnMass.VolN.DepOne.dep_one | exact GlobalTheory.SnMass.VolN.DepOne.dep_one | (intros; apply GlobalTheory.SnMass.VolN.DepOne.dep_one <;> assumption)
end _root_.GlobalTheory.T
