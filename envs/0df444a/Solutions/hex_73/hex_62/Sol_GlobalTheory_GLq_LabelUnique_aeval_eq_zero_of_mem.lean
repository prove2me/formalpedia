-- Prove2me | solution 1 for GlobalTheory.GLq.LabelUnique.aeval_eq_zero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:16:59.657568+00:00
-- url     : https://prove2.me/submissions/57083f03-0ae3-4b5b-8b59-4c7e81101951

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_01.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeCardMulCardSupport
import Definitions.hex_f0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardProperSubfieldElementsLt
import Definitions.hex_20.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIrreducibleCharpolyMemRootsBar
import Definitions.hex_c0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharacterLabelUniqueGLn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.LabelUnique
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.LabelUnique
theorem _root_.solution {P : (ZMod g)[X]} (hP : P ≠ 0) {x : Formalism.CyclotomicNorms.Fbar g}
    (hx : x ∈ Formalism.CyclotomicNorms.rootsBar P) : aeval x P = 0 := by
  unfold Formalism.CyclotomicNorms.rootsBar at hx
  rw [mem_roots (Polynomial.map_ne_zero hP), IsRoot, eval_map] at hx
  rw [aeval_def]; exact hx
end GlobalTheory.GLq.LabelUnique
