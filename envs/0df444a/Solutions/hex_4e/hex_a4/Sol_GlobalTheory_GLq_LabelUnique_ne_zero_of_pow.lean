-- Prove2me | solution 1 for GlobalTheory.GLq.LabelUnique.ne_zero_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:22:37.595268+00:00
-- url     : https://prove2.me/submissions/e602dfea-04ef-49a9-bd35-3c95c87bcf47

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
namespace GlobalTheory.GLq.LabelUnique
theorem _root_.solution {ζ : ℂ} {m : ℕ} (hm : m ≠ 0) (h : ζ ^ m = 1) : ζ ≠ 0 := by
  rintro rfl; rw [zero_pow hm] at h; exact zero_ne_one h
end GlobalTheory.GLq.LabelUnique
