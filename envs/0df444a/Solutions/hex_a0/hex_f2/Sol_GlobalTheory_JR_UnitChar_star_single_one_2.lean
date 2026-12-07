-- Prove2me | solution 2 for GlobalTheory.JR.UnitChar.star_single_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:05:02.305938+00:00
-- url     : https://prove2.me/submissions/05844d2a-b364-4a4f-874b-4b95ef036218

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitChar
variable {r : ℕ} {E : Type} [NontriviallyNormedField E] [StarRing E]
theorem solution (k : Fin r) : star (Pi.single k (1 : E) : Fin r → E) = Pi.single k 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
