-- Prove2me | solution 2 for GlobalTheory.EulerIdeal.idealVal_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:18:46.51667+00:00
-- url     : https://prove2.me/submissions/dbbab914-02a7-4002-bbfd-aa6951157a06

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_53.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprimeStatement
import Definitions.hex_61.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeStatement
import Definitions.hex_45.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFiniteMulSupportIdealFac
import Theorems.hex_4e.hex_c3.Thm_GlobalTheory_UnrEuler_idealVal_mul
import Theorems.hex_4e.hex_c3.Thm_GlobalTheory_UnrEuler_idealVal_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EulerIdeal
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.L2.Host (aboveF)
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution (χ : Chr F E) {𝔟 𝔠 : FractionalIdeal (𝓞 E)⁰ E} (h𝔟 : 𝔟 ≠ 0) (h𝔠 : 𝔠 ≠ 0) :
    idealVal χ (𝔟 * 𝔠) = idealVal χ 𝔟 * idealVal χ 𝔠 := by
  first
  | exact (GlobalTheory.UnrEuler.idealVal_mul χ h𝔟 h𝔠)
  | (intros; exact (GlobalTheory.UnrEuler.idealVal_mul χ h𝔟 h𝔠))
  | (apply GlobalTheory.UnrEuler.idealVal_mul <;> first | assumption | infer_instance)
