-- Prove2me | solution 2 for GlobalTheory.EulerIdeal.idealVal_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:45:58.680952+00:00
-- url     : https://prove2.me/submissions/fedb02f1-8561-4c55-a60a-4251992a6518

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_53.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprimeStatement
import Definitions.hex_61.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeStatement
import Definitions.hex_45.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFiniteMulSupportIdealFac
import Theorems.hex_f9.hex_3e.Thm_GlobalTheory_UnrEuler_idealVal_inv
import Theorems.hex_f9.hex_3e.Thm_GlobalTheory_UnrEuler_idealVal_inv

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
theorem _root_.solution (χ : Chr F E) (𝔟 : FractionalIdeal (𝓞 E)⁰ E) : idealVal χ 𝔟⁻¹ = (idealVal χ 𝔟)⁻¹ := by
  first
  | exact (GlobalTheory.UnrEuler.idealVal_inv χ 𝔟)
  | (intros; exact (GlobalTheory.UnrEuler.idealVal_inv χ 𝔟))
  | (apply GlobalTheory.UnrEuler.idealVal_inv <;> first | assumption | infer_instance)
