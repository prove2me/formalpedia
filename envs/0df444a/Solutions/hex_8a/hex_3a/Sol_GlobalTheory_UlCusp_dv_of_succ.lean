-- Prove2me | solution 1 for GlobalTheory.UlCusp.dv_of_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:19:54.976852+00:00
-- url     : https://prove2.me/submissions/3dc8bac9-c099-434e-a29d-bde139c75451

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_50.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulOfIsPrimitiveIntegralHahnGauss
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaDerivationHahnSeriesLeibnizAddConst
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowUnique
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLogDerivQExpansionModPrimePowOfTranslationStatement
import Definitions.hex_70.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgClosureOfTower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.UlCusp
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.UlCusp
theorem _root_.solution {A : ValuationSubring Ω} {l m : ℕ} {χ : HahnSeries ℚ Ω} (h1 : Dv A l (m + 1) χ) : Dv A l m χ := by
  intro r
  obtain ⟨z, hz, e⟩ := h1 r
  refine ⟨l * z, mul_mem (natCast_mem A l) hz, ?_⟩
  rw [e, pow_succ]; ring
end GlobalTheory.UlCusp
