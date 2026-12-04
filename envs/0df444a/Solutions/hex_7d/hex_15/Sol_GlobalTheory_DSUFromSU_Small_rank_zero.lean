-- Prove2me | solution 1 for GlobalTheory.DSUFromSU.Small.rank_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:56:16.181491+00:00
-- url     : https://prove2.me/submissions/b737edef-36a9-4389-9e04-4c669d5859cb

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsGlobalCharDetPow
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraPermute
import Definitions.hex_e9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraParameterDescent
import Definitions.hex_16.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCharFnExt
import Definitions.hex_e9.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesCharacterOfParameter
import Theorems.hex_64.hex_23.Thm_GlobalTheory_DSUFromSU_Small_concl_detPow
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DSUFromSU GlobalTheory.DSUFromSU.Small
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.HCChar GlobalTheory.FormalDegree.Model
open GlobalTheory.Dec (IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep IsCharFn IsRegSS)
namespace GlobalTheory.DSUFromSU.Small
theorem _root_.solution (ε : Fin 0 → Bool) (μ : Measure (UJ ε)) [μ.IsHaarMeasure] (lam : Fin 0 → ℝ) : Concl ε μ lam := by
  obtain rfl : ε = fun _ => true := Subsingleton.elim _ _
  obtain rfl : lam = lamDet 0 0 := Subsingleton.elim _ _
  exact (concl_detPow 0 true 0 μ).2
end GlobalTheory.DSUFromSU.Small
