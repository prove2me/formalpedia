-- Prove2me | solution 1 for Formalism.MainNotions.RadialRules.rules_family_of_uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:41:02.278653+00:00
-- url     : https://prove2.me/submissions/62439a75-f2c5-4f19-ac58-5abfe912fa55

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory TensorProduct
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RadialRules
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.MainNotions.RadialRules
theorem _root_.solution (H : UniformExportStatement) (CB Ca : ℝ) : ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ C1 : ℝ, ∀ {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps),
    KudlaFamilyStatement Fm CB Ca C C1 := by
  obtain ⟨C₀, Cv, H⟩ := H CB Ca
  refine ⟨C₀, fun C hC C1 eps Fm hA => ?_⟩
  obtain ⟨C2, H⟩ := H C1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hA
  exact ⟨Cv, C2, fun x i => H C hC (Fm.D x i)
    ⟨a1 x i, a2 x i, a3 x i, a4 x i, a5 x i, a6 x i, a7 x i, a8 x i, a9 x i, a10 x i⟩⟩
end Formalism.MainNotions.RadialRules
