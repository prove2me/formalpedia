-- Prove2me | solution 1 for GlobalTheory.MeanDual.term_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:06:30.610186+00:00
-- url     : https://prove2.me/submissions/343f75ac-5f89-438d-94db-15cc3909f9c2

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_53.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetMatrixSandwichLinearMapStatement
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeTraceDualAndTraceDualTraceDualStatement
import Definitions.hex_da.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTransposeStatement
import Definitions.hex_7d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanTraceFormDualLattice
import Theorems.hex_a9.hex_0d.Thm_GlobalTheory_MeanDual_measurePreserving_invT
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_MeanDual_covol_invT_le
import Theorems.hex_06.hex_17.Thm_GlobalTheory_MeanDual_detNorm_invT_pos_iff
import Theorems.hex_72.hex_c8.Thm_GlobalTheory_MeanDual_invT_invT
import Theorems.hex_2b.hex_21.Thm_GlobalTheory_T_isLattice_traceDual_and_traceDual_traceDual
import Theorems.hex_0c.hex_63.Thm_GlobalTheory_T_traceFormDual_translatedLattice_eq_inverseTranspose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
open GlobalTheory GlobalTheory.MeanDual
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
variable {E j}
variable (E j)
variable {E j}
namespace GlobalTheory.MeanDual
theorem _root_.solution (hE : IsTotallyComplex E) {Λ : Submodule (𝓞 E) (Fin j → E)} (hΛ : Submodule.IsLattice E Λ)
    (F : Submodule ℤ (VecInf E j) → ENNReal)
    (hm : Measurable ({g | 0 < detNorm E j g}.indicator fun g => F (latAt E j (trDual E j Λ) g))) :
    term E j (fun L => F (dualAt E j L)) Λ = term E j F (trDual E j Λ) := by
  apply le_antisymm
  · exact covol_invT_le (GlobalTheory.T.isLattice_traceDual_and_traceDual_traceDual E j Λ hΛ).2 _ _ (fun x hx => congrArg F (GlobalTheory.T.traceFormDual_translatedLattice_eq_inverseTranspose E hE j Λ hΛ x hx)) hm
  · refine covol_invT_le rfl _ _ (fun x hx => ?_) ?_
    · beta_reduce
      rw [GlobalTheory.T.traceFormDual_translatedLattice_eq_inverseTranspose E hE j Λ hΛ _ ((detNorm_invT_pos_iff E j x).2 hx), invT_invT E j hx]
    · have := hm.comp (measurePreserving_invT E j).measurable
      convert this using 1
      funext x
      by_cases hx : x ∈ {g | 0 < detNorm E j g}
      · rw [Function.comp, Set.indicator_of_mem hx,
          Set.indicator_of_mem (show invT E j x ∈ {g | 0 < detNorm E j g} from
            (detNorm_invT_pos_iff E j x).2 hx)]
        exact congrArg F (GlobalTheory.T.traceFormDual_translatedLattice_eq_inverseTranspose E hE j Λ hΛ x hx)
      · rw [Function.comp, Set.indicator_of_notMem hx, Set.indicator_of_notMem
          (show invT E j x ∉ {g | 0 < detNorm E j g} from fun h => hx ((detNorm_invT_pos_iff E j x).1 h))]
end GlobalTheory.MeanDual
