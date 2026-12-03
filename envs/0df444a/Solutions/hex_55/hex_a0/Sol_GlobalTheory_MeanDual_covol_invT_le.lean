-- Prove2me | solution 1 for GlobalTheory.MeanDual.covol_invT_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:02:02.962138+00:00
-- url     : https://prove2.me/submissions/17101912-49df-4d7c-be7a-8101fe027cf5

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_53.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetMatrixSandwichLinearMapStatement
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeTraceDualAndTraceDualTraceDualStatement
import Definitions.hex_da.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTransposeStatement
import Definitions.hex_7d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanTraceFormDualLattice
import Theorems.hex_a9.hex_0d.Thm_GlobalTheory_MeanDual_measurePreserving_invT
import Theorems.hex_ec.hex_ff.Thm_GlobalTheory_MeanDual_covol_le_of_map
import Theorems.hex_eb.hex_5b.Thm_GlobalTheory_MeanDual_detNorm_embInf
import Theorems.hex_f4.hex_0b.Thm_GlobalTheory_MeanDual_mem_autGL
import Theorems.hex_a5.hex_a3.Thm_GlobalTheory_MeanDual_invT_embInf
import Theorems.hex_06.hex_17.Thm_GlobalTheory_MeanDual_detNorm_invT_pos_iff
import Theorems.hex_f4.hex_87.Thm_GlobalTheory_MeanDual_detNorm_mul
import Theorems.hex_72.hex_c8.Thm_GlobalTheory_MeanDual_invT_invT
import Theorems.hex_69.hex_2e.Thm_GlobalTheory_MeanDual_invT_mul
import Theorems.hex_99.hex_9d.Thm_GlobalTheory_MeanDual_measurableSet_detNorm_pos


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
theorem _root_.solution {Λ Λ' : Submodule (𝓞 E) (Fin j → E)} (h : trDual E j Λ' = Λ)
    (f f' : MatInf E j → ENNReal) (hf : ∀ x ∈ {g | 0 < detNorm E j g}, f x = f' (invT E j x))
    (hm : Measurable ({g | 0 < detNorm E j g}.indicator f')) :
    covol (autGL E j Λ) ((haarGL E j).withDensity f) {g | 0 < detNorm E j g} ≤
      covol (autGL E j Λ') ((haarGL E j).withDensity f') {g | 0 < detNorm E j g} := by
  refine covol_le_of_map _ _ _ _ (measurableSet_detNorm_pos E j) _ (measurePreserving_invT E j)
    (fun x hx => (detNorm_invT_pos_iff E j x).2 hx) _ _ hf hm ?_
  intro x hx
  obtain ⟨δ, hδ, rfl⟩ := (mem_autGL E j).1 hx
  refine ⟨embInf E j (glInvT δ), (mem_autGL E j).2 ⟨_, ?_, rfl⟩, fun x hx => ⟨?_, ?_⟩⟩
  · rw [← h]; exact Carries.trDual hδ
  · rw [Set.mem_setOf_eq, detNorm_mul]; exact mul_pos (detNorm_embInf E j _) hx
  · rw [invT_mul, ← invT_embInf, invT_invT E j (detNorm_embInf E j _)]
end GlobalTheory.MeanDual
