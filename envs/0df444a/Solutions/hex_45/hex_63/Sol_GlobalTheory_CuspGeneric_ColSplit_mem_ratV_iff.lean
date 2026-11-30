-- Prove2me | solution 1 for GlobalTheory.CuspGeneric.ColSplit.mem_ratV_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:28:35.287226+00:00
-- url     : https://prove2.me/submissions/a9c21208-e9dc-4e7e-89fd-c2df72b6aa10

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageTranslateInvariantStatement
import Definitions.hex_09.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquivStatement
import Definitions.hex_42.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousQuotientAveragePeriodicFamilyStatement
import Definitions.hex_86.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageSumIndexFubiniStatement
import Definitions.hex_ca.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageAdelicRationalPointsCommStatement
import Definitions.hex_7a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PosMApplyNeZero
import Definitions.hex_9f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageUnipotentBlockColumnTransformEqZe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.CuspGeneric GlobalTheory.CuspGeneric.ColSplit
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CuspGeneric.ColSplit
theorem _root_.solution {ι : Type} (x : ι → Ad E) : x ∈ ratV E ι ↔ ∀ t, ∃ c : E, algebraMap E (Ad E) c = x t := by
  constructor
  · rintro ⟨c, rfl⟩ t
    exact ⟨c t, rfl⟩
  · intro h
    choose c hc using h
    exact ⟨c, funext hc⟩
end GlobalTheory.CuspGeneric.ColSplit
