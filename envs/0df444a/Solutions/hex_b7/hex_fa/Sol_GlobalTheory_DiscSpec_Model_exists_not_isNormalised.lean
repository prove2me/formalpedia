-- Prove2me | solution 1 for GlobalTheory.DiscSpec.Model.exists_not_isNormalised
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:00:45.61421+00:00
-- url     : https://prove2.me/submissions/1614c4bb-e6f7-4360-b344-4077eecfdf7d

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_11.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfInfOfVal
import Definitions.hex_aa.hex_fb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsDiscreteOfIsNormalised_4239c47e35479b35
import Theorems.hex_dd.hex_8e.Thm_GlobalTheory_DiscSpec_Model_isUnitary_of_isNormalised
import Theorems.hex_85.hex_e2.Thm_GlobalTheory_CuspRep_exists_not_isUnitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host MeasureTheory Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.IdeleCovolume
open GlobalTheory GlobalTheory.DiscSpec GlobalTheory.DiscSpec.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.DiscSpec.Model
theorem _root_.solution : ∃ π : CuspSub E 1, ¬ IsNormalised π := by
  obtain ⟨σ, hσ⟩ := exists_not_isUnitary (E := E)
  induction σ using Quotient.inductionOn with
  | h π => exact ⟨π, fun h => hσ ((CG.isUnitary_mk π).2 (isUnitary_of_isNormalised h))⟩
end GlobalTheory.DiscSpec.Model
