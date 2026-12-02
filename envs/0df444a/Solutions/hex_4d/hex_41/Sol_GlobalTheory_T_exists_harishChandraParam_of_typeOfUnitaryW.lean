-- Prove2me | solution 1 for GlobalTheory.T.exists_harishChandraParam_of_typeOfUnitaryW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:08:40.11439+00:00
-- url     : https://prove2.me/submissions/4804bbbe-c088-4159-b3bb-91ef3ca02872

import Mathlib
import Definitions.hex_84.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHarishChandraParamOfTypeOfUnitaryW
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_db.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHarishChandraParamOfTypeOfUnitaryWStatement
import Theorems.hex_c2.hex_13.Thm_GlobalTheory_besType_hcParam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (u : ℕ → ℝ), Formalism.QuantumDeterminants.inWb k r z → 0 < Formalism.QuantumDeterminants.Tz k r z → Q.IsType k r z π u → ∃ u₀, PI.UpqRep.IsHCTypeW k r z u₀ π := by
  first | exact @GlobalTheory.besType_hcParam | exact GlobalTheory.besType_hcParam | (intros; apply GlobalTheory.besType_hcParam <;> assumption)
end _root_.GlobalTheory.T
