-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevR.laurent_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:52:50.106781+00:00
-- url     : https://prove2.me/submissions/bf7856ca-95b8-47c9-85d2-12170f1a2f9e

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Theorems.hex_aa.hex_02.Thm_Formalism_MainNotions_UnusedSlot80_LevR_finsum_mem_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {R M : Type} [Field R] [AddCommGroup M] [Module R M]
namespace Formalism.MainNotions.UnusedSlot80.LevR
theorem _root_.solution (F : ℤ → Submodule R M) (hF : Monotone F) {f : ℤ → M} (hf : ∀ k, f k ∈ F k)
    (u : PowerSeries R) (k : ℤ) : ∑ᶠ j : ℕ, PowerSeries.coeff j u • f (k - j) ∈ F k :=
  finsum_mem_sub _ fun j => (F k).smul_mem _ (hF (by omega) (hf (k - j)))
end Formalism.MainNotions.UnusedSlot80.LevR
