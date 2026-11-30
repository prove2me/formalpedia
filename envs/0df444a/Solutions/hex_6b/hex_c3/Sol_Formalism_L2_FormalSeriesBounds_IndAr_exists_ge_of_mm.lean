-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.exists_ge_of_mm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:55:41.49175+00:00
-- url     : https://prove2.me/submissions/5d37a563-ce34-4da9-acf5-7b53dd49d730

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.IndAr
theorem _root_.solution {x : C} (h : V.MM x) : ∃ δ : ℝ, 0 < δ ∧ V.Ge δ x := by
  by_cases ht : V.v x = ⊤
  · refine ⟨1, one_pos, ?_⟩
    unfold VF.Ge
    rw [ht]
    exact le_top
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 ht
    unfold VF.MM at h
    rw [← hr] at h
    refine ⟨r, by exact_mod_cast h, ?_⟩
    unfold VF.Ge
    rw [← hr]
end Formalism.L2.FormalSeriesBounds.IndAr
