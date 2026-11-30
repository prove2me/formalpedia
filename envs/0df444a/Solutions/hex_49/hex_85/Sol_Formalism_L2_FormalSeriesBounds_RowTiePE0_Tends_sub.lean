-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePE0.Tends.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:29:07.022266+00:00
-- url     : https://prove2.me/submissions/23dcd2f7-f074-4461-a92b-50c0bdc520ea

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePE0
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.RowTiePE0
namespace Tends
theorem _root_.solution {s t : ℕ → C} {x y : C} (hs : Tends V s x) (ht : Tends V t y) :
    Tends V (fun n => s n - t n) (x - y) := by
  intro w
  obtain ⟨n1, h1⟩ := hs w
  obtain ⟨n2, h2⟩ := ht w
  refine ⟨max n1 n2, fun n hn => ?_⟩
  have e : x - y - (s n - t n) = (x - s n) - (y - t n) := by ring
  show V.Ge w (x - y - (s n - t n))
  rw [e]
  exact ge_sub_lemma_4 (h1 n (le_of_max_le_left hn)) (h2 n (le_of_max_le_right hn))
end Tends
end Formalism.L2.FormalSeriesBounds.RowTiePE0
