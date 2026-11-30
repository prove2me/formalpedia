-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePE0.Tends.ge0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:51:38.270097+00:00
-- url     : https://prove2.me/submissions/f06661a9-86db-4dd6-b360-c5cd0ab9be15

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
theorem _root_.solution {s : ℕ → C} {x : C} (h : Tends V s x) (hs : ∀ n, V.Ge 0 (s n)) : V.Ge 0 x := by
  obtain ⟨n0, hn⟩ := h 0
  have h1 := ge_add_lemma_2 (hn n0 le_rfl) (hs n0)
  rwa [sub_add_cancel] at h1
end Tends
end Formalism.L2.FormalSeriesBounds.RowTiePE0
