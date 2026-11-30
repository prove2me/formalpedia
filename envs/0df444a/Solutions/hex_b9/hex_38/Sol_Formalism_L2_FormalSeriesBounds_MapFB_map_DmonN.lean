-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MapFB.map_DmonN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T01:20:58.633185+00:00
-- url     : https://prove2.me/submissions/4fc4de1f-de9e-4b3e-9623-50261960aca6

import Definitions.hex_62.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieDesc
import Definitions.hex_c4.hex_64.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGaugeMapSt
import Definitions.hex_69.hex_b1.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePNabMapSt
import Theorems.hex_a8.hex_79.Thm_Formalism_L2_FormalSeriesBounds_MapFB_map_iter_DofN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.MapFB
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
variable {K C : Type} [Field K] [Field C] (φ : K →+* C) {d : ℕ}
namespace Formalism.L2.FormalSeriesBounds.MapFB
theorem _root_.solution (F : Fin d → PS K 2 d) {n : ℕ} {ι : Type} [Fintype ι] (cp : ι → Fin n)
    (u : ι → Fin d → K) (m : ι →₀ ℕ) (f : PS K n d) :
    MvPowerSeries.map φ (DmonN F cp u m f) =
      DmonN (fun j => MvPowerSeries.map φ (F j)) cp (fun l i => φ (u l i)) m (MvPowerSeries.map φ f) := by
  unfold DmonN
  induction (Finset.univ : Finset ι).toList with
  | nil => rfl
  | cons l L ih => rw [List.foldr_cons, List.foldr_cons, map_iter_DofN, ih]
end Formalism.L2.FormalSeriesBounds.MapFB
