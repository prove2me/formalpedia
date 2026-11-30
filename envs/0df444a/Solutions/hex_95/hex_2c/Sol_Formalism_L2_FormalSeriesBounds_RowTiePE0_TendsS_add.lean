-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePE0.TendsS.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:22:19.656284+00:00
-- url     : https://prove2.me/submissions/9ed586d3-44ff-4ffe-8193-0fb283f5c5af

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add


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
variable {C : Type} [Field C] {V : VF C} {σ : Type}
namespace Formalism.L2.FormalSeriesBounds.RowTiePE0
namespace TendsS
theorem _root_.solution {f g : ℕ → MvPowerSeries σ C} {F G : MvPowerSeries σ C} (hf : TendsS V f F)
    (hg : TendsS V g G) : TendsS V (fun n => f n + g n) (F + G) := by
  intro μ
  simpa only [map_add] using (hf μ).add (hg μ)
end TendsS
end Formalism.L2.FormalSeriesBounds.RowTiePE0
