-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PCard.finite_fac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:41:51.132294+00:00
-- url     : https://prove2.me/submissions/6f8ee790-2252-4b28-888e-5bb6df8780ea

import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Theorems.hex_56.hex_25.Thm_Formalism_MainNotions_G_CmpJ_PCard_fin_fac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms NumberField Module
variable {p : ℕ} (G : GAtP p)
namespace Formalism.MainNotions.G.CmpJ.PCard
theorem _root_.solution [Module.Finite G.O G.M] (a : G.comp) : Module.Finite G.O ((G.lev a).funMod G.P.HtupW) := by
  classical
  have : Module.Finite G.O ((b : G.comp) → (G.lev b).funMod G.P.HtupW) := Module.Finite.equiv (eM G)
  exact fin_fac (R := G.O) (φ := fun b => (G.lev b).funMod G.P.HtupW) a
end Formalism.MainNotions.G.CmpJ.PCard
