-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PCard.finrank_M
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:12:42.705615+00:00
-- url     : https://prove2.me/submissions/c3580c52-6d51-4e55-b706-70533d565923

import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Theorems.hex_2b.hex_7e.Thm_Formalism_MainNotions_G_CmpJ_PCard_noZero_fac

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
theorem _root_.solution [IsFractionRing G.O G.Kf] (hf : ∀ a, Module.Finite G.O ((G.lev a).funMod G.P.HtupW)) :
    finrank G.O G.M = ∑ a, finrank G.O ((G.lev a).funMod G.P.HtupW) := by
  have := hf
  have := noZero_fac G
  have : ∀ a, Module.Free G.O ((G.lev a).funMod G.P.HtupW) := fun a => Module.free_of_finite_type_torsion_free'
  rw [(eM G).finrank_eq, Module.finrank_pi_fintype]
end Formalism.MainNotions.G.CmpJ.PCard
