-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PRankGe.eqv_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:42:32.426138+00:00
-- url     : https://prove2.me/submissions/fddb56ed-d6b6-46de-948a-3c16c25dee0c

import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Definitions.hex_60.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_CompInjLocJ
import Definitions.hex_e1.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypRankGe
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PRankGe
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Module Formalism.MainNotions.G.CmpJ.PCard
open scoped TensorProduct
variable {p : ℕ} (H : GAtP p)
variable {Cl : Type} [Fintype Cl]
namespace Formalism.MainNotions.G.CmpJ.PRankGe
theorem _root_.solution {rep : Cl → H.comp × H.P.Tup} (hc : Cover H rep) {F : H.Fn} (hF : F ∈ Eqv H)
    (h0 : ∀ c, F (rep c).1 (rep c).2 = 0) : F = 0 := by
  funext a L
  by_cases hL : H.P.IsLatTup L
  · obtain ⟨c, γ, rfl, rfl⟩ := hc a L hL
    rw [(hF _).2.2 γ _, h0 c, map_zero, smul_zero]
    rfl
  · exact (hF a).2.1 L hL
end Formalism.MainNotions.G.CmpJ.PRankGe
