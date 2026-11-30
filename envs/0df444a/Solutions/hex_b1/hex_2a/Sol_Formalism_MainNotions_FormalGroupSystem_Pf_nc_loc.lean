-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nc_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:52:56.435235+00:00
-- url     : https://prove2.me/submissions/2c27cc57-77b0-413f-a318-c3c242dfa9be

import Definitions.hex_e4.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcModsub
import Definitions.hex_4d.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NumericalClosedOfNeed
import Theorems.hex_92.hex_83.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_growth_exclusion_sum_eq
import Theorems.hex_26.hex_5c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_excl
import Theorems.hex_db.hex_04.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_gU_eq
import Theorems.hex_aa.hex_f0.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_ties
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
open Classical
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (X : Formalism.MainNotions.G.Inst D L) (Y : Formalism.MainNotions.G.LatInst D) (K : Formalism.MainNotions.G.Consts) (hT : GatTies D)
    (hL : Formalism.MainNotions.G.LatTied hT X Y) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (t0 : Formalism.MainNotions.G.HH D)
    (ht0 : t0 ∈ Formalism.MainNotions.G.reps X (D.what₂.places.resChar w)) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) :
    nc_Loc D L X Y K hT u w hg t0 j := by
  obtain ⟨hal, hal0, hcap, hcap0⟩ := nc_ties X Y hT hL u w hg t0 ht0 j hj
  exact ⟨nc_gU_eq X Y hT hL u w hg t0 ht0 K j, growth_exclusion_sum_eq X Y hT hL u w hg t0 ht0 K j,
    hal, hal0, hcap, hcap0, fun s _ e he => nc_excl X Y hT hL u w hg t0 ht0 s e he⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
