-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.dist_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:36:27.226457+00:00
-- url     : https://prove2.me/submissions/2b1c08a9-7474-43d0-a782-5db7137ba2d7

import Definitions.hex_28.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_4a.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GainBoundAt
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n']
namespace Formalism.MainNotions.Pf14
theorem _root_.solution {TT : Finset (Fin n')} {L₁ L₂ N₁ G' : ℕ} {F : Frames n' r} (hF : FramesOK TT L₁ L₂ N₁ G' F)
    (j x : ℤ) (hx : x ∈ F.letters j) : F.dist j x ≤ G' := by
  obtain ⟨_, _, hGap, _⟩ := hF
  have hx' := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
  have h1 := hGap j
  show (F.fr j (r - 1) - x).toNat ≤ G'
  omega
end Formalism.MainNotions.Pf14
