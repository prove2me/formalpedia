-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.Qj_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:25:56.100494+00:00
-- url     : https://prove2.me/submissions/13f25231-63d7-4ea1-b48c-836468c01ffd

import Definitions.hex_28.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_4a.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GainBoundAt
import Theorems.hex_c3.hex_46.Thm_Formalism_MainNotions_Pf14_fr_mono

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
    (hr : 1 ≤ r) (p : ℕ) (hp : 1 ≤ p) (j : ℤ) : Qj F p j ≤ p ^ G' := by
  obtain ⟨_, hV, hGap, _⟩ := hF
  have h1 := hGap (j + 1)
  rw [add_sub_cancel_right] at h1
  have h2 := fr_mono hV j (r - 1) (by omega)
  show p ^ (zF F (j + 1) - zF F j).toNat ≤ p ^ G'
  apply Nat.pow_le_pow_right hp
  show (F.fr (j + 1) (r - 1) - F.fr j (r - 1)).toNat ≤ G'
  omega
end Formalism.MainNotions.Pf14
