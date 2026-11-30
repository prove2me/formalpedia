-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.alphaMax_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:34:35.795291+00:00
-- url     : https://prove2.me/submissions/1504c35d-ed82-4a55-a72e-f97260b40cbb

import Definitions.hex_28.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_4a.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GainBoundAt
import Theorems.hex_53.hex_c0.Thm_Formalism_MainNotions_Pf14_Qj_le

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
    (hr : 1 ≤ r) (p : ℕ) (hp : 1 ≤ p) (k : ℕ) : alphaMax p F k ≤ 1 + r * k * p ^ G' := by
  unfold alphaMax
  apply Finset.sup_le
  intro j _
  have hQ := Qj_le hF hr p hp (j : ℤ)
  show (if (j : ℤ) = 0 then 1 else 0) + r * (k - r) * (Qj F p (j : ℤ) - 1) ≤ 1 + r * k * p ^ G'
  have h1 : (if (j : ℤ) = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h2 : r * (k - r) * (Qj F p (j : ℤ) - 1) ≤ r * k * p ^ G' :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (le_trans (Nat.sub_le _ _) hQ)
  exact Nat.add_le_add h1 h2
end Formalism.MainNotions.Pf14
