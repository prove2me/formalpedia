-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.geC_mul_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:56:45.413785+00:00
-- url     : https://prove2.me/submissions/a9824f1b-0570-4d20-a4fc-8272a2fdaf1e

import Definitions.hex_16.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PlaceB
import Definitions.hex_cb.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DescentCore
import Definitions.hex_cb.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ValuationBoundAdd
import Theorems.hex_2f.hex_6b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_pKc_ne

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
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {x y : Y.Kc} {g : ℝ} (k : ℤ) (hx : Y.geC x g) (hy : y * (p : Y.Kc) ^ k ∈ Y.Oc) :
    Y.geC (y * x) (g - k) := by
  intro a b hb hab
  have hp := pKc_ne Y
  have hx' := hx (a + k * b) b hb (by push_cast; nlinarith)
  have e : (y * x) ^ b * (p : Y.Kc) ^ (-a) =
      (y * (p : Y.Kc) ^ k) ^ b * (x ^ b * (p : Y.Kc) ^ (-(a + k * b))) := by
    have h1 : (p : Y.Kc) ^ (-a) = ((p : Y.Kc) ^ k) ^ b * (p : Y.Kc) ^ (-(a + k * b)) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hp]
      congr 1
      ring
    rw [h1]
    ring
  rw [e]
  exact Y.Oc.mul_mem (Y.Oc.pow_mem hy _) hx'
end Formalism.MainNotions.FormalGroupSystem.Pf
