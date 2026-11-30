-- Prove2me | solution 1 for FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.wt_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:06:50.012805+00:00
-- url     : https://prove2.me/submissions/d4f9cb3d-4062-4ce2-b728-9f69ec27e84f

import Mathlib
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FreeSingleHomotopyEquivDiscreteChains FreeSingleHomotopyEquivDiscreteChains.UpperTheory FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
open MeasureTheory
variable {ι : Type} [Fintype ι]
namespace FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
theorem _root_.solution (κ : ι → ℤ) (e : ℕ) {y : ι → ℂ} (hy : ∀ w, y w ≠ 0) : wt κ e y ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun w _ => by
    have h : (‖y w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hy w)
    exact mul_ne_zero (zpow_ne_zero _ (div_ne_zero (hy w) h)) (pow_ne_zero _ h)
end FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
