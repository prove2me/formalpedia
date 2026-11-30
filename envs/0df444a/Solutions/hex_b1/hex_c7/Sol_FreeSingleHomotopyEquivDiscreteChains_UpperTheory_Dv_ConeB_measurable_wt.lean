-- Prove2me | solution 1 for FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.measurable_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:59:55.519285+00:00
-- url     : https://prove2.me/submissions/c3ed1a5c-e95e-429f-b4e3-1c38c8999c77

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
theorem _root_.solution (κ : ι → ℤ) (e : ℕ) : Measurable (wt κ e) := by
  unfold wt
  refine Finset.measurable_prod _ fun w _ => ?_
  have h : Measurable fun s : ι → ℂ => (‖s w‖ : ℂ) := Complex.measurable_ofReal.comp (measurable_pi_apply w).norm
  exact (((measurable_pi_apply w).div h).pow_const _).mul (h.pow_const _)
end FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
