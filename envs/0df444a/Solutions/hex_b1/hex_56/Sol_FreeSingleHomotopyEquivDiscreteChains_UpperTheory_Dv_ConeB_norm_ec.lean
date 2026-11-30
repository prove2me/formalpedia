-- Prove2me | solution 1 for FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.norm_ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:04:53.630111+00:00
-- url     : https://prove2.me/submissions/5bd4f3e8-8275-474c-8894-5210176dfb16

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
theorem _root_.solution (x : ι → ℂ) : ‖ec x‖ = 1 := by
  rw [ec, Complex.norm_exp]
  simp
end FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
