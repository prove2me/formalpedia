-- Prove2me | solution 1 for FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.nm_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:59:58.511202+00:00
-- url     : https://prove2.me/submissions/fa910bd6-74c1-49ab-996f-6360bcc9b5f4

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
theorem _root_.solution (s t : ι → ℂ) : nm (s * t) = nm s * nm t := by
  simp only [nm, Pi.mul_apply, norm_mul, mul_pow, Finset.prod_mul_distrib]
end FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
