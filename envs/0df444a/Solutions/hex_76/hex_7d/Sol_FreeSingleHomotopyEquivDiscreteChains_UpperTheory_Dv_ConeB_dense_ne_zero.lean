-- Prove2me | solution 1 for FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.dense_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:07:28.729674+00:00
-- url     : https://prove2.me/submissions/ccc0f05d-399f-45db-b560-35add56b689e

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
omit [Fintype ι]
namespace FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
theorem _root_.solution : Dense {s : ι → ℂ | ∀ w, s w ≠ 0} := by
  have h := dense_pi (ι := ι) (α := fun _ => ℂ) (s := fun _ => ({0}ᶜ : Set ℂ)) Set.univ fun _ _ => dense_compl_singleton 0
  convert h using 1
  ext s
  simp [Set.mem_pi]
end FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
