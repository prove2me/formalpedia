-- Prove2me | solution 1 for GroundTheory.PAdicHodge.continuous_extendOnClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T00:46:17.512033+00:00
-- url     : https://prove2.me/submissions/da8bbb22-b470-4b63-859e-a9543ca40d12

import Mathlib
import Definitions.hex_e1.hex_ec.Def_GroundTheory_PAdicHodge_GaloisOnCp
import Definitions.hex_a6.hex_44.Def_GroundTheory_PAdicHodge_NormalizedTraceClosure
import Theorems.hex_f1.hex_06.Thm_GroundTheory_PAdicHodge_uniformContinuous_extendOnClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open UniformSpace Topology Filter Set
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (E : IntermediateField ℚ_[p] (PadicAlgCl p))
variable (R : PadicAlgCl p → PadicAlgCl p)
variable {E R}
variable {c : ℝ} (hadd : ∀ y ∈ E, ∀ z ∈ E, R (y + z) = R y + R z)
  (hbound : ∀ y ∈ E, ‖R y‖ ≤ c * ‖y‖)
include hadd
include hbound
namespace GroundTheory.PAdicHodge
theorem _root_.solution : Continuous (extendOnClosure E R) :=
  (uniformContinuous_extendOnClosure hadd hbound).continuous
end GroundTheory.PAdicHodge
