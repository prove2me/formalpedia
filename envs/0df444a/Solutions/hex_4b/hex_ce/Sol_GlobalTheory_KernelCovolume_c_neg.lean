-- Prove2me | solution 1 for GlobalTheory.KernelCovolume.c_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:19:48.866635+00:00
-- url     : https://prove2.me/submissions/30bcfc94-9303-4849-84a8-aa27e77fcb8c

import Mathlib
import Definitions.hex_e4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeKernelOfSplitCentralOneParam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open GlobalTheory GlobalTheory.KernelCovolume
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace GlobalTheory.KernelCovolume
theorem _root_.solution {c : ℝ → G} (hca : ∀ x y, c (x + y) = c x * c y) (r : ℝ) : (c r)⁻¹ = c (-r) :=
  inv_eq_of_mul_eq_one_right (by rw [← hca, add_neg_cancel, c_zero hca])
end GlobalTheory.KernelCovolume
