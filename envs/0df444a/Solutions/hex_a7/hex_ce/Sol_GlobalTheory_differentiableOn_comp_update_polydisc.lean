-- Prove2me | solution 1 for GlobalTheory.differentiableOn_comp_update_polydisc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:37:43.440054+00:00
-- url     : https://prove2.me/submissions/b9dbc34b-0ede-436a-a6af-01eb8fe67bf7

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
import Theorems.hex_03.hex_00.Thm_GlobalTheory_update_mem_polydisc
import Theorems.hex_0d.hex_d7.Thm_GlobalTheory_HasLogGrowth_comp
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_IsLogBoundedScalar_comp
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_IsLogBounded_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open Filter Metric Function
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ}
namespace GlobalTheory
theorem _root_.solution {f : (ι → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (univ.pi fun j => ball 0 (r j))) (i : ι) {z : ι → ℂ}
    (hz : z ∈ univ.pi fun j => ball (0 : ℂ) (r j)) :
    DifferentiableOn ℂ (fun t => f (update z i t)) (ball 0 (r i)) :=
  hf.comp (fun t _ => (hasDerivAt_update z i t).differentiableAt.differentiableWithinAt)
    fun _ ht => update_mem_polydisc hz ht
end GlobalTheory
