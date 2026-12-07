-- Prove2me | solution 2 for ReciprocityTheory.MultiplicativeHeights.rotLIE_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:41:57.27705+00:00
-- url     : https://prove2.me/submissions/58d6d713-d244-4471-a47a-41942198a63a

import Definitions.hex_12.hex_4b.Def_ReciprocityTheory_SemistableReduction_SphereLogIntegrableStatement
import Definitions.hex_03.hex_fd.Def_ReciprocityTheory_SemistableReduction_SphereTorusC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open MeasureTheory Metric
open scoped Pointwise
theorem solution {n : ℕ} (u : Fin n → Circle) (x : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (rotLIE u x).ofLp j = (u j : ℂ) * x.ofLp j := by 
  rfl
