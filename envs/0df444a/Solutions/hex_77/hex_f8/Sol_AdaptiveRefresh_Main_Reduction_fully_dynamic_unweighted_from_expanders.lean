-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.fully_dynamic_unweighted_from_expanders
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T08:58:12.325128+00:00
-- url     : https://prove2.me/submissions/2699982b-3341-410d-a104-f1cbc737753b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_c7.hex_19.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_reduction_specifications
import Theorems.hex_f0.hex_ea.Thm_AdaptiveRefresh_Main_Reduction_bernstein59_dense_scheduler_from_expanders

set_option autoImplicit false

open AdaptiveRefresh.Main.Reduction

private theorem reduceLemma59
    (dense : bernsteinTheorem58 → DecrementalExpanderSparsification → DenseUnweightedScheduler) :
    bernsteinTheorem58 → DecrementalExpanderSparsification → FullyDynamicUnweighted :=
  fun decomposition decremental => scheduler_dense_reduction_specifications.1 (dense decomposition decremental)

theorem solution :
    bernsteinTheorem58 → DecrementalExpanderSparsification → FullyDynamicUnweighted :=
  reduceLemma59 bernstein59_dense_scheduler_from_expanders

#print axioms reduceLemma59
#print axioms solution
