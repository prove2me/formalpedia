-- Prove2me | solution 1 for P2M_Scott1980_Neighborhood_recDecidable__presentedIntervals_subset_11a708194dea
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:49:44.887301+00:00
-- url     : https://prove2.me/submissions/e26832d2-0bd3-43e8-9287-b60de4b8c394

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Theorems.hex_8d.hex_97.Thm_Scott1980_Neighborhood_primrec_diffCode
import Theorems.hex_17.hex_61.Thm_Scott1980_Neighborhood_recDecidable_presentedIntervals_nonempty
import Theorems.hex_fd.hex_74.Thm_Scott1980_Neighborhood_presentedIntervals_decodeQPairList_subset_iff
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_de.hex_eb.Thm_Domain_Recursive_REPred_of_iff
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_36.hex_11.Thm_Domain_Recursive_RecDecidable_not
import Theorems.hex_c2.hex_b0.Thm_Domain_Recursive_RecDecidable_of_iff


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution :
    RecDecidable₂ (fun c1 c2 =>
      presentedIntervals (decodeQPairList c1) ⊆ presentedIntervals (decodeQPairList c2)) := by
  unfold RecDecidable₂
  refine RecDecidable.of_iff (fun t => ?_)
    (recDecidable_presentedIntervals_nonempty.comp primrec_diffCode).not
  exact presentedIntervals_decodeQPairList_subset_iff t.unpair.1 t.unpair.2
end Scott1980.Neighborhood
