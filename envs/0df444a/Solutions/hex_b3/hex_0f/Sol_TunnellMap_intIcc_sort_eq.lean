-- Prove2me | solution 1 for TunnellMap.intIcc_sort_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:52:59.722982+00:00
-- url     : https://prove2.me/submissions/d7c47490-865e-4b83-a899-1659b1a640f1

import Definitions.hex_74.hex_69.Def_TunnellMap_KernelArith
import Definitions.hex_26.hex_ba.Def_TunnellMap_BlockGeneratorCorrect
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Theorems.hex_a8.hex_6c.Thm_TunnellMap_mem_intIccL
import Theorems.hex_3c.hex_2b.Thm_TunnellMap_intIccL_pairwise_lt
import Theorems.hex_16.hex_65.Thm_TunnellMap_Finset_sort_eq_of_sorted_lt


set_option autoImplicit true
open TunnellMap
open OrderedGenerator
namespace TunnellMap
theorem _root_.solution (lo hi : ℤ) : (intIcc lo hi).sort (· ≤ ·) = intIccL lo hi :=
  Finset.sort_eq_of_sorted_lt _ _ (intIccL_pairwise_lt lo hi) fun x => by
    rw [mem_intIccL, mem_intIcc]
end TunnellMap
