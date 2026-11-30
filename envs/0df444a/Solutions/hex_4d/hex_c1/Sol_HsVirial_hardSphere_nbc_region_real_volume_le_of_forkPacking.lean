-- Prove2me | solution 1 for HsVirial.hardSphere_nbc_region_real_volume_le_of_forkPacking
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:07.653348+00:00
-- url     : https://prove2.me/submissions/cda1674f-2a99-4d48-a31f-48eb1f5e4f47

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Theorems.hex_14.hex_ac.Thm_HsVirial_hardSphereForkPackingBlockMap_mem_separatedBlockProductRegion
import Theorems.hex_cd.hex_24.Thm_HsVirial_measurePreserving_hardSphereForkPackingBlockMap
import Theorems.hex_79.hex_2c.Thm_HsVirial_hardSphere_nbc_region_real_volume_le_of_separatedBlockMap
import Theorems.hex_c7.hex_4f.Thm_HsVirial_hardSphere_nbc_region_subset_forkAvoidance
import Theorems.hex_d9.hex_35.Thm_HsVirial_hardSphere_nbc_region_subset_tree_region


set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P) :
    (volume : Measure (HardSphereConfiguration k 3)).real
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := 3)) T) ≤
      ((volume : Measure (HSPosition 3 × HSPosition 3)).real
          hardSphereSeparatedPairRegion) ^ P.card *
        hardSphereKappa ^ hardSphereForkPackingComplementCard hT hP := by
  apply hardSphere_nbc_region_real_volume_le_of_separatedBlockMap
    (φ := hardSphereForkPackingBlockMap hT hP)
    (measurePreserving_hardSphereForkPackingBlockMap hT hP)
  intro r hr
  exact hardSphereForkPackingBlockMap_mem_separatedBlockProductRegion hT hP
    (hardSphere_nbc_region_subset_tree_region hr)
    (hardSphere_nbc_region_subset_forkAvoidance hP hr)
end HsVirial
