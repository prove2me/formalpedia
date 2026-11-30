-- Prove2me | solution 1 for PalomarHS.close_pair_real_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:00:45.720837+00:00
-- url     : https://prove2.me/submissions/b93cb921-55f8-449b-9aba-a81d16b55fd6

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Definitions.hex_f1.hex_44.Def_PalomarHS_Solution
import Theorems.hex_2d.hex_aa.Thm_HsVirial_hardSphereClosePairRegion_real_volume


set_option autoImplicit true
open PalomarHS
open HsVirial
open MeasureTheory
namespace PalomarHS
theorem _root_.solution :
    (volume : Measure (HSPosition 3 × HSPosition 3)).real
        hardSphereClosePairRegion =
      5 * Real.pi ^ 2 / 6 := by
  exact hardSphereClosePairRegion_real_volume
end PalomarHS
