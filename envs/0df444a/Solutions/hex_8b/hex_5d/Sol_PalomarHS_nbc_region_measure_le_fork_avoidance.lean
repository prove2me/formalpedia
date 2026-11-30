-- Prove2me | solution 1 for PalomarHS.nbc_region_measure_le_fork_avoidance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:10.146602+00:00
-- url     : https://prove2.me/submissions/2daa5ed5-4ad0-4625-b9fc-bcc5770a0c33

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Definitions.hex_f1.hex_44.Def_PalomarHS_Solution
import Theorems.hex_d9.hex_da.Thm_HsVirial_hardSphere_nbc_region_measure_le_forkAvoidance


set_option autoImplicit true
open PalomarHS
open HsVirial
open MeasureTheory
namespace PalomarHS
theorem _root_.solution
    {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hP : hardSphereForkPacking T P) :
    (volume : Measure (HardSphereConfiguration k 3))
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := 3)) T) ≤
      volume (hardSphereForkAvoidanceRegion T P) := by
  exact hardSphere_nbc_region_measure_le_forkAvoidance hP
end PalomarHS
