-- Prove2me | solution 1 for PalomarHS.nbc_region_real_volume_le_fork_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:01:52.379861+00:00
-- url     : https://prove2.me/submissions/cf42a526-eb21-4716-9507-9800b30b0d4c

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Definitions.hex_f1.hex_44.Def_PalomarHS_Solution
import Theorems.hex_27.hex_ed.Thm_HsVirial_hardSphereNBCRegion_real_volume_le_forkFactor


set_option autoImplicit true
open PalomarHS
open HsVirial
open MeasureTheory
namespace PalomarHS
theorem _root_.solution
    {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    hardSphereNBCVolume (k := k) (d := 3) T ≤
      (17 / 32 : ℝ) ^ hardSphereNu T * hardSphereKappa ^ (k - 1) := by
  exact hardSphereNBCRegion_real_volume_le_forkFactor hT
end PalomarHS
