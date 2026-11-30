-- Prove2me | solution 1 for PalomarHS.main_result
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:07.140927+00:00
-- url     : https://prove2.me/submissions/b45851cb-4ad5-4099-a53e-369f1263dfbe

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Definitions.hex_f1.hex_44.Def_PalomarHS_Solution
import Theorems.hex_a4.hex_67.Thm_HsVirial_hardSphere_nbc_volume_identity_flat


set_option autoImplicit true
open PalomarHS
open HsVirial
open MeasureTheory
namespace PalomarHS
theorem _root_.solution
    {k d : Nat} (hk : 2 ≤ k) :
    let _ : NeZero k := ⟨by omega⟩
    (k.factorial : ℝ) *
        |hardSphereBk (k := k) (d := d)| =
      ∑ T ∈ treeUniverse (V := Fin k),
        hardSphereNBCVolumeFlat (k := k) (d := d) T := by
  exact hardSphere_nbc_volume_identity_flat hk
end PalomarHS
