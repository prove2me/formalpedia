-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_locally_kummer_roots_of_units_of_invertible_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:06:18.002647+00:00
-- url     : https://prove2.me/submissions/d23bb87b-958c-432e-9651-48d0aa7020b1

import Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
import Definitions.hex_9b.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder
import Theorems.hex_28.hex_a1.Thm_LateralTheory_EtaleFoundations_PrimLocKumPf_mono_kum
import Theorems.hex_8b.hex_7b.Thm_LateralTheory_EtaleFoundations_PrimLocKumPf_pt
import Theorems.hex_05.hex_1d.Thm_LateralTheory_EtaleFoundations_etale_sheaf_section_locally_iff_of_presheaf_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleLocallyKummerRootsOfUnits := by
  intro q _ U hq u
  rw [LateralTheory.EtaleFoundations.etale_sheaf_section_locally_iff_of_presheaf_facts U _ (LateralTheory.EtaleFoundations.PrimLocKumPf.mono_kum q u)]
  exact LateralTheory.EtaleFoundations.PrimLocKumPf.pt q U hq u
end LateralTheory.EtaleFoundations
