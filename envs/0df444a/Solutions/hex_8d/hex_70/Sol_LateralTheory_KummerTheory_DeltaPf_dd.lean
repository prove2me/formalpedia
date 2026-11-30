-- Prove2me | solution 1 for LateralTheory.KummerTheory.DeltaPf.dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:35:56.551707+00:00
-- url     : https://prove2.me/submissions/fe6379d7-3b55-4f7a-9468-adba5683e1e9

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_91.hex_18.Def_Development_EtaleCohomology_KummerTheory_DeltaPf
import Theorems.hex_e1.hex_8b.Thm_LateralTheory_KummerTheory_DeltaPf_sec_map_comp
import Theorems.hex_22.hex_88.Thm_LateralTheory_KummerTheory_DeltaPf_sec_map_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DeltaPf
open LateralTheory.KummerTheory LateralTheory.KummerTheory.ContCut
variable {R : Type} [CommRing R]
namespace LateralTheory.KummerTheory.DeltaPf
theorem _root_.solution (I : Cx R) (i j k : ℤ) {U : Scheme.{0}} (x : Sec (I.X i) U) :
    Sec.map (I.d j k) (Sec.map (I.d i j) x) = 0 := by
  rw [← sec_map_comp, I.d_comp_d, sec_map_zero]
end LateralTheory.KummerTheory.DeltaPf
