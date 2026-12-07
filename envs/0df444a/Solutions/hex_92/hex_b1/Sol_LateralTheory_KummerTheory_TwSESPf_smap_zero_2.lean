-- Prove2me | solution 2 for LateralTheory.KummerTheory.TwSESPf.smap_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:03:46.705736+00:00
-- url     : https://prove2.me/submissions/3bac1d78-7a9b-4dda-8649-c30674847ff1

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_7c.hex_6f.Def_Development_EtaleCohomology_KummerTheory_TwSESPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.TwSESPf
open LateralTheory.KummerTheory.BockCut
theorem solution {R : Type} [CommRing R] {F G : Shv R} {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (0 : F ⟶ G) x = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
