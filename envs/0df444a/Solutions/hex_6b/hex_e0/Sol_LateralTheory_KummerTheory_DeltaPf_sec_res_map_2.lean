-- Prove2me | solution 2 for LateralTheory.KummerTheory.DeltaPf.sec_res_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:32:00.46323+00:00
-- url     : https://prove2.me/submissions/24943220-6832-4b81-a7ed-76e9dae1831f

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_91.hex_18.Def_Development_EtaleCohomology_KummerTheory_DeltaPf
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
theorem solution {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (a : V ⟶ U) (x : Sec F U) :
    Sec.res a (Sec.map φ x) = Sec.map φ (Sec.res a x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
