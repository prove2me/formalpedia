-- Prove2me | solution 2 for LateralTheory.KummerTheory.ConeAlgPf.smap_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:32:58.793362+00:00
-- url     : https://prove2.me/submissions/80e462a4-2818-4abb-ae47-88bae5b2f588

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_a3.hex_52.Def_Development_EtaleCohomology_KummerTheory_ConeAlgPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ConeAlgPf
open LateralTheory.KummerTheory.LHCut
variable {Λ : Type} [CommRing Λ]
theorem solution {F G : Shv Λ} (φ : F ⟶ G) {U : Scheme.{0}} (c : ULift.{1} Λ) (a : Sec F U) :
    Sec.map φ (c • a) = c • Sec.map φ a := by 
  first | rfl | exact map_smul _ _ _ | (ext; rfl) | (ext _ _; rfl)
