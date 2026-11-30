-- Prove2me | solution 1 for GlobalTheory.T.exists_lift_geometricPoint_of_faithfullyFlat_finiteType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:24:33.666824+00:00
-- url     : https://prove2.me/submissions/1689d3b8-fe08-4d0e-b5f2-566752072ec4

import Mathlib
import Definitions.hex_dd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftGeometricPointOfFaithfullyFlatFiniteTy
import Mathlib
import Definitions.hex_e2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftGeometricPointOfFaithfullyFlatFiniteTyStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B], Module.FaithfullyFlat A B →
    Algebra.FiniteType A B → ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : A →+* k),
    ∃ φ' : B →+* k, φ'.comp (algebraMap A B) = φ := by
  first | exact @GlobalTheory.GeomPointLift.exists_lift | exact GlobalTheory.GeomPointLift.exists_lift | (intros; apply GlobalTheory.GeomPointLift.exists_lift <;> assumption)
end _root_.GlobalTheory.T
