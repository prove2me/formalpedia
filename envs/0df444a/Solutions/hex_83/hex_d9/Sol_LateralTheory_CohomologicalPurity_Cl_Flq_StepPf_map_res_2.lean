-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.map_res
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:52:49.097375+00:00
-- url     : https://prove2.me/submissions/815e6002-47ee-49e7-911e-4ad53014085a

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
variable {R : Type} [CommRing R]
theorem solution {F G : Shv R} (φ : F ⟶ G) {A B : Scheme.{0}} (f : A ⟶ B) (x : Sec F B) :
    Sec.map φ (Sec.res f x) = Sec.res f (Sec.map φ x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
