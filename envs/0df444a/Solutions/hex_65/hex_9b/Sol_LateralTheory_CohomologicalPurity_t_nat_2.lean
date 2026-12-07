-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.t_nat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:36.845937+00:00
-- url     : https://prove2.me/submissions/d8e03e29-15a0-408a-8840-a84e0897e4f8

import Definitions.hex_fa.hex_7d.Def_Development_EtaleCohomology_CohomologicalPurity_EtalePurityContinuityOffClosedOfLocalAndChase
import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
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
open LateralTheory LateralTheory.CohomologicalPurity
variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (I1 I2 : Ideal A) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
theorem solution {j k : J} (f : j ⟶ k) : D.map f ≫ t.app k = t.app j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
