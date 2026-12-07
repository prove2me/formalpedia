-- Prove2me | solution 2 for GlobalTheory.EtC.etFF_eq_toMorphismProperty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:15:14.662502+00:00
-- url     : https://prove2.me/submissions/e054b3f5-7f1d-4119-a5e6-33e700af04e1

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_21.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatRingHomBasicProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
theorem solution :
    EtFF = RingHom.toMorphismProperty (fun f => RingHom.Etale f ∧ RingHom.FaithfullyFlat f) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
