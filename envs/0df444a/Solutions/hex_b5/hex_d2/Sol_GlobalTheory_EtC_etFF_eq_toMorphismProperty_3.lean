-- Prove2me | solution 3 for GlobalTheory.EtC.etFF_eq_toMorphismProperty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:35:05.873815+00:00
-- url     : https://prove2.me/submissions/aebfa87f-3613-46a0-81a5-e412b7a44ab4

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold EtFF; try unfold RingHom.toMorphismProperty; try unfold RingHom.Etale; first | rfl | ring | abel | norm_num | simp_all | grind)
