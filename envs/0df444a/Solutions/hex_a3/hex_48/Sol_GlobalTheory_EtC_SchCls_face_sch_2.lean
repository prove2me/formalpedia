-- Prove2me | solution 2 for GlobalTheory.EtC.SchCls.face_sch
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:47.291592+00:00
-- url     : https://prove2.me/submissions/04e508e7-66d2-4ac9-b885-6689de269ae9

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_64.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchClsCocycleSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SchCls
variable {R : Type} [CommRing R]
theorem solution {X U : Scheme.{0}} {p : ℕ} (x : Sx (sch.obj X) (p + 1) U) (i : Fin (p + 2)) : x.face i = x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
