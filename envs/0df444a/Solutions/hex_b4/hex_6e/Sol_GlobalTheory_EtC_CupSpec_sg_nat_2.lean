-- Prove2me | solution 2 for GlobalTheory.EtC.CupSpec.sg_nat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:29.567189+00:00
-- url     : https://prove2.me/submissions/9caa7e95-8f3f-4721-a3d8-9965c2cea0d1

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
theorem solution (p : ℕ) : (-1 : ℤ) ^ p = sg p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
