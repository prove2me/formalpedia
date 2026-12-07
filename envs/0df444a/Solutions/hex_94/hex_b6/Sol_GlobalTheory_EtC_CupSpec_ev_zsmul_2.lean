-- Prove2me | solution 2 for GlobalTheory.EtC.CupSpec.ev_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:05:12.990912+00:00
-- url     : https://prove2.me/submissions/f5402c92-edf7-40c5-b2de-a01132dc6c24

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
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
variable {E : Spc} {I : Cx R} {n : ℤ}
theorem solution (c : ℤ) (a : Cochain ((chains R).obj E) I n) (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0})
    (x : Sx E p U) : ev (c • a) p s h U x = c • ev a p s h U x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
