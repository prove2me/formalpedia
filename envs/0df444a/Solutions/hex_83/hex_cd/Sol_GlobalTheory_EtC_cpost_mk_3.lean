-- Prove2me | solution 3 for GlobalTheory.EtC.cpost_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:12:35.737559+00:00
-- url     : https://prove2.me/submissions/7aacc5a9-1af1-4465-a1c4-e06221a1f818

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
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
open GlobalTheory GlobalTheory.EtC
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] {K L M : CochainComplex C ℤ} {m n k : ℤ}
theorem solution (a : Cocycle K L m) (b : Cocycle L M n) (h : m + n = k) :
    cpost K b m k h (CohomologyClass.mk a) = CohomologyClass.mk (zcomp a b h) := by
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
  | (try unfold cpost; try unfold CohomologyClass.mk; try unfold zcomp; first | rfl | ring | abel | norm_num | simp_all | grind)
