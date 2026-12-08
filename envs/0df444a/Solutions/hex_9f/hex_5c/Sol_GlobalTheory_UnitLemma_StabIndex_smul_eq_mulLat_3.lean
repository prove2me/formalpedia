-- Prove2me | solution 3 for GlobalTheory.UnitLemma.StabIndex.smul_eq_mulLat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:48.024482+00:00
-- url     : https://prove2.me/submissions/113b7082-1afa-4bc5-bd8d-7315f7ea2996

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_86.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfBetween
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
open scoped Pointwise
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.StabIndex
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A]
theorem solution (t : Aˣ) (L : Submodule O A) : t • L = mulLat O (t : A) L := by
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
