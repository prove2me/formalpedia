-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.tailShiftPreimageComplEqV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:04:24.02756+00:00
-- url     : https://prove2.me/submissions/7160894b-c8cc-4615-bd5e-8e92a231a4ae

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) (S : Set (NNReal × ExcursionMarkV2)) :
    ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' Sᶜ = (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' S)ᶜ)) := by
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
  | (try unfold ExcursionMarkV2; first | rfl | ring | abel | norm_num | simp_all | grind)
