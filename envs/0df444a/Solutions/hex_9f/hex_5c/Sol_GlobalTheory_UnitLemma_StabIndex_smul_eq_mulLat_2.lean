-- Prove2me | solution 2 for GlobalTheory.UnitLemma.StabIndex.smul_eq_mulLat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:57.898782+00:00
-- url     : https://prove2.me/submissions/46783f58-44e3-46c2-a98f-310bd41deee2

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
