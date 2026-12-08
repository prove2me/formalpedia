-- Prove2me | solution 3 for GlobalTheory.CechDR.wedge_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:05:30.788204+00:00
-- url     : https://prove2.me/submissions/3cd0db4a-d0b6-4d0e-a693-12cc6a4c8d81

import Mathlib
import Definitions.hex_3b.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CrystallineConnectionFormCoboundaryZero
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneFormMapEqKaehlerDifferentialMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open KaehlerDifferential
open GlobalTheory GlobalTheory.CechDR
variable (R B : Type) [CommRing R] [CommRing B] [Algebra R B]
variable {R B}
theorem solution (r : R) (a b : Ω[B⁄R]) : wedge R B (r • a) b = r • wedge R B a b := by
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
  | (try unfold wedge; first | rfl | ring | abel | norm_num | simp_all | grind)
