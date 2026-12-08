-- Prove2me | solution 3 for GlobalTheory.EtC.MuTw.etaS_res
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:55:48.131291+00:00
-- url     : https://prove2.me/submissions/91d1cbae-eb73-4bf8-8eac-35196f6d85fc

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_0c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveMultiplicativeGroupSectionsUnits
import Definitions.hex_54.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuValInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.MuTw
variable (q : ℕ) [NeZero q]
theorem solution {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec (tw q 1) U) :
    Sec.map (etaS q) (Sec.res g x) = Sec.res g (Sec.map (etaS q) x) := by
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
  | (try unfold Sec.map; try unfold etaS; try unfold Sec.res; first | rfl | ring | abel | norm_num | simp_all | grind)
