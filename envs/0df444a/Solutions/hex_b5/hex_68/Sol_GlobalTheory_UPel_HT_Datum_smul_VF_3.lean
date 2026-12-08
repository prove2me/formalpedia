-- Prove2me | solution 3 for GlobalTheory.UPel.HT.Datum.smul_VF
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:42.73887+00:00
-- url     : https://prove2.me/submissions/43a4e593-8bfc-4d9e-8af4-cff7306cad82

import Mathlib
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemUQptsStarCIff
import Definitions.hex_7c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplittingFw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
theorem solution (x : D.F) (v : D.VF) :
    x • v = (((D.actF x : D.endO) : Module.End ℚ D.VQ) (v : D.VQ) : D.VF) := by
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
  | (try unfold D.VF; first | rfl | ring | abel | norm_num | simp_all | grind)
