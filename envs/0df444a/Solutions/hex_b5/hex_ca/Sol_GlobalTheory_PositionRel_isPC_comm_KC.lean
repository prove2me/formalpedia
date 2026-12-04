-- Prove2me | solution 1 for GlobalTheory.PositionRel.isPC_comm_KC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:22:56.941155+00:00
-- url     : https://prove2.me/submissions/d2fd63bf-3e17-4844-a74a-5510c6387f88

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_f5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStepFromSectionKernel
import Theorems.hex_db.hex_4e.Thm_P2M_GlobalTheory_PositionRel_sameBlock_symm__e2acd6b4a8f2
import Theorems.hex_b5.hex_ab.Thm_P2M_GlobalTheory_PositionRel_sameBlock_trans__52fe5c154d38

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.PositionRel
variable {R S : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.PositionRel
theorem _root_.solution {Z X : Mat R S} (hZ : IsKC Z) (hX : IsPC X) : IsPC (Z * X - X * Z) := by
  intro u v huv
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have e1 : ∑ w, Z u w * X w v = 0 := Finset.sum_eq_zero fun w _ => by
    by_cases huw : sameBlock u w
    · rw [hX w v (sameBlock_trans' (sameBlock_symm' huw) huv), mul_zero]
    · rw [hZ u w huw, zero_mul]
  have e2 : ∑ w, X u w * Z w v = 0 := Finset.sum_eq_zero fun w _ => by
    by_cases huw : sameBlock u w
    · rw [hX u w huw, zero_mul]
    · rw [hZ w v (fun h => huw (sameBlock_trans' huv (sameBlock_symm' h))), mul_zero]
  rw [e1, e2, sub_zero]
end GlobalTheory.PositionRel
