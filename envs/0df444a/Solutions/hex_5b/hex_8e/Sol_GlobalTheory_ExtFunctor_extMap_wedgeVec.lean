-- Prove2me | solution 1 for GlobalTheory.ExtFunctor.extMap_wedgeVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:42:19.617327+00:00
-- url     : https://prove2.me/submissions/45ddc989-f967-4ac1-8fcf-7bdfe4a9f83e

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Theorems.hex_c1.hex_ec.Thm_GlobalTheory_ExtFunctor_wedgeVec_apply
import Theorems.hex_78.hex_1b.Thm_GlobalTheory_ExtFunctor_extMap_wedge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExtFunctor
variable {m : ℕ}
namespace GlobalTheory.ExtFunctor
theorem _root_.solution (φ ψ : Matrix (Fin m) (Fin m) ℂ) (a : Fin m) (x : Ext m) :
    extMap φ (wedgeVec (ψ a) x) = wedgeVec ((ψ * φ) a) (extMap φ x) := by
  rw [wedgeVec_apply, map_sum]
  simp_rw [map_smul, extMap_wedge, wedgeVec_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_smul]
end GlobalTheory.ExtFunctor
