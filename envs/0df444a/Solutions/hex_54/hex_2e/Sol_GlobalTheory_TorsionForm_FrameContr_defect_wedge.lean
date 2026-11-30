-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FrameContr.defect_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:42:20.472267+00:00
-- url     : https://prove2.me/submissions/9f83ab14-8ad0-4f0f-85e6-90d29b85a712

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
import Theorems.hex_7c.hex_c1.Thm_GlobalTheory_TorsionForm_FrameContr_contr_wedge
import Theorems.hex_d6.hex_af.Thm_GlobalTheory_TorsionForm_FrameContr_contr_wedgeVec
import Theorems.hex_5a.hex_42.Thm_GlobalTheory_TorsionForm_FrameContr_defect_apply
import Theorems.hex_78.hex_1b.Thm_GlobalTheory_ExtFunctor_extMap_wedge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FrameContr
open GlobalTheory.ExtFunctor
variable {m : ℕ}
namespace GlobalTheory.TorsionForm.FrameContr
theorem _root_.solution {g : ℕ} (ψ : Matrix (Fin m) (Fin m) ℂ) (d : Fin m) (c : Fin g → ℂ)
    (x : Fin g → Fin m) (hs : ∀ i, ∑ a, c a * ψ i (x a) = if d = i then 1 else 0) (i : Fin m)
    (w : Ext m) : defect ψ d c x (wedge i w) = - wedgeVec (ψ i) (defect ψ d c x w) := by
  rw [defect_apply, defect_apply, contr_wedge, map_sub, map_smul, extMap_wedge, extMap_wedge]
  simp_rw [contr_wedgeVec, smul_sub, Finset.sum_sub_distrib, smul_smul]
  rw [← Finset.sum_smul, hs i, map_sub, map_sum]
  simp_rw [map_smul]
  abel
end GlobalTheory.TorsionForm.FrameContr
