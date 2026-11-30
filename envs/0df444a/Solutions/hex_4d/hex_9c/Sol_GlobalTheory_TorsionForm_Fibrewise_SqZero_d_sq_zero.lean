-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Fibrewise.SqZero.d_sq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:03:38.106692+00:00
-- url     : https://prove2.me/submissions/521a8255-0abf-4be4-b63a-d507c40e4702

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
import Definitions.hex_a8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDifferentialDualBasisCancel
import Theorems.hex_2f.hex_a1.Thm_GlobalTheory_TorsionForm_Fibrewise_SqZero_d10_d10_symm
import Theorems.hex_ea.hex_f8.Thm_GlobalTheory_TorsionForm_Fibrewise_SqZero_d01_d01_symm
import Theorems.hex_c1.hex_b6.Thm_GlobalTheory_TorsionForm_Fibrewise_SqZero_d01_d10_swap
import Theorems.hex_49.hex_26.Thm_GlobalTheory_TorsionForm_Fibrewise_SqZero_sum_sum_antisymm
import Theorems.hex_5f.hex_87.Thm_GlobalTheory_TorsionForm_Fibrewise_dBase_apply
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_TorsionForm_Pullback_Tensorial_wedge_anticomm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Fibrewise GlobalTheory.TorsionForm.Fibrewise.SqZero
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Fibrewise.SqZero
theorem _root_.solution (β : Fin n → E) (ψ : E → ℂ) (b : E) (w : Ext (n + n + g)) (hψ : ContDiff ℝ 2 ψ) :
    ∑ i, (dBase β (fun b' => d10 ψ b' (β i)) b (wedge (dt g i) w) +
      dBase β (fun b' => d01 ψ b' (β i)) b (wedge (dtb g i) w)) = 0 := by
  simp only [dBase_apply, ← Finset.sum_add_distrib]
  apply sum_sum_antisymm
  intro i j
  rw [GlobalTheory.TorsionForm.Pullback.Tensorial.wedge_anticomm (dt g i) (dt g j),
    GlobalTheory.TorsionForm.Pullback.Tensorial.wedge_anticomm (dtb g i) (dt g j),
    GlobalTheory.TorsionForm.Pullback.Tensorial.wedge_anticomm (dt g i) (dtb g j),
    GlobalTheory.TorsionForm.Pullback.Tensorial.wedge_anticomm (dtb g i) (dtb g j),
    d10_d10_symm ψ b hψ (β j) (β i), d01_d01_symm ψ b hψ (β j) (β i),
    d01_d10_swap ψ b hψ (β j) (β i), ← d01_d10_swap ψ b hψ (β i) (β j)]
  module
end GlobalTheory.TorsionForm.Fibrewise.SqZero
