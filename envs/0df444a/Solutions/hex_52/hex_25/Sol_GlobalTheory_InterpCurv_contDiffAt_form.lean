-- Prove2me | solution 1 for GlobalTheory.InterpCurv.contDiffAt_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:06.880953+00:00
-- url     : https://prove2.me/submissions/53f42103-79ed-4e4d-9246-9a7d8fc44e52

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_fe.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdbarFormInterpolatedHermitian
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpCurv
variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
namespace GlobalTheory.InterpCurv
theorem _root_.solution {k : WithTop ℕ∞} {H : (ι → ℂ) → Matrix n n ℂ} {z : ι → ℂ}
    (h : MContDiffAt k H z) (v w : n → ℂ) : ContDiffAt ℝ k (fun x => form (H x) v w) z := by
  simp only [form_eq_sum]
  exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
    (contDiffAt_const.mul (h a b)).mul contDiffAt_const
end GlobalTheory.InterpCurv
