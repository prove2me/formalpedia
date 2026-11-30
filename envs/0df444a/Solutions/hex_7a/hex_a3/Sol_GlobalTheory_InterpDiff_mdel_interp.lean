-- Prove2me | solution 1 for GlobalTheory.InterpDiff.mdel_interp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:24.988704+00:00
-- url     : https://prove2.me/submissions/f2d931bd-9f20-4efc-9ea4-9302f4c4d44d

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_fb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedConnectionDifference
import Theorems.hex_2d.hex_8d.Thm_GlobalTheory_HermFrame_mdel_add
import Theorems.hex_4c.hex_04.Thm_GlobalTheory_HermFrame_mdel_neg
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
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
open GlobalTheory GlobalTheory.InterpDiff
namespace GlobalTheory.InterpDiff
theorem _root_.solution {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    {H₀ H : (ι → ℂ) → Matrix n n ℂ} {s : (ι → ℂ) → ℝ} {z : ι → ℂ}
    (h0 : MContDiffAt 1 H₀ z) (h1 : MContDiffAt 1 H z) (hs : DifferentiableAt ℝ s z) (ξ : ι → ℂ) :
    mdel (interp H₀ H s) z ξ = mdel H₀ z ξ + ((s z : ℂ) • (mdel H z ξ + -mdel H₀ z ξ) +
      GlobalTheory.del (fun x => (s x : ℂ)) z ξ • (H z + -H₀ z)) := by
  have hs' : DifferentiableAt ℝ (fun x => (s x : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hs
  have hd : MContDiffAt 1 (fun x => H x + -H₀ x) z := h1.add h0.neg
  have e := mdel_smul hs' hd ξ
  rw [mdel_add h1 h0.neg, mdel_neg] at e
  rw [← e]
  ext a b
  have e2 : (fun x => interp H₀ H s x a b) =
      fun x => H₀ x a b + (s x : ℂ) * ((H x + -H₀ x) a b) := by
    funext x
    simp only [interp, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    push_cast
    ring
  rw [mdel_apply, e2, GlobalTheory.del_add (h0.diff a b) (hs'.fun_mul (hd.diff a b))]
  rfl
end GlobalTheory.InterpDiff
