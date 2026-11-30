-- Prove2me | solution 1 for GlobalTheory.InterpCurv.ddbar_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:14.305252+00:00
-- url     : https://prove2.me/submissions/c004bb60-645e-43df-8659-2fd1ecfeb137

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_fe.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdbarFormInterpolatedHermitian
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_e7.hex_13.Thm_GlobalTheory_dbar_mul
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
namespace GlobalTheory.InterpCurv
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {f g : E → ℂ} {z : E} (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g z) (ξ η : E) :
    ddbar (fun x => f x * g x) z ξ η = f z * ddbar g z ξ η + del f z ξ * dbar g z η
      + del g z ξ * dbar f z η + g z * ddbar f z ξ η := by
  have hfg : ContDiffAt ℝ 2 (fun x => f x * g x) z := hf.mul hg
  have hf1 : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt two_ne_zero
  have hg1 : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ g x :=
    (hg.eventually (by simp)).mono fun x hx => hx.differentiableAt two_ne_zero
  have he : (fun x => dbar (fun y => f y * g y) x η) =ᶠ[𝓝 z]
      fun x => f x * dbar g x η + dbar f x η * g x := by
    filter_upwards [hf1, hg1] with x h1 h2
    exact dbar_mul h1 h2 η
  have df : DifferentiableAt ℝ f z := hf.differentiableAt two_ne_zero
  have dg : DifferentiableAt ℝ g z := hg.differentiableAt two_ne_zero
  have dgb := differentiableAt_dbar_apply hg η
  have dfb := differentiableAt_dbar_apply hf η
  rw [ddbar_eq_del_dbar hfg, del_congr he, del_add (df.fun_mul dgb) (dfb.fun_mul dg),
    ContinuousLinearMap.add_apply, del_mul df dgb, del_mul dfb dg,
    ← ddbar_eq_del_dbar hg, ← ddbar_eq_del_dbar hf]
  ring
end GlobalTheory.InterpCurv
