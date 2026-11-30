-- Prove2me | solution 1 for GlobalTheory.InterpCurv.weightBound_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:33:41.538735+00:00
-- url     : https://prove2.me/submissions/b4977a9e-d3b8-4537-ab42-c1439c4dee51

import Mathlib
import Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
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
open GlobalTheory.HermFrame
noncomputable section
open GlobalTheory GlobalTheory.InterpCurv
namespace GlobalTheory.InterpCurv
theorem _root_.solution {ι : Type} [Fintype ι] (K Cμ : ℝ) (U : Set (ι → ℂ))
    (r : (ι → ℂ) → ℝ) (G : (ι → ℂ) → Matrix ι ι ℂ) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    WeightBound K Cμ U r (fun _ => c) G := by
  intro z _
  refine ⟨hc.1, hc.2, fun ξ => Or.inl ⟨?_, ?_⟩⟩
  · simp [del, linPart_apply]
  · have h : (dbar fun _ : ι → ℂ => ((c : ℝ) : ℂ)) = fun _ => 0 := by
      funext x; ext v; simp [dbar, antilinPart_apply]
    simp only [leviForm, ddbar, h]
    simp [del, linPart_apply]
end GlobalTheory.InterpCurv
