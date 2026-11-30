-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz.cs_pd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:12.807432+00:00
-- url     : https://prove2.me/submissions/1a20e60a-8675-48d3-9310-037918495dcb

import Mathlib
import Definitions.hex_f5.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_DotVecMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : P.PosDef) (a b : ι → ℂ) :
    ‖star a ⬝ᵥ (P *ᵥ b)‖ ^ 2 ≤ (star a ⬝ᵥ (P *ᵥ a)).re * (star b ⬝ᵥ (P *ᵥ b)).re := by
  let _ := P.toSeminormedAddCommGroup hP.posSemidef
  let _ := P.toInnerProductSpace hP.posSemidef
  have cs := inner_mul_inner_self_le (𝕜 := ℂ) a b
  have e1 : (inner ℂ a b : ℂ) = star a ⬝ᵥ (P *ᵥ b) := by
    change (P *ᵥ b) ⬝ᵥ star a = _
    rw [dotProduct_comm]
  have e2 : (inner ℂ b a : ℂ) = star (star a ⬝ᵥ (P *ᵥ b)) := by
    rw [← e1]; exact (inner_conj_symm (𝕜 := ℂ) b a).symm
  have e3 : (inner ℂ a a : ℂ) = star a ⬝ᵥ (P *ᵥ a) := by
    change (P *ᵥ a) ⬝ᵥ star a = _
    rw [dotProduct_comm]
  have e4 : (inner ℂ b b : ℂ) = star b ⬝ᵥ (P *ᵥ b) := by
    change (P *ᵥ b) ⬝ᵥ star b = _
    rw [dotProduct_comm]
  rw [e1, e2, e3, e4, norm_star] at cs
  simp only [RCLike.re_to_complex] at cs
  rw [sq]
  exact cs
end PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz
