-- Prove2me | solution 1 for GlobalTheory.OddFrame.slash_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:22:06.510147+00:00
-- url     : https://prove2.me/submissions/a07f3a6c-8d5a-4b39-af5e-1fbe344554e2

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame
namespace GlobalTheory.OddFrame
theorem _root_.solution (k : ℤ) (f : ℍ → ℂ) (x : SL(2, ℤ)) : f ∣[k] (-x) = ((-1 : ℂ) ^ k) • f ∣[k] x := by
  ext τ
  simp only [Pi.smul_apply, ModularForm.SL_slash_apply, smul_eq_mul, ModularGroup.SL_neg_smul]
  have hd : denom ((-x : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = -denom (x : GL (Fin 2) ℝ) τ := by
    simp [denom]
    ring
  rw [hd]
  rcases Int.even_or_odd k with hk | hk
  · rw [hk.neg_one_zpow, hk.neg.neg_zpow]; ring
  · rw [hk.neg_one_zpow, hk.neg.neg_zpow]; ring
end GlobalTheory.OddFrame
