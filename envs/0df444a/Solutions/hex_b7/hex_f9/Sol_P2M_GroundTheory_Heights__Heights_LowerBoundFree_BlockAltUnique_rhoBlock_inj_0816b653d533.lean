-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_rhoBlock_inj_0816b653d533
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:17:08.118253+00:00
-- url     : https://prove2.me/submissions/d474932d-cabc-4d01-81c0-8b5c8ee1859f

import Mathlib
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique
import Theorems.hex_fe.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_rhoBlock_apply_66edfa951eb0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial Equiv
open GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
omit [DecidableEq Ψ]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
theorem _root_.solution (τ : Ψ) (i k : Fin N) (hik : ((i : ℕ) < j ↔ (k : ℕ) < j))
    (h : rhoBlock Ψ N j (τ, i) = rhoBlock Ψ N j (τ, k)) : i = k := by
  have := i.isLt
  have := k.isLt
  apply Fin.ext
  by_cases h1 : (i : ℕ) < j
  · have h2 : (k : ℕ) < j := hik.1 h1
    simp only [rhoBlock_apply, h1, h2, if_true] at h
    omega
  · have h2 : ¬ (k : ℕ) < j := fun h2 => h1 (hik.2 h2)
    simp only [rhoBlock_apply, h1, h2, if_false] at h
    omega
end GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
