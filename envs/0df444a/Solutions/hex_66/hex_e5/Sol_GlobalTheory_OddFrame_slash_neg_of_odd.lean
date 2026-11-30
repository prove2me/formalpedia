-- Prove2me | solution 1 for GlobalTheory.OddFrame.slash_neg_of_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:54.87947+00:00
-- url     : https://prove2.me/submissions/b24fef2b-b610-4e71-b7b9-830569a35652

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Theorems.hex_a5.hex_9d.Thm_GlobalTheory_OddFrame_slash_neg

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
theorem _root_.solution {k : ℤ} (hk : Odd k) (f : ℍ → ℂ) (x : SL(2, ℤ)) : f ∣[k] (-x) = -(f ∣[k] x) := by
  rw [slash_neg, hk.neg_one_zpow, neg_one_smul]
end GlobalTheory.OddFrame
