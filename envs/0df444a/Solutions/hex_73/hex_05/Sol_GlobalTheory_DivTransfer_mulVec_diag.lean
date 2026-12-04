-- Prove2me | solution 1 for GlobalTheory.DivTransfer.mulVec_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:24:44.123402+00:00
-- url     : https://prove2.me/submissions/c2029261-aa9f-4683-a80d-d59aa4bf9b22

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivAtSelfDualLatticeIffHasElementaryDivisors
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DivTransfer
open scoped Matrix
open Formalism.UG
variable {K : Type} [Field K] {n : ℕ} {O : Subring K}
namespace GlobalTheory.DivTransfer
theorem _root_.solution (g : Matrix (Fin n) (Fin n) K) (τ z : Fin n → K) :
    (g *ᵥ fun i => τ i * z i) = (g * Matrix.diagonal τ) *ᵥ z := by
  rw [← Matrix.mulVec_mulVec]
  congr 1
  exact funext fun i => (Matrix.mulVec_diagonal _ _ i).symm
end GlobalTheory.DivTransfer
