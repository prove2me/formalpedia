-- Prove2me | solution 1 for IxMeans.MeansTie.kap_gap_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:36:41.888281+00:00
-- url     : https://prove2.me/submissions/ab147170-ea23-4347-a349-c741f8810c0a

import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Definitions.hex_1e.hex_3f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_MeansTie
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply



set_option autoImplicit false
noncomputable section
open Finset
open IxMeans IxMeans.MeansTie
namespace IxMeans.MeansTie
theorem _root_.solution (N p k : ℕ) (h : k + 1 < N) (hk : k + 1 ≠ p) :
    kap N p ⟨k, by omega⟩ - kap N p ⟨k + 1, h⟩ = -2 := by
  unfold kap
  dsimp only
  split_ifs with h1 h2 h2
  · push_cast; ring
  · omega
  · omega
  · push_cast; ring
end IxMeans.MeansTie
