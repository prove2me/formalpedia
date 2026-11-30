-- Prove2me | solution 1 for IxMeans.MeansTie.kap_anchor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:39:08.404949+00:00
-- url     : https://prove2.me/submissions/0519aebe-d287-4f38-b839-6261c628d64e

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
variable {Tau ι : Type} [Fintype Tau] [Fintype ι]
namespace IxMeans.MeansTie
theorem _root_.solution (N p A j : ℕ) (hA : A < N) (hp : p = A + 1 + j) :
    kap N p ⟨A, hA⟩ = (N : ℝ) - 1 - 2 * j := by
  unfold kap
  dsimp only
  rw [if_pos (by omega)]
  subst hp
  push_cast
  ring
end IxMeans.MeansTie
