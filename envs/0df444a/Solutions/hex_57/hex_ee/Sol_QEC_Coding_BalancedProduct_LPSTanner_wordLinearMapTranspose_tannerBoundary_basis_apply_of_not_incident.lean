-- Prove2me | solution 1 for QEC.Coding.BalancedProduct.LPSTanner.wordLinearMapTranspose_tannerBoundary_basis_apply_of_not_incident
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T07:40:30.01965+00:00
-- url     : https://prove2.me/submissions/bf88cf3d-b1f6-451a-8be9-5499dbebd5ce

import Definitions.hex_47.hex_fe.Def_QEC_Coding_BalancedProduct_GVPlus
import Definitions.hex_cb.hex_84.Def_QEC_Coding_BalancedProduct_LPSGraph
import Definitions.hex_48.hex_79.Def_QEC_Coding_BalancedProduct_TannerExpansion
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.Units
import Definitions.hex_7e.hex_fa.Def_QEC_Coding_BalancedProduct_LPSTanner
import Theorems.hex_35.hex_f0.Thm_QEC_Coding_BalancedProduct_LPSTanner_checkBlock_basis_of_ne
import Theorems.hex_a5.hex_ef.Thm_QEC_Coding_BalancedProduct_LPSTanner_wordLinearMapTranspose_tannerBoundary_apply

set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.LPSTanner
open Classical
open GVPlus LPSGenerators LPSGraph
attribute [local instance] QEC.Coding.BalancedProduct.LPSTanner.edge401Fintype
namespace QEC.Coding.BalancedProduct.LPSTanner
theorem _root_.solution
    (q : ℕ) [Fact q.Prime]
    (hq40 : 40 < q)
    (hq : legendreSym q 401 = -1)
    (g : Vertex401 q) (j : Fin 200)
    (e : Edge401 q hq) (hg : g ∉ e.1) :
    wordLinearMapTranspose (tannerBoundary q hq40 hq)
      (canonicalBasisWord (g, j)) e = 0 := by
  classical
  rw [wordLinearMapTranspose_tannerBoundary_apply]
  apply Finset.sum_eq_zero
  intro w _hwUniv
  split_ifs with hw
  · have hwg : w ≠ g := by
      intro hwgeq
      exact hg (hwgeq ▸ hw)
    rw [checkBlock_basis_of_ne q g w j hwg]
    exact congrFun (wordLinearMapTranspose localParityCheck).map_zero _
  · rfl
end QEC.Coding.BalancedProduct.LPSTanner
