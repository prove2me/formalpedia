-- Prove2me | solution 1 for FD1D.SupplyConfiguration.selectedSupplyIndex_leaf_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:39:26.120828+00:00
-- url     : https://prove2.me/submissions/9e3c3e23-0031-4a05-aa69-65e8061ac9f5

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Theorems.hex_fd.hex_a8.Thm_FD1D_SupplyConfiguration_countState_apply
import Theorems.hex_7f.hex_d0.Thm_FD1D_SupplyConfiguration_representative_leaf
import Theorems.hex_0b.hex_ea.Thm_FD1D_DeletionRule_kernel_apply
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_b5.hex_75.Thm_FD1D_weightedLevel_zero
attribute [local simp] FD1D.DeletionRule.kernel_apply
attribute [local simp] FD1D.FiniteLaw.expect_const
attribute [local simp] FD1D.weightedLevel_zero


attribute [local simp] FD1D.SupplyConfiguration.countState_apply

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Set MeasureTheory
open FD1D.SupplyConfiguration
variable {L m : ℕ}
namespace FD1D.SupplyConfiguration
theorem _root_.solution
    (C : SupplyConfiguration L m) (q : DyadicMass L)
    (hq : q.IsProbability) (hsupport : C.Supports q)
    (fallback : Fin m) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hu0 : u ≠ 0) :
    C.leaf (C.selectedSupplyIndex q fallback u) = q.selectedIndex u := by
  have huPos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
  have huTotal : u ≤ q.total := by
    simpa [hq.total_eq_one] using hu.2
  have hinter := (q.selectedIndex_eq_iff_mem_massInterval hq.nonneg
    huPos huTotal (q.selectedIndex u)).mp rfl
  have hmass : 0 < q.leafMass (q.selectedIndex u) := by
    linarith [hinter.1, hinter.2]
  exact C.representative_leaf fallback (q.selectedIndex u)
    (hsupport _ hmass)
end FD1D.SupplyConfiguration
