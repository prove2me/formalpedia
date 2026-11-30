-- Prove2me | solution 1 for greenPot_test
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:14:47.426188+00:00
-- url     : https://prove2.me/submissions/c7bee620-0527-4f19-a398-3d8e468baea1

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_7f.hex_e7.Thm_greenPot_eq_zero_of_norm_eq_one
public import Theorems.hex_6f.hex_30.Thm_greenPot_laplacian
public import Theorems.hex_2e.hex_ed.Thm_greenPot_smooth_of_smooth
public import Theorems.hex_dd.hex_34.Thm_greenPot_eq_integral
public import Theorems.hex_1c.hex_0a.Thm_test_bddSupp
public import Theorems.hex_a2.hex_85.Thm_test_eq_zero_of_not_mem

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {q : ℂ → ℝ}
theorem _root_.solution (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) :
    DiskNice (greenPot q) ∧
      (∀ z ∈ ball (0 : ℂ) 1, Laplacian.laplacian (greenPot q) z = -q z) ∧
      ∀ w, greenPotD q w = greenPot q w := by
  obtain ⟨M, ρ₀, h0, h1, hb⟩ := test_bddSupp hq
  obtain ⟨R, hR, hs⟩ := greenPot_smooth_of_smooth hq.1 hq.2.1 h0 h1 hb.supp
  refine ⟨⟨ball 0 R, isOpen_ball, closedBall_subset_ball hR,
    hs.of_le (by norm_cast), fun z hz =>
      greenPot_eq_zero_of_norm_eq_one hb (mem_sphere_zero_iff_norm.1 hz)⟩,
    fun z hz => (greenPot_laplacian hb h0 h1.le isOpen_ball subset_rfl
      ((hq.1.of_le (by norm_cast)).contDiffOn) hz).2, fun w => ?_⟩
  rw [greenPot_eq_integral hb, greenPotD]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun η hη => ?_
  rw [test_eq_zero_of_not_mem hq hη, mul_zero]
