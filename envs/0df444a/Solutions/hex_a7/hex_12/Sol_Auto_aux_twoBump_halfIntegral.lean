-- Prove2me | solution 1 for Auto.aux_twoBump_halfIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:19:32.754356+00:00
-- url     : https://prove2.me/submissions/0e2181c6-710d-480c-bfd9-45c1a0af9cba

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℝ) (hn : 1 < n) :
    ∫ x : ℝ in Set.Ioi 0, (1 + x) ^ (-n) = 1 / (n - 1) := by
  have hd : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => (t + 1) ^ ((-n) + 1) / ((-n) + 1))
        ((x + 1) ^ (-n)) x := by
    intro x hx
    convert! (((hasDerivAt_id x).add_const 1).rpow_const _).div_const _ using 1
    · simp [show (-n) + 1 ≠ 0 by linarith]
    · left
      have hpos : 0 < x + 1 := by linarith [Set.mem_Ici.mp hx]
      simpa using hpos.ne'
  have ht : Tendsto (fun t : ℝ => (t + 1) ^ ((-n) + 1) / ((-n) + 1))
      atTop (nhds (0 / ((-n) + 1))) := by
    rw [show (-n) + 1 = -(-((-n) + 1)) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < -((-n) + 1))).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_id) |>.div_const _
  have hmain : ∫ x : ℝ in Set.Ioi 0, (x + 1) ^ (-n) = 1 / (n - 1) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
      (integrableOn_add_rpow_Ioi_of_lt (a := -n) (m := 1) (c := 0) (by linarith) (by norm_num)) ht]
    simp only [zero_div, zero_add, Real.one_rpow, zero_sub]
    have h : -n + 1 = -(n - 1) := by ring
    rw [h, div_neg]
    ring
  simpa [add_comm] using hmain
end Auto
