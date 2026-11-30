-- Prove2me | solution 1 for Auto.aux_integrable_iteratedDeriv_of_contDiff_compactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:54:57.967054+00:00
-- url     : https://prove2.me/submissions/33b2de8a-dd0f-49ec-abf3-25f489d38d04

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d2.hex_8f.Thm_Auto_aux_hasCompactSupport_iteratedDeriv

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (N n : ℕ) (zeta : ℝ → ℂ) (hzeta : ContDiff ℝ N zeta)
    (hzetaSupport : HasCompactSupport zeta) (hn : n ≤ N) :
    Integrable (iteratedDeriv n zeta) := by
  exact (hzeta.continuous_iteratedDeriv n (by exact_mod_cast hn)).integrable_of_hasCompactSupport
    (aux_hasCompactSupport_iteratedDeriv zeta hzetaSupport n)
end Auto
