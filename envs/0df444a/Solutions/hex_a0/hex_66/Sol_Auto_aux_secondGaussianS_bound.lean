-- Prove2me | solution 1 for Auto.aux_secondGaussianS_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:16:58.161387+00:00
-- url     : https://prove2.me/submissions/708a981b-4942-4e9e-91ac-d3c08478d0d2

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_a1.hex_20.Thm_Auto_faaDiBruno
public import Theorems.hex_72.hex_a1.Thm_Auto_aux_secondGaussian_iteratedDeriv_ofReal_at
public import Theorems.hex_29.hex_5e.Thm_Auto_aux_secondGaussianS_real_contDiffAt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (t nu xi : ℝ)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) (ht : Real.sqrt 3 / 2 ≤ t)
    (hxi : 1 / 2 ≤ |xi|) :
    ‖iteratedDeriv k (aux_secondGaussianS t nu) xi‖ ≤
      C_faaDiBruno k * |xi|⁻¹ ^ 2 := by
  have hxi0 : xi ≠ 0 := by
    intro h
    subst xi
    norm_num at hxi
  let H : ℝ → ℝ := fun y => (1 - Auto.gaussian (t * y)) ^ nu - 1
  change ‖iteratedDeriv k (fun y : ℝ => (H y : ℂ)) xi‖ ≤
      C_faaDiBruno k * |xi|⁻¹ ^ 2
  rw [aux_secondGaussian_iteratedDeriv_ofReal_at k H xi (by
    simpa [H] using aux_secondGaussianS_real_contDiffAt (k + 1) t nu xi ht hxi0),
    Complex.norm_real]
  simpa [H, Real.norm_eq_abs] using faaDiBruno k hnu ht hxi
end Auto
