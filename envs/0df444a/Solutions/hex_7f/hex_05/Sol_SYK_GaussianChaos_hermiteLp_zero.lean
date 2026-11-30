-- Prove2me | solution 1 for SYK.GaussianChaos.hermiteLp_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:48.952206+00:00
-- url     : https://prove2.me/submissions/4b59f972-9036-4031-8709-fb7205ece62b

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution {ι : Type*} [Fintype ι] :
    (hermiteLp (ι := ι) 0) = Lp.const 2 (gaussianCouplings ι) (1 : ℝ) := by
  apply Lp.ext
  filter_upwards [(hermiteMulti_memLp_two (0 : ι → ℕ)).coeFn_toLp,
    (Lp.coeFn_const (α := ι → ℝ) (μ := gaussianCouplings ι)
      (p := 2) (c := (1 : ℝ)))] with g hg hc
  simp only [hermiteLp]
  rw [hg, hc]
  simp [hermiteMulti, Polynomial.hermite_zero]
end SYK.GaussianChaos
