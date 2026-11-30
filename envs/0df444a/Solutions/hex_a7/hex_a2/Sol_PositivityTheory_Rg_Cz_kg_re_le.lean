-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.kg_re_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:53:41.90352+00:00
-- url     : https://prove2.me/submissions/33839eb9-8636-4cb6-8fe4-ef90cc2a7f2f

import Mathlib
import Definitions.hex_ce.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgFormRTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
namespace PositivityTheory.Rg.Cz
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) {ι : Type} [Fintype ι]
    (f : ι → Module.End ℂ V) (c : ι → ℝ) (h : ∀ i x, (B (f i x) x).re ≤ c i * (B x x).re) (x : V) :
    (B (((2 : ℂ) • ∑ i, (f i - (c i : ℂ) • 1)) x) x).re ≤ 0 := by
  have e : B (((2 : ℂ) • ∑ i, (f i - (c i : ℂ) • 1)) x) x = 2 * ∑ i, (B (f i x) x - (c i : ℂ) * B x x) := by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
      Module.End.one_apply, map_smul, map_sum, map_sub, smul_eq_mul]
  rw [e, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.re_sum]
  refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Finset.sum_nonpos fun i _ => ?_)
  rw [Complex.sub_re, Complex.re_ofReal_mul]
  linarith [h i x]
end PositivityTheory.Rg.Cz
