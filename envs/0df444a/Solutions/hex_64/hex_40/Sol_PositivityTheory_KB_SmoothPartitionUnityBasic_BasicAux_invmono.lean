-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.invmono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:29:13.1259+00:00
-- url     : https://prove2.me/submissions/eeabc9d9-e26e-4b7d-81e9-bcf19fb5f0d4

import Mathlib
import Definitions.hex_1b.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_ReNonnegPsd
import Theorems.hex_5c.hex_a4.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_BasicAux_herm_re_swap
import Theorems.hex_a7.hex_76.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_BasicAux_expand
import Theorems.hex_35.hex_f6.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_BasicAux_re_nonneg_psd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix
open scoped ComplexOrder
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
set_option linter.unusedSectionVars false
variable {n : Type} [Fintype n] [DecidableEq n]
private theorem hermitian_form_add_real_smul_expand (M : Matrix n n ℂ) (hM : M.IsHermitian) (u v : n → ℂ) (s : ℝ) :
    (star (u + (s:ℂ) • v) ⬝ᵥ (M *ᵥ (u + (s:ℂ) • v))).re =
      (star u ⬝ᵥ (M *ᵥ u)).re + 2 * s * (star u ⬝ᵥ (M *ᵥ v)).re + s ^ 2 * (star v ⬝ᵥ (M *ᵥ v)).re := by
  have hs : star (s:ℂ) = s := by simp
  rw [expand, hs, ← Complex.ofReal_mul]
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  rw [herm_re_swap M hM u v]
  ring
end PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
end

set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
set_option linter.unusedSectionVars false
variable {n : Type} [Fintype n] [DecidableEq n]
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
theorem _root_.solution (A B : Matrix n n ℂ) (hA : A.PosDef) (hB : B.PosDef) (c : ℝ) (hc : 0 < c)
    (hle : ∀ x : n → ℂ, c * (star x ⬝ᵥ (A *ᵥ x)).re ≤ (star x ⬝ᵥ (B *ᵥ x)).re) (u : n → ℂ) :
    c * (star u ⬝ᵥ (B⁻¹ *ᵥ u)).re ≤ (star u ⬝ᵥ (A⁻¹ *ᵥ u)).re := by
  have hAh := hA.isHermitian
  have hBu := hB.isUnit
  have hAu := hA.isUnit
  set y := B⁻¹ *ᵥ u with hy
  set z := A⁻¹ *ᵥ u with hz
  have hBy : B *ᵥ y = u := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det B).mp hBu),
      Matrix.one_mulVec]
  have hAz : A *ᵥ z = u := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hAu),
      Matrix.one_mulVec]
  have e1 : (star u ⬝ᵥ y).re = (star y ⬝ᵥ (B *ᵥ y)).re := by
    rw [hBy, star_dotProduct u y]
    simp
  have e2 : (star z ⬝ᵥ (A *ᵥ z)).re = (star u ⬝ᵥ z).re := by
    rw [hAz, star_dotProduct z u]
    simp
  have e3 : (star y ⬝ᵥ (A *ᵥ z)).re = (star y ⬝ᵥ (B *ᵥ y)).re := by
    rw [hAz, hBy]
  have e4 : (star z ⬝ᵥ (A *ᵥ y)).re = (star y ⬝ᵥ (A *ᵥ z)).re := herm_re_swap A hAh y z
  have hn := re_nonneg_psd hA.posSemidef (z + ((-c:ℝ):ℂ) • y)
  rw [hermitian_form_add_real_smul_expand A hAh z y (-c), e2, e4, e3] at hn
  have hl := hle y
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hl hc.le]
end PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
