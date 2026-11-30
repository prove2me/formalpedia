-- Prove2me | solution 1 for Auto.aux_orthogonalDomination_transverse_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:19:26.691136+00:00
-- url     : https://prove2.me/submissions/716235c0-0a8a-448f-84a6-f25e512397f8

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
theorem _root_.solution
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2)) (α₀ α₁ : E)
    (hα₀ : ‖α₀‖ = 1) (hα₁ : ‖α₁‖ = 1)
    (hlin : LinearIndependent ℝ ![α₀, α₁]) :
    0 < |inner ℝ α₀ (o.rightAngleRotation α₁)| := by
  refine abs_pos.mpr ?_
  intro hdet
  have harea : (o.areaForm α₀) α₁ = 0 := by
    rw [← neg_eq_zero, ← o.inner_rightAngleRotation_right]
    exact hdet
  have hpyth := o.inner_sq_add_areaForm_sq α₀ α₁
  norm_num [harea, hα₀, hα₁] at hpyth
  have hinterAbs : |inner ℝ α₀ α₁| = 1 := by
    rcases hpyth with hpyth | hpyth
    · simp [hpyth]
    · simp [hpyth]
  have hα₀ne : α₀ ≠ 0 := by
    rintro rfl
    norm_num at hα₀
  have hα₁ne : α₁ ≠ 0 := by
    rintro rfl
    norm_num at hα₁
  obtain ⟨r, hr, hα⟩ := (norm_inner_eq_norm_iff (𝕜 := ℝ) hα₀ne hα₁ne).mp (by
    norm_num [Real.norm_eq_abs, hinterAbs, hα₀, hα₁])
  have hz : (-r) • α₀ + (1 : ℝ) • α₁ = 0 := by
    rw [hα]
    module
  have hzero := (LinearIndependent.pair_iff.mp hlin) (-r) 1 hz
  exact hr (neg_eq_zero.mp hzero.1)
end Auto
