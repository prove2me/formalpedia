-- Prove2me | solution 1 for SYK.GaussianChaos.hermiteFiniteProjection_eq_starProjection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:22.614749+00:00
-- url     : https://prove2.me/submissions/89d635ca-90d5-4886-9dca-02bf5d52c81d

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
section
public section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace SYK.GaussianChaos
private theorem inner_hermiteFiniteProjection {ι : Type*} [Fintype ι]
    (s : Finset (ι → ℕ)) (f : Lp ℝ 2 (gaussianCouplings ι))
    (β : ι → ℕ) (hβ : β ∈ s) :
    ⟪hermiteLp β, hermiteFiniteProjection s f⟫_ℝ = ⟪hermiteLp β, f⟫_ℝ := by
  classical
  simp only [hermiteFiniteProjection, inner_sum, inner_smul_right]
  simp_rw [inner_hermiteLp]
  simp [mul_ite, hβ]
  field_simp [ne_of_gt (hermiteFactorial_pos β)]
private theorem inner_hermiteFiniteProjection_error {ι : Type*} [Fintype ι]
    (s : Finset (ι → ℕ)) (f : Lp ℝ 2 (gaussianCouplings ι))
    (β : ι → ℕ) (hβ : β ∈ s) :
    ⟪hermiteLp β, f - hermiteFiniteProjection s f⟫_ℝ = 0 := by
  rw [inner_sub_right, inner_hermiteFiniteProjection s f β hβ]
  exact sub_self _
private theorem hermiteFiniteProjection_mem {ι : Type*} [Fintype ι]
    (s : Finset (ι → ℕ)) (f : Lp ℝ 2 (gaussianCouplings ι)) :
    hermiteFiniteProjection s f ∈ hermiteFiniteSpan s := by
  classical
  unfold hermiteFiniteProjection
  apply Submodule.sum_mem
  intro α hα
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨α, hα, rfl⟩
private theorem hermiteFiniteProjection_error_orthogonal {ι : Type*} [Fintype ι]
    (s : Finset (ι → ℕ)) (f : Lp ℝ 2 (gaussianCouplings ι)) :
    f - hermiteFiniteProjection s f ∈ (hermiteFiniteSpan s)ᗮ := by
  classical
  apply (Submodule.mem_orthogonal' _ _).2
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨β, hβ, rfl⟩ := hw
      rw [real_inner_comm]
      exact inner_hermiteFiniteProjection_error s f β hβ
  | zero => simp
  | add w z _ _ hw hz => simp [inner_add_right, hw, hz]
  | smul c w _ hw => simp [inner_smul_right, hw]
end SYK.GaussianChaos
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution {ι : Type*} [Fintype ι]
    (s : Finset (ι → ℕ)) (f : Lp ℝ 2 (gaussianCouplings ι)) :
    hermiteFiniteProjection s f = (hermiteFiniteSpan s).starProjection f := by
  classical
  exact ((hermiteFiniteSpan s).eq_starProjection_of_mem_orthogonal
    (hermiteFiniteProjection_mem s f)
    (hermiteFiniteProjection_error_orthogonal s f)).symm
end SYK.GaussianChaos
