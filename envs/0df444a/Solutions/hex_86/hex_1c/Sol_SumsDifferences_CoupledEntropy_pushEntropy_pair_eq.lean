-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.pushEntropy_pair_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:17:20.836296+00:00
-- url     : https://prove2.me/submissions/1555e05e-7c11-42a3-aa0d-25806ab212e2

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Theorems.hex_cf.hex_33.Thm_SumsDifferences_CoupledEntropy_IsLaw_nonneg_on
public import Theorems.hex_c9.hex_a1.Thm_SumsDifferences_entropy_product


set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [AddCommGroup G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution {β : Type*} [DecidableEq β] {Ω : Finset β} {p : β → ℝ}
    {F : β → G × G} {h₁ h₂ : AddMonoidAlgebra ℝ G} (hh₁ : IsLaw h₁) (hh₂ : IsLaw h₂)
    (hw : ∀ u v, pushWeight Ω p F (u, v) = h₁.coeff u * h₂.coeff v) :
    pushEntropy Ω p F = ent h₁ + ent h₂ := by
  classical
  have hout : ∀ c ∉ Ω.image F, pushWeight Ω p F c = 0 := by
    intro c hc
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hiΩ, hic⟩ := Finset.mem_filter.mp hi
    exact absurd (Finset.mem_image.mpr ⟨i, hiΩ, hic⟩) hc
  have e1 : pushEntropy Ω p F
      = ∑ c ∈ Ω.image F ∪ h₁.coeff.support ×ˢ h₂.coeff.support, Real.negMulLog (h₁.coeff c.1 * h₂.coeff c.2) := by
    have hw' : ∀ c, pushWeight Ω p F c = h₁.coeff c.1 * h₂.coeff c.2 := fun c => hw c.1 c.2
    simp only [pushEntropy, entropy, hw']
    refine Finset.sum_subset Finset.subset_union_left fun c _ hc => ?_
    rw [← hw' c, hout _ hc, Real.negMulLog_zero]
  have e2 : ∑ c ∈ Ω.image F ∪ h₁.coeff.support ×ˢ h₂.coeff.support, Real.negMulLog (h₁.coeff c.1 * h₂.coeff c.2)
      = entropy (h₁.coeff.support ×ˢ h₂.coeff.support) (fun c => h₁.coeff c.1 * h₂.coeff c.2) := by
    refine (Finset.sum_subset Finset.subset_union_right fun c _ hc => ?_).symm
    rw [Finset.mem_product, not_and_or] at hc
    rcases hc with hc | hc
    · rw [Finsupp.notMem_support_iff.mp hc, zero_mul, Real.negMulLog_zero]
    · rw [Finsupp.notMem_support_iff.mp hc, mul_zero, Real.negMulLog_zero]
  rw [e1, e2]
  exact entropy_product hh₁.nonneg_on hh₂.nonneg_on hh₁.2 hh₂.2
end SumsDifferences.CoupledEntropy
