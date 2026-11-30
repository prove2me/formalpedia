-- Prove2me | solution 1 for Nikodym.LowerBound.mk_mem_span_normalizationGens
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:46:45.776766+00:00
-- url     : https://prove2.me/submissions/0467543b-d802-4320-9b11-a7938ce8e905

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
import Theorems.hex_34.hex_1c.Thm_Nikodym_LowerBound_mem_normalizationGens
import Theorems.hex_ab.hex_7d.Thm_Nikodym_LowerBound_degree_eq_of_isHomogeneous
import Theorems.hex_70.hex_32.Thm_Nikodym_LowerBound_exists_eq_add_sum_mul_of_pow_idealOfVars_le
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_26.hex_5a.Thm_Nikodym_LowerBound_mem_exponentsLE
import Theorems.hex_3e.hex_51.Thm_Nikodym_LowerBound_sup_span_range_ne_top
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial (Fin N) K)} (hJ : J ≠ ⊤)
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin N) K)) {s r : ℕ}
    {y : Fin s → MvPolynomial (Fin N) K} (hy : ∀ i, (y i).IsHomogeneous 1)
    (hr : idealOfVars (Fin N) K ^ r ≤ J ⊔ Ideal.span (Set.range y)) (t : ℕ)
    {F : MvPolynomial (Fin N) K} (hF : F.IsHomogeneous t) :
    Ideal.Quotient.mk J F ∈
      Submodule.span K (normalizationGens J y r t : Set (MvPolynomial (Fin N) K ⧸ J)) := by
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · exfalso
      subst h0
      exact sup_span_range_ne_top hJ hJh hy (top_le_iff.mp (by simpa using hr))
    · exact h0
  induction t using Nat.strong_induction_on generalizing F with
  | _ t ih =>
    by_cases ht : t < r
    · -- a form of degree `t < r` is a combination of monomials of degree `t`
      rw [F.as_sum, map_sum]
      refine Submodule.sum_mem _ fun β hβ ↦ ?_
      have hdeg : β.degree = t := degree_eq_of_isHomogeneous hF hβ
      have hmem : Ideal.Quotient.mk J
          (aeval y (monomial (0 : Fin s →₀ ℕ) (1 : K)) * monomial β 1) ∈
            normalizationGens J y r t :=
        mem_normalizationGens (by omega) (by rw [map_zero, zero_add, hdeg])
      have heq : Ideal.Quotient.mk J (monomial β (coeff β F)) = coeff β F •
          Ideal.Quotient.mk J (aeval y (monomial (0 : Fin s →₀ ℕ) (1 : K)) * monomial β 1) := by
        rw [monomial_zero', C_1, map_one, one_mul]
        change _ = Ideal.Quotient.mk J (coeff β F • monomial β (1 : K))
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
    · -- a form of degree `t ≥ r` is `G + ∑ i, y i * H i`
      replace ht := not_lt.mp ht
      obtain ⟨G, H, hG, hH, hFGH⟩ := exists_eq_add_sum_mul_of_pow_idealOfVars_le hJh hy hr ht hF
      rw [hFGH, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hG, zero_add, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_mul]
      -- multiplication by `y i` maps the generators of degree `t - 1` into those of degree `t`
      have hmap : (Submodule.span K (normalizationGens J y r (t - 1) :
            Set (MvPolynomial (Fin N) K ⧸ J))).map
            (LinearMap.mulLeft K (Ideal.Quotient.mk J (y i))) ≤
          Submodule.span K (normalizationGens J y r t : Set (MvPolynomial (Fin N) K ⧸ J)) := by
        rw [Submodule.map_span]
        refine Submodule.span_mono ?_
        rintro _ ⟨x, hx, rfl⟩
        classical
        rw [Finset.mem_coe, normalizationGens, Finset.mem_biUnion] at hx
        obtain ⟨β, hβ, hx⟩ := hx
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_filter, mem_exponentsLE] at hβ
        rw [Finset.mem_finsuppAntidiag, ← Finsupp.degree_eq_sum] at hα
        rw [Finset.mem_coe, LinearMap.mulLeft_apply, ← map_mul, ← mul_assoc, ← aeval_X (R := K) y i,
          ← map_mul (aeval y), ← pow_one (X i), ← monomial_single_add]
        refine mem_normalizationGens hβ.2 ?_
        rw [map_add, Finsupp.degree_single]
        omega
      exact hmap (Submodule.mem_map_of_mem (ih (t - 1) (by omega) (hH i)))
end Nikodym.LowerBound
