-- Prove2me | solution 1 for DiazModulus.fischler_theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-11-29T15:21:44.055407+00:00
-- url     : https://prove2.me/submissions/c7df332a-a3d3-45e0-8bec-daae8b6d1a07

import Mathlib
import Definitions.hex_38.hex_06.Def_DiazModulus
import Theorems.hex_95.hex_1a.Thm_DiazModulus_fischler_linear_pow_prod_mem
import Theorems.hex_fd.hex_aa.Thm_DiazModulus_fischler_power_span_finrank

open Complex ComplexConjugate

/-! # Fischler 2001, Theorem 5.1, through Section 6

Let `P = (Σᵢ λᵢ Xᵢ)ᵏ` with every coefficient in the `Q̄`-span of `1` and the logarithms of algebraic numbers,
`m ≥ 2`, `k ≥ 2`, `(k, m) ≠ (2, 2)`. Then `P` lies on a hyperplane through `0` defined over `Q̄`: some non-zero
homogeneous `Ψ` of degree `k` with algebraic coefficients has `Σ_s Ψ_s P_s = 0`.

The products `λ_I` (`I : Fin k → Fin m`) lie in that span, so the `Q̄`-span of the `λᵢ` has dimension at most 2, and
at most 1 when `k ≥ 3`; in every allowed case this is less than `m`, so `Σᵢ gᵢ λᵢ = 0` for algebraic `gᵢ`, not all
zero. The derivation `Σᵢ gᵢ ∂ᵢ` then kills `P`, since `∂ᵢ P = k Lᵏ⁻¹ λᵢ`. Reading the coefficient of
`X^u`, `u = (k − 1) e₀`, gives `Σᵢ gᵢ (uᵢ + 1) P_{u + eᵢ} = 0`, and `Ψ = Σᵢ gᵢ (uᵢ + 1) X^{u + eᵢ}` is the form
wanted. -/

namespace RC11_F11
open DiazModulus MvPolynomial

/-- `∂ⱼ (Σᵢ λᵢ Xᵢ) = λⱼ`. -/
theorem pderiv_linear {m : ℕ} (Λ : Fin m → ℂ) (j : Fin m) :
    pderiv j (∑ i, C (Λ i) * X i : MvPolynomial (Fin m) ℂ) = C (Λ j) := by
  classical
  simp [map_sum, pderiv_X, Pi.single_apply]

end RC11_F11

open DiazModulus MvPolynomial in
theorem solution {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (hkm : (k, m) ≠ (2, 2))
    (P : MvPolynomial (Fin m) ℂ) (hP : ∀ s, P.coeff s ∈ LogAlgTilde) (Λ : Fin m → ℂ)
    (hPΛ : P = (∑ i, MvPolynomial.C (Λ i) * MvPolynomial.X i) ^ k) :
    ∃ Ψ : MvPolynomial (Fin m) ℂ, (∀ s, Ψ.coeff s ∈ Qbar) ∧ Ψ ≠ 0 ∧ Ψ.IsHomogeneous k ∧
      ∑ s ∈ Ψ.support, Ψ.coeff s * P.coeff s = 0 := by
  classical
  -- products in `ℒ̃` (F2), then `n < m` (F3), as in F10
  have hv : ∀ I : Fin k → Fin m, ∏ t, Λ (I t) ∈ LogAlgTilde :=
    DiazModulus.fischler_linear_pow_prod_mem Λ (hPΛ ▸ hP)
  obtain ⟨h2, h3⟩ := DiazModulus.fischler_power_span_finrank hk Λ hv
  have hlt : Module.finrank (↥Qbar) ↥(Submodule.span (↥Qbar) (Set.range Λ)) < m := by
    by_cases hk3 : 3 ≤ k
    · have := h3 hk3; omega
    · have : m ≠ 2 := fun h => hkm (by rw [h]; congr 1; omega)
      omega
  have hdep : ¬ LinearIndependent (↥Qbar) Λ := fun h => by
    rw [finrank_span_eq_card h, Fintype.card_fin] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have hg' : ∑ i, (g i : ℂ) * Λ i = 0 := by simpa [Subfield.smul_def] using hg
  -- the derivation `Σ gᵢ ∂ᵢ` kills `P = Lᵏ`
  have hD : ∑ i, C (g i : ℂ) * pderiv i P = 0 := by
    have key : ∀ i, C (g i : ℂ) * pderiv i P =
        (k : MvPolynomial (Fin m) ℂ) * (∑ j, C (Λ j) * X j) ^ (k - 1) * C ((g i : ℂ) * Λ i) := by
      intro i
      rw [hPΛ, pderiv_pow, RC11_F11.pderiv_linear, C_mul]; ring
    simp_rw [key, ← Finset.mul_sum, ← map_sum, hg', map_zero, mul_zero]
  -- read off the coefficient at `u = (k − 1)·e_{j₀}`
  let j₀ : Fin m := ⟨0, by omega⟩
  let u : Fin m →₀ ℕ := Finsupp.single j₀ (k - 1)
  let ι : Fin m → (Fin m →₀ ℕ) := fun i => u + Finsupp.single i 1
  let c : Fin m → ℂ := fun i => (g i : ℂ) * ((u i : ℂ) + 1)
  have hrel : ∑ i, c i * P.coeff (ι i) = 0 := by
    have := congrArg (fun p : MvPolynomial (Fin m) ℂ => p.coeff u) hD
    have h0u : (0 : MvPolynomial (Fin m) ℂ).coeff u = 0 := by simp
    simp only [h0u] at this
    rw [coeff_sum] at this
    simp only [coeff_C_mul, coeff_pderiv] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c, ι]; ring
  have hinj : Function.Injective ι := fun a b h =>
    Finsupp.single_left_injective one_ne_zero (add_left_cancel h)
  have hdeg : ∀ i, (ι i).degree = k := by
    intro i
    simp only [ι, u, map_add, Finsupp.degree_single]
    omega
  -- `Ψ := Σᵢ cᵢ X^{ι i}`
  set Ψ : MvPolynomial (Fin m) ℂ := ∑ i, monomial (ι i) (c i) with hΨ
  have hcoeff : ∀ s, Ψ.coeff s = ∑ i, if ι i = s then c i else 0 := by
    intro s; simp only [hΨ, coeff_sum, coeff_monomial]
  have hcoeffι : ∀ i, Ψ.coeff (ι i) = c i := by
    intro i; rw [hcoeff]; simp [hinj.eq_iff]
  refine ⟨Ψ, fun s => ?_, fun h => ?_, ?_, ?_⟩
  · rw [hcoeff]
    refine Subfield.sum_mem Qbar fun i _ => ?_
    split_ifs
    · exact Qbar.mul_mem (g i).2 (Qbar.add_mem (natCast_mem Qbar _) Qbar.one_mem)
    · exact Qbar.zero_mem
  · have h0 := hcoeffι i₀
    have h0z : (0 : MvPolynomial (Fin m) ℂ).coeff (ι i₀) = 0 := by simp
    rw [h, h0z] at h0
    have hne : ((u i₀ : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
    exact hi₀ (Subtype.ext (by simpa [c, hne] using h0.symm))
  · exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_monomial _ (hdeg i)
  · have hsub : Ψ.support ⊆ Finset.univ.image ι := by
      intro s hs
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_sum hs)
      exact Finset.mem_image.2
        ⟨i, Finset.mem_univ _, (Finset.mem_singleton.1 (support_monomial_subset hi)).symm⟩
    rw [Finset.sum_subset hsub (fun s _ hs => by rw [notMem_support_iff.1 hs, zero_mul]),
      Finset.sum_image fun a _ b _ h => hinj h]
    simp_rw [hcoeffι]
    exact hrel
