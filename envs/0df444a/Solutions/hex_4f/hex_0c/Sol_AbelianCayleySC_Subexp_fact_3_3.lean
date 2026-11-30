-- Prove2me | solution 1 for AbelianCayleySC.Subexp.fact_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T16:42:40.017177+00:00
-- url     : https://prove2.me/submissions/a3a7afac-28d5-4d2e-89eb-9c521d369b71

import Definitions.hex_e2.hex_6d.Def_AbelianCayleySC_Subexp_Cayley
import Definitions.hex_0c.hex_9c.Def_AbelianCayleySC_Subexp_RegularGraph
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring


open Finset
namespace AbelianCayleySC.Subexp

/-- **Fact 3.3** (p.7). For a finite abelian group `Γ` and a symmetric `S ⊆ Γ`, the characters
of `Γ` are pairwise orthogonal, form a basis of `Γ → ℂ`, and each character `χ` is an
eigenvector of the normalized adjacency matrix `A(G)` of `G = Cay(Γ, S)` with eigenvalue
`α(χ) = (1/|S|) ∑_{s∈S} χ(s)` and of the normalized Laplacian `L(G)` with eigenvalue
`λ(χ) = 1 − α(χ)`. The real matrices act on complex vectors through `ℝ → ℂ`. -/
theorem _root_.solution {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (S : Finset Γ) (hS : IsSymmetricSet S) :
    (∀ χ γ : AddChar Γ ℂ, χ ≠ γ → ∑ x : Γ, χ x * (starRingEnd ℂ) (γ x) = 0) ∧
    LinearIndependent ℂ (fun χ : AddChar Γ ℂ => (χ : Γ → ℂ)) ∧
    Submodule.span ℂ (Set.range (fun χ : AddChar Γ ℂ => (χ : Γ → ℂ))) = ⊤ ∧
    ∀ χ : AddChar Γ ℂ,
      ((normAdj (cayAdj S) S.card).map (fun r : ℝ => (r : ℂ))).mulVec (χ : Γ → ℂ) =
          charAlpha S χ • (χ : Γ → ℂ) ∧
      ((normLap (cayAdj S) S.card).map (fun r : ℝ => (r : ℂ))).mulVec (χ : Γ → ℂ) =
          ((charLam S χ : ℝ) : ℂ) • (χ : Γ → ℂ) := by
  classical
  refine ⟨?_, AddChar.linearIndependent Γ ℂ, ?_, ?_⟩
  · intro χ γ hne
    have hquot : χ / γ ≠ 0 := by
      change χ / γ ≠ 1
      exact fun h => hne (div_eq_one.mp h)
    have hsum := AddChar.sum_eq_ite (χ / γ)
    rw [if_neg hquot] at hsum
    have hinv (x : Γ) : (γ x)⁻¹ = (starRingEnd ℂ) (γ x) := Complex.inv_eq_conj (γ.norm_apply x)
    calc
      (∑ x : Γ, χ x * (starRingEnd ℂ) (γ x)) = ∑ x : Γ, (χ / γ) x := by
        apply Finset.sum_congr rfl
        intro x _
        rw [AddChar.div_apply, γ.map_neg_eq_inv, hinv]
      _ = 0 := hsum
  · simpa only [AddChar.coe_complexBasis] using (AddChar.complexBasis Γ).span_eq
  · intro χ
    let A : Matrix Γ Γ ℂ := (normAdj (cayAdj S) S.card).map (fun r : ℝ => (r : ℂ))
    have hA : A.mulVec (χ : Γ → ℂ) = charAlpha S χ • (χ : Γ → ℂ) := by
      funext x
      change (∑ y : Γ, ((if y - x ∈ S then 1 / (S.card : ℝ) else 0 : ℝ) : ℂ) * χ y)
        = charAlpha S χ * χ x
      simp only [apply_ite Complex.ofReal, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_natCast, Complex.ofReal_zero, ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      have hs : (∑ y ∈ univ.filter (fun y : Γ => y - x ∈ S), (1 / (S.card : ℂ)) * χ y)
          = ∑ s ∈ S, (1 / (S.card : ℂ)) * χ (x + s) := by
        refine Finset.sum_nbij' (fun y : Γ => y - x) (fun s : Γ => x + s) ?_ ?_ ?_ ?_ ?_
        · intro y hy
          exact (Finset.mem_filter.mp hy).2
        · intro s hs
          simp [hs]
        · intro y _
          abel
        · intro s _
          abel
        · intro y _
          congr 2
          abel
      rw [hs]
      unfold charAlpha
      simp_rw [χ.map_add_eq_mul, ← mul_assoc, ← Finset.mul_sum]
      ring
    refine ⟨hA, ?_⟩
    have hmap : ((normLap (cayAdj S) S.card).map (fun r : ℝ => (r : ℂ))) = 1 - A := by
      ext i j
      simp only [normLap, A, Matrix.map_apply, Matrix.sub_apply, Complex.ofReal_sub]
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have hc : (starRingEnd ℂ) (charAlpha S χ) = charAlpha S χ := by
      unfold charAlpha
      rw [map_mul, map_div₀, map_one, map_natCast, map_sum]
      congr 1
      refine Finset.sum_nbij' (fun z : Γ => -z) (fun z : Γ => -z) hS hS ?_ ?_ ?_
      · intro z _
        simp
      · intro z _
        simp
      · intro z _
        rw [χ.map_neg_eq_inv, Complex.inv_eq_conj (χ.norm_apply z)]
    have hre : ((charLam S χ : ℝ) : ℂ) = 1 - charAlpha S χ := by
      simp only [charLam, Complex.ofReal_sub, Complex.ofReal_one, Complex.conj_eq_iff_re.mp hc]
    rw [hmap, Matrix.sub_mulVec, Matrix.one_mulVec, hA, hre, sub_smul, one_smul]



end AbelianCayleySC.Subexp
