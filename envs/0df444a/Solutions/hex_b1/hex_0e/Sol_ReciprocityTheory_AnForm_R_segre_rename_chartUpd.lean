-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.segre_rename_chartUpd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:08:01.597868+00:00
-- url     : https://prove2.me/submissions/fbdd7c5d-f6b1-4442-af93-6e7ae656464c

import Definitions.hex_a2.hex_b7.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypA
import Definitions.hex_61.hex_ba.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypC
import Theorems.hex_2a.hex_12.Thm_ReciprocityTheory_AnForm_R_prod_X_chartUpd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
open Classical
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution (p : (k : K) → ι k) {f : MvPolynomial (Σ k, ι k) ℂ} {a : K → ℕ}
    (hf : IsMultiHomog f a) :
    segreMap (rename (chartUpd p) f) =
      (∏ k, (∏ j ∈ Finset.univ.erase k, (X ⟨j, p j⟩ : MvPolynomial (Σ k, ι k) ℂ)) ^ a k) * f := by
  classical
  let c : K → MvPolynomial (Σ k, ι k) ℂ := fun k => ∏ j ∈ Finset.univ.erase k, X ⟨j, p j⟩
  let φ := (segreMap : MvPolynomial ((k : K) → ι k) ℂ →ₐ[ℂ] MvPolynomial (Σ k, ι k) ℂ).comp
    (rename (chartUpd p))
  have hX : ∀ q, φ (X q) = c q.1 * X q := by
    intro q
    simp only [φ, AlgHom.comp_apply, rename_X, segreMap, aeval_X]
    exact prod_X_chartUpd p q
  have hC : ∀ r : ℂ, φ (C r) = C r := fun r => by
    simp [φ, segreMap]
  have key : ∀ m ∈ f.support, φ (monomial m (coeff m f)) = (∏ k, c k ^ a k) * monomial m (coeff m f) := by
    intro m hm

    have hpow : (m.prod fun q e => c q.1 ^ e) = ∏ k, c k ^ a k := by
      rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ m.support)
        (fun q _ hq => by rw [(by simpa using hq : m q = 0), pow_zero])]
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun k _ => ?_
      show ∏ i, c k ^ m ⟨k, i⟩ = c k ^ a k
      rw [Finset.prod_pow_eq_pow_sum, hf m hm k]
    rw [monomial_eq, map_mul, map_finsuppProd]
    simp only [map_pow, hX, hC, mul_pow]
    rw [Finsupp.prod_mul, hpow]
    ring
  show φ f = _
  calc φ f = φ (∑ m ∈ f.support, monomial m (coeff m f)) := by rw [← f.as_sum]
    _ = ∑ m ∈ f.support, φ (monomial m (coeff m f)) := map_sum _ _ _
    _ = ∑ m ∈ f.support, (∏ k, c k ^ a k) * monomial m (coeff m f) := Finset.sum_congr rfl key
    _ = (∏ k, c k ^ a k) * f := by rw [← Finset.mul_sum, ← f.as_sum]
end ReciprocityTheory.AnForm.R
