-- Prove2me | solution 1 for FourCubes.Minimum.minimum_surviving_monomial_shape
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:35:01.517198+00:00
-- url     : https://prove2.me/submissions/fdcd7a6d-0dfa-4803-8cb0-ae5c447c526d

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare

set_option autoImplicit false


section

namespace FourCubes.Minimum

section GradedSquare

variable {K A Γ : Type*} [Field K] [CommRing A] [Algebra K A] [AddMonoid Γ]





end GradedSquare



open MvPolynomial
















































private theorem minimum_weight_at_e (m : TestVariable →₀ ℕ) (i : Fin 6) :
    Finsupp.weight minimumVariableWeight m ⟨i.val, by omega⟩ =
      m (.inl i) + m (.inr (.inl i)) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype m (fun j (n : ℕ) => n • minimumVariableWeight j) (fun _ => zero_nsmul _)]
  simp only [Finset.sum_apply, nsmul_eq_mul, Fintype.sum_sum_type]
  have hi : i.val ≠ 6 := by omega
  have he (j : Fin 6) : i.val = j.val ↔ i = j := Fin.ext_iff.symm
  simp [minimumVariableWeight, hi, mul_ite, he]

private theorem minimum_weight_at_U (m : TestVariable →₀ ℕ) :
    Finsupp.weight minimumVariableWeight m 6 =
      (∑ i : Fin 6, m (.inr (.inl i))) + ∑ k : Fin 3, m (.inr (.inr k)) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype m (fun j (n : ℕ) => n • minimumVariableWeight j) (fun _ => zero_nsmul _)]
  simp only [Finset.sum_apply, nsmul_eq_mul, Fintype.sum_sum_type]
  have hi (i : Fin 6) : 6 ≠ i.val := by omega
  simp [minimumVariableWeight, hi]

/-- A monomial of U-degree one that survives y=0 has exactly one Z factor
and a prescribed common e monomial. -/
theorem _root_.solution {m : TestVariable →₀ ℕ} {d : Fin 7 → ℕ}
    (hm : Finsupp.weight minimumVariableWeight m = d) (hU : d 6 = 1)
    (hy : ∀ i : Fin 6, m (.inr (.inl i)) = 0) :
    (∀ i : Fin 6, m (.inl i) = d ⟨i.val, by omega⟩) ∧
      ∃ k : Fin 3, ∀ l : Fin 3, m (.inr (.inr l)) = if l = k then 1 else 0 := by
  constructor
  · intro i
    rw [← hm, minimum_weight_at_e, hy, add_zero]
  · have hz : ∑ k : Fin 3, m (.inr (.inr k)) = 1 := by
      rw [← hm, minimum_weight_at_U] at hU
      simpa [hy] using hU
    let v : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun k => m (.inr (.inr k)))
    have hsum : v.sum (fun _ n => n) = 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact hz
    obtain ⟨k, hk⟩ := (Finsupp.sum_eq_one_iff v).mp hsum
    refine ⟨k, fun l => ?_⟩
    change v l = _
    rw [hk, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl












section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly






































end Intersection
end FourCubes.Minimum

end
