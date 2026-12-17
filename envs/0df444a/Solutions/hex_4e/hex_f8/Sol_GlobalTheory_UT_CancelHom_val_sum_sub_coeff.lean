-- Prove2me | solution 1 for GlobalTheory.UT.CancelHom.val_sum_sub_coeff
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T09:20:12.416602+00:00
-- url     : https://prove2.me/submissions/a15696b7-6b44-4a56-bce2-25634dcd4ac2

import Mathlib
set_option maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open scoped CategoryTheory.Obj
variable {F : Type} [Field F] {v : AddValuation F (WithTop ℚ)}

theorem solution {X X' : Type} [AddCommGroup X] [AddCommGroup X'] (h : X' →+ X)
    {A : X' → F} {C : X → F}
    {a : AddMonoidAlgebra F X'} {c : AddMonoidAlgebra F X} {M N : ℚ}
    (hA : ∀ χ, (M : WithTop ℚ) ≤ v (A χ)) (hC : ∀ χ, (M : WithTop ℚ) ≤ v (C χ))
    (ha : ∀ χ, (N : WithTop ℚ) ≤ v (A χ - a.coeff χ)) (ha' : ∀ χ, v (A χ) ≤ v (a.coeff χ))
    (hc : ∀ χ, (N : WithTop ℚ) ≤ v (C χ - c.coeff χ))
    (T : Finset X') (hT : a.coeff.support ⊆ T) (α : X) :
    ((N + M : ℚ) : WithTop ℚ) ≤ v (∑ χ ∈ T, A χ * C (α - h χ) -
      (AddMonoidAlgebra.mapDomainRingHom F h a * c).coeff α) := by
  have hexp : (AddMonoidAlgebra.mapDomainRingHom F h a * c).coeff α = ∑ χ ∈ T, a.coeff χ * c.coeff (α - h χ) := by
    classical
    have ha_eq : a = ∑ χ ∈ T, AddMonoidAlgebra.single χ (a.coeff χ) := by
      ext χ
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp only [AddMonoidAlgebra.coeff_single]
      have key : ∀ x ∈ T, (Finsupp.single x (a.coeff x) : X' →₀ F) χ = if x = χ then a.coeff x else 0 :=
        fun x _ => Finsupp.single_apply
      rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
      split_ifs with hχ
      · rfl
      · rw [Finsupp.notMem_support_iff.mp (fun hh => hχ (hT hh))]
    conv_lhs => rw [ha_eq]
    rw [map_sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    have e1 : (AddMonoidAlgebra.mapDomainRingHom F h) (AddMonoidAlgebra.single χ (a.coeff χ)) =
        AddMonoidAlgebra.single (h χ) (a.coeff χ) := by
      simp [AddMonoidAlgebra.mapDomainRingHom_apply]
    rw [e1]
    have := AddMonoidAlgebra.coeff_single_mul_apply c (a.coeff χ) (h χ) α
    rw [this, neg_add_eq_sub]
  rw [hexp, ← Finset.sum_sub_distrib]
  apply AddValuation.map_le_sum
  intro χ _
  have e : A χ * C (α - h χ) - a.coeff χ * c.coeff (α - h χ) =
      (A χ - a.coeff χ) * C (α - h χ) + a.coeff χ * (C (α - h χ) - c.coeff (α - h χ)) := by ring
  rw [e]
  refine le_trans ?_ (AddValuation.map_add _ _ _)
  refine le_min ?_ ?_
  · rw [AddValuation.map_mul, WithTop.coe_add]
    exact add_le_add (ha χ) (hC _)
  · rw [AddValuation.map_mul, WithTop.coe_add, add_comm]
    exact add_le_add (le_trans (hA χ) (ha' χ)) (hc _)
