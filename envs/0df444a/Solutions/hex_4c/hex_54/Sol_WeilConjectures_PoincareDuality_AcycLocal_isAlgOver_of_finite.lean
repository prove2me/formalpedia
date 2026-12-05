-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.isAlgOver_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:27:03.407152+00:00
-- url     : https://prove2.me/submissions/cc06a8fd-41e2-4c1b-a7f9-001d76b85516

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.isAlgOver_of_finite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

section Residue

variable {A : Type}
  [CommRing A]
  [IsLocalRing A]
  (P : Ideal A[X])
  [hPm : P.IsMaximal]

end Residue

section A1

variable {A : Type}
  [CommRing A]
  [IsLocalRing A]
  [IsSepClosed (ResidueField A)]
  (P : Ideal A[X])
  [hPm : P.IsMaximal]

end A1

/-- Algebraicity over a ring passes to finite extensions -/
theorem _root_.solution {A K K₁ : Type} [CommRing A] [Field K] [Field K₁] [Algebra K K₁]
    [Module.Finite K K₁] (φ : A →+* K) (hφ : IsAlgOver φ) :
    IsAlgOver ((algebraMap K K₁).comp φ) := by
  classical
  letI : Algebra A K := φ.toAlgebra
  letI : Algebra A K₁ := ((algebraMap K K₁).comp φ).toAlgebra
  haveI : IsScalarTower A K K₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  intro y
  let p := minpoly K y
  have hint : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  choose c hc hci using hφ
  let c₀ : A := ∏ i ∈ Finset.range p.natDegree, c (p.coeff i)
  have hc₀ : φ c₀ ≠ 0 := by
    change φ (∏ i ∈ Finset.range p.natDegree, c (p.coeff i)) ≠ 0
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc _
  refine ⟨c₀, fun h ↦ hc₀ ((map_eq_zero (algebraMap K K₁)).mp h), ?_⟩
  let S := integralClosure A K
  have hcoef : ∀ i < p.natDegree, φ c₀ * p.coeff i ∈ S := by
    intro i hi
    have hpe := Finset.mul_prod_erase (Finset.range p.natDegree) (fun j ↦ c (p.coeff j))
      (Finset.mem_range.mpr hi)
    have e : φ c₀ * p.coeff i =
        algebraMap A K (∏ j ∈ (Finset.range p.natDegree).erase i, c (p.coeff j)) *
          (φ (c (p.coeff i)) * p.coeff i) := by
      change φ (∏ j ∈ Finset.range p.natDegree, c (p.coeff j)) * _ = φ _ * _
      rw [← hpe, map_mul]; ring
    rw [e]
    exact S.mul_mem isIntegral_algebraMap (hci _)
  have hs : φ c₀ ∈ S := isIntegral_algebraMap
  have hmem : ∀ i, (p.scaleRoots (φ c₀)).coeff i ∈ S := by
    intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i p.natDegree with h | h | h
    · obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 := ⟨p.natDegree - i - 1, by omega⟩
      have e : p.coeff i * φ c₀ ^ (p.natDegree - i) = (φ c₀ * p.coeff i) * φ c₀ ^ k := by
        rw [hk, pow_succ]; ring
      rw [e]
      exact S.mul_mem (hcoef i h) (S.pow_mem hs _)
    · rw [h, Nat.sub_self, pow_zero, mul_one]
      have : p.coeff p.natDegree = 1 := (minpoly.monic hint).leadingCoeff
      rw [this]; exact S.one_mem
    · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul]; exact S.zero_mem
  have hcs : (↑(p.scaleRoots (φ c₀)).coeffs : Set K) ⊆ S.toSubring := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hz
    exact hmem i
  let q : S[X] := Polynomial.toSubring _ S.toSubring hcs
  have hqm : q.Monic :=
    (Polynomial.monic_toSubring _ _ _).mpr ((monic_scaleRoots_iff _).mpr (minpoly.monic hint))
  have hqmap : q.map (algebraMap S K) = p.scaleRoots (φ c₀) := by
    have := Polynomial.map_toSubring (p.scaleRoots (φ c₀)) S.toSubring hcs
    exact this

  have hzS : IsIntegral S (algebraMap K K₁ (φ c₀) * y) := by
    refine ⟨q, hqm, ?_⟩
    have e : algebraMap S K₁ = (algebraMap K K₁).comp (algebraMap S K) := rfl
    rw [e, ← Polynomial.eval₂_map, hqmap, scaleRoots_eval₂_mul]
    rw [← Polynomial.aeval_def, minpoly.aeval, mul_zero]
  haveI : IsScalarTower A S K₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact isIntegral_trans (R := A) (A := S) _ hzS

end WeilConjectures.PoincareDuality.AcycLocal
end

end
