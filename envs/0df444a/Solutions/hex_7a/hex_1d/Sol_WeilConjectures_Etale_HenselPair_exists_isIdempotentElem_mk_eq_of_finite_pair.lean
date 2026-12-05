-- Prove2me | solution 1 for WeilConjectures.Etale.HenselPair.exists_isIdempotentElem_mk_eq_of_finite_pair
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T04:31:30.522432+00:00
-- url     : https://prove2.me/submissions/e7cf2cb7-fd4d-446f-b2c9-bde4b83bee11

import Mathlib
import Definitions.hex_44.hex_50.Def_WeilConjectures_Etale_HenselianIdemFiniteHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HenselPair.exists_isIdempotentElem_mk_eq_of_finite_pair`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.Etale.HenselPair

universe u v

variable {A : Type u} [CommRing A]

variable {B : Type v} [CommRing B] [Algebra A B]

/-- Idempotents lift along $B\to B/IB$ for a finite algebra over a henselian pair -/
theorem _root_.solution (I : Ideal A) [HenselianRing A I]
    [Module.Finite A B] {ē : B ⧸ I.map (algebraMap A B)} (hē : IsIdempotentElem ē) :
    ∃ e : B, IsIdempotentElem e ∧ Ideal.Quotient.mk _ e = ē := by
  classical
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ē
  set J := I.map (algebraMap A B) with hJ
  rcases subsingleton_or_nontrivial A with hA | hA
  · have : Subsingleton B := Module.subsingleton A B
    exact ⟨y, Subsingleton.elim _ _, rfl⟩

  set z := y * y - y with hz
  have hzJ : z ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
    exact sub_eq_zero.mpr hē
  have hrange : LinearMap.range (Algebra.lmul A B z) ≤ I • ⊤ := by
    rintro _ ⟨c, rfl⟩
    rw [Ideal.smul_top_eq_map]
    exact J.mul_mem_right c hzJ
  obtain ⟨p, hpm, -, hpc, hpz⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero
      (R := A) (f := Algebra.lmul A B z) (I := I) hrange
  have hpz' : aeval z p = 0 := by
    have h := congrArg (fun φ : Module.End A B ↦ φ 1) hpz
    rw [Polynomial.aeval_algHom_apply] at h
    simpa using h
  set k := p.natDegree

  have hq : ∀ j, (p - X ^ k).coeff j ∈ I := by
    intro j
    rw [coeff_sub, coeff_X_pow]
    rcases lt_trichotomy j k with hj | rfl | hj
    · rw [if_neg hj.ne, sub_zero]
      exact Ideal.pow_le_self (by omega) (hpc j)
    · rw [if_pos rfl, hpm.coeff_natDegree, sub_self]; exact I.zero_mem
    · rw [if_neg hj.ne', sub_zero, coeff_eq_zero_of_natDegree_lt hj]; exact I.zero_mem

  set q : A[X] := X * (X - C 1) with hqdef
  have hqm : q.Monic := monic_X.mul (monic_X_sub_C 1)
  have hqdeg : q.natDegree ≠ 0 := by
    rw [hqdef, monic_X.natDegree_mul (monic_X_sub_C 1), natDegree_X, natDegree_X_sub_C]
    omega
  set f := p.comp q with hf
  have hfm : f.Monic := hpm.comp hqm hqdeg
  let C := AdjoinRoot f
  let x : C := AdjoinRoot.root f
  let bas := (AdjoinRoot.powerBasis' hfm).basis
  set JC : Ideal C := I.map (algebraMap A C)
  have haevalI : ∀ (r : A[X]) (t : C), (∀ j, r.coeff j ∈ I) → aeval t r ∈ JC := by
    intro r t hr
    rw [aeval_eq_sum_range]
    refine Ideal.sum_mem _ fun j _ ↦ ?_
    rw [Algebra.smul_def]
    exact JC.mul_mem_right _ (Ideal.mem_map_of_mem _ (hr j))
  have hfx : aeval x f = 0 := by
    change aeval (AdjoinRoot.root f) f = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

  set t := aeval x q with ht
  have htk : t ^ k ∈ JC := by
    have h0 : aeval t p = 0 := by rw [ht, ← aeval_comp, ← hf, hfx]
    have : t ^ k = - aeval t (p - X ^ k) := by
      rw [map_sub, h0, map_pow, aeval_X]; ring
    rw [this]
    exact JC.neg_mem (haevalI _ _ hq)

  have hcop : IsCoprime (X ^ (k + 1) : A[X]) ((X - 1) ^ (k + 1)) :=
    (show IsCoprime (X : A[X]) (X - 1) from ⟨1, -1, by ring⟩).pow
  obtain ⟨a, b', hab⟩ := hcop
  set w : C := aeval x (a * X ^ (k + 1)) with hw
  have hwidem : w * w - w ∈ JC := by
    have ht' : t ^ (k + 1) = x ^ (k + 1) * (x - 1) ^ (k + 1) := by
      rw [ht, hqdef, ← mul_pow]
      simp
    have h1 : w * w - w = - (aeval x a * aeval x b') * t ^ (k + 1) := by
      have h2 := congrArg (aeval x) hab
      simp only [map_add, map_mul, map_pow, aeval_X, map_sub, map_one] at h2
      rw [ht', hw]
      simp only [map_mul, map_pow, aeval_X]
      linear_combination (aeval x a * x ^ (k + 1)) * h2
    rw [h1, pow_succ]
    exact JC.mul_mem_left _ (JC.mul_mem_right _ htk)
  obtain ⟨ε, hε, hεw⟩ := exists_isIdempotentElem_sub_mem_of_basis bas I hwidem

  have hfy : aeval y f = 0 := by
    rw [hf, aeval_comp, hqdef]
    simp only [map_mul, aeval_X, map_sub, map_one]
    rw [show y * (y - 1) = z by rw [hz]; ring]
    exact hpz'
  let ρ : C →ₐ[A] B := AdjoinRoot.liftAlgHom f (Algebra.ofId A B) y hfy
  have hρx : ρ x = y := AdjoinRoot.liftAlgHom_root _ _ _ hfy
  have hρJ : ρ (ε - w) ∈ J := by
    have : (ρ : C →+* B) (ε - w) ∈ Ideal.map (ρ : C →+* B) (I.map (algebraMap A C)) :=
      Ideal.mem_map_of_mem (ρ : C →+* B) hεw
    rw [Ideal.map_map] at this
    rwa [show (ρ : C →+* B).comp (algebraMap A C) = algebraMap A B from ρ.comp_algebraMap] at this
  refine ⟨ρ ε, hε.map ρ, ?_⟩
  rw [map_sub, ← Ideal.Quotient.eq] at hρJ
  rw [hρJ, hw, ← Polynomial.aeval_algHom_apply, hρx, ← Ideal.Quotient.mkₐ_eq_mk A,
    ← Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk]
  exact aeval_eq_of_bezout hē k a b' hab

end WeilConjectures.Etale.HenselPair
end

end
