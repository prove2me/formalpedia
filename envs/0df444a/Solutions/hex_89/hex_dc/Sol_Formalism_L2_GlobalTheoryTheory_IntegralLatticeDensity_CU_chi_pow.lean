-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU.chi_pow
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:03:28.589127+00:00
-- url     : https://prove2.me/submissions/2993196a-62fd-476d-a4e3-47c0dd7532ab

import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
open scoped Pointwise
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU

namespace Aux
variable (D : D7)
theorem inv (x : D.host.E) : D.host.conj (D.host.conj x) = x := by
  have h : D.host.conj * D.host.conj = 1 := by
    show D.host.gal.symm _ * D.host.gal.symm _ = 1
    rw [← map_mul]
    refine (congrArg D.host.gal.symm ?_).trans (map_one D.host.gal.symm)
    refine Prod.ext ?_ (one_mul 1)
    unfold Formalism.HC.Frame.cc
    first
      | rfl
      | (show _ * _ = _; rfl)
      | (simp only [Prod.mk_mul_mk, Prod.fst_mul]; decide)
  have := congrArg (fun f => f x) h
  simpa [AlgEquiv.mul_apply] using this

theorem mem_cS (I : IdE D) (x : D.host.E) : x ∈ cS D I ↔ D.host.conj x ∈ I := Iff.rfl

theorem conj_mem_mul {I J K : IdE D} (h : ∀ a ∈ I, ∀ b ∈ J, D.host.conj (a * b) ∈ K) :
    ∀ x ∈ I * J, D.host.conj x ∈ K := by
  intro x hx
  refine Submodule.mul_induction_on (C := fun x => D.host.conj x ∈ K) hx (fun a ha b hb => h a ha b hb)
    (fun a b ha hb => ?_)
  rw [map_add]; exact K.add_mem ha hb

theorem cS_mul (I J : IdE D) : cS D (I * J) = cS D I * cS D J := by
  apply le_antisymm
  · intro x hx
    have key : ∀ y ∈ I * J, D.host.conj y ∈ cS D I * cS D J := by
      refine conj_mem_mul D (fun a ha b hb => ?_)
      rw [map_mul]
      refine Submodule.mul_mem_mul ?_ ?_
      · rw [mem_cS, inv]; exact ha
      · rw [mem_cS, inv]; exact hb
    have := key _ hx
    rwa [inv] at this
  · refine Submodule.mul_le.2 (fun a ha b hb => ?_)
    rw [mem_cS, map_mul]
    exact Submodule.mul_mem_mul ha hb

theorem cS_one : cS D 1 = 1 := by
  apply le_antisymm
  · intro x hx
    rw [mem_cS, Submodule.mem_one] at hx
    obtain ⟨r, hr⟩ := hx
    rw [Submodule.mem_one]
    refine ⟨conjO D r, ?_⟩
    show D.host.conj (r : D.host.E) = x
    have : (r : D.host.E) = D.host.conj x := hr
    rw [this, inv]
  · intro x hx
    rw [Submodule.mem_one] at hx
    obtain ⟨r, hr⟩ := hx
    rw [mem_cS, Submodule.mem_one]
    refine ⟨conjO D r, ?_⟩
    show D.host.conj (r : D.host.E) = D.host.conj x
    exact congrArg _ hr

theorem cS_pow (I : IdE D) (k : ℕ) : cS D (I ^ k) = cS D I ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, cS_one]
  | succ n ih => rw [pow_succ, pow_succ, cS_mul, ih]

theorem n1_iff (I : IdE D) : N1 D I ↔ I * cS D I = 1 := by
  constructor
  · rintro ⟨J, hJ, h⟩
    have : J = cS D I := by
      ext x; exact hJ x
    rwa [this] at h
  · intro h
    exact ⟨cS D I, fun _ => Iff.rfl, h⟩

theorem n1_pow {I : IdE D} (h : N1 D I) (k : ℕ) : N1 D (I ^ k) := by
  rw [n1_iff] at h ⊢
  rw [cS_pow, ← mul_pow, h, one_pow]

theorem chi_pow (χ : IdE D → ℂ) (hχ : IsChi D χ) {I : IdE D} (ha : N1 D I) (k : ℕ) (hk : 1 ≤ k) :
    χ (I ^ k) = χ I ^ k := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_one, pow_one]
  | succ n hn ih => rw [pow_succ, hχ.1 _ _ (n1_pow D ha n) ha, ih, pow_succ]
end Aux
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
variable (D : D7)
theorem _root_.solution (χ : IdE D → ℂ) (hχ : IsChi D χ) {𝔞 : IdE D} (ha : N1 D 𝔞) (k : ℕ) (hk : 1 ≤ k) :
    χ (𝔞 ^ k) = χ 𝔞 ^ k  := by
  exact Aux.chi_pow D χ hχ ha k hk

