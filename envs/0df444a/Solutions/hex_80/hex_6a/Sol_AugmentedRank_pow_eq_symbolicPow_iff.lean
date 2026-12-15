-- Prove2me | solution 1 for AugmentedRank.pow_eq_symbolicPow_iff
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:27:45.819014+00:00
-- url     : https://prove2.me/submissions/6f177952-0c6c-4bf0-bec9-9059c6436d91

import Mathlib
import Definitions.hex_1a.hex_4a.Def_AR_Ideal
import Theorems.hex_56.hex_b5.Thm_AugmentedRank_PowMem_symbMem
import Theorems.hex_7a.hex_ba.Thm_AugmentedRank_mem_sqfreeIdeal_pow_iff
import Theorems.hex_05.hex_ca.Thm_AugmentedRank_mem_symbolicPow_iff

section
open Finset MvPolynomial Pointwise

namespace AugmentedRank

variable {n : ℕ} {K : Type*} [Field K]

lemma mem_iff_monomial_mem {J : Ideal (MvPolynomial (Fin n) K)} {Q : (Fin n → ℕ) → Prop}
    (hJ : ∀ f, f ∈ J ↔ ∀ s ∈ f.support, Q s) (s : Fin n →₀ ℕ) :
    monomial s (1 : K) ∈ J ↔ Q s := by
  rw [hJ]; simp

end AugmentedRank
end

open Finset MvPolynomial Pointwise
open AugmentedRank
variable {n : ℕ} {K : Type*} [Field K]
theorem solution {E : Finset (Finset (Fin n))} {t : ℕ} :
    sqfreeIdeal K E ^ t = symbolicPow (sqfreeIdeal K E) t ↔
      ∀ a : Fin n → ℕ, SymbMem E t a → PowMem E t a := by
  constructor
  · intro h a ha
    have hs := (mem_iff_monomial_mem (K := K) (fun f => mem_symbolicPow_iff (E := E) (t := t))
      (Finsupp.equivFunOnFinite.symm a)).2 (by simpa using ha)
    rw [← h] at hs
    simpa using (mem_iff_monomial_mem (K := K) (fun f => mem_sqfreeIdeal_pow_iff (E := E) (t := t))
      (Finsupp.equivFunOnFinite.symm a)).1 hs
  · intro h
    ext f
    rw [mem_sqfreeIdeal_pow_iff, mem_symbolicPow_iff]
    exact forall₂_congr fun s _ => ⟨PowMem.symbMem, h s⟩
