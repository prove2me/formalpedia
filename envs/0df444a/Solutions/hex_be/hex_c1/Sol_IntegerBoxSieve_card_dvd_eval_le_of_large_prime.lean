-- Prove2me | solution 1 for IntegerBoxSieve.card_dvd_eval_le_of_large_prime
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:51:03.722369+00:00
-- url     : https://prove2.me/submissions/4a9bc2e6-d07f-4880-8462-7050ee145578

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve

set_option autoImplicit false


section



namespace IntegerBoxSieve

open scoped Classical



/-- A common divisor bigger than the entire coordinate interval can
contribute at most one lift for each residue root. -/
theorem _root_.solution (A : Polynomial ℤ) (p N : ℕ) (hp : p.Prime)
    (hN : 2*N < p) (hA : ¬ (p : ℤ) ∣ A.leadingCoeff) :
    (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun t => (p : ℤ) ∣ A.eval t).card) ≤
      A.natDegree := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let g := Int.castRingHom (ZMod p)
  let F := A.map g
  have hlead : g A.leadingCoeff ≠ 0 := fun hz =>
    hA ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
  have hF : F ≠ 0 := by
    intro hz
    have h := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero g hlead
    change F.leadingCoeff = g A.leadingCoeff at h
    rw [hz,Polynomial.leadingCoeff_zero] at h
    exact hlead h.symm
  have h₁ : (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun t => (p : ℤ) ∣ A.eval t).card) ≤
      F.roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun t : ℤ => (t : ZMod p))
    · intro t ht
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hF).mpr
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Finset.mem_filter.mp ht).2
      rw [Polynomial.IsRoot]
      change (A.map g).eval (g t) = 0
      rw [Polynomial.eval_map,Polynomial.eval₂_at_apply]
      exact hd
    · intro t ht s hs he
      obtain ⟨ht₀,ht₁⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
      obtain ⟨hs₀,hs₁⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
      have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
      have hab : (s-t).natAbs < p := by
        rcases Int.natAbs_eq (s-t) with h | h <;> omega
      have hz : s-t = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hab)
      omega
  exact h₁.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))







end IntegerBoxSieve

end
