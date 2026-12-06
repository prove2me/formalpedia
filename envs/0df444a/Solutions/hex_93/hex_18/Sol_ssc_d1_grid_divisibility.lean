-- Prove2me | solution 1 for ssc_d1_grid_divisibility
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:27.601776+00:00
-- url     : https://prove2.me/submissions/3f8032f6-56f2-4f34-ad5c-c721e53f135e

import Definitions.hex_b5.hex_70.Def_SscGrid
import Theorems.hex_5a.hex_5e.Thm_ssc_d1_difference_grid
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
private theorem dividesSize {a : ℕ} (z : Ssc.D1.Grid a) :
    Ssc.D1.dyadicContent z ∣ ((2^(a+1):ℕ):ℤ) := by
  unfold Ssc.D1.dyadicContent
  exact_mod_cast Nat.gcd_dvd_right z.val (2^(a+1))

private theorem dividesDifference {a : ℕ} (t q : Ssc.D1.Grid a) :
    Ssc.D1.dyadicContent (t-q) ∣ (t.val : ℤ)-q.val := by
  let N := 2^(a+1)
  let z := t-q
  have congr : (t.val:ℤ)-(q.val:ℤ) ≡ (z.val:ℤ) [ZMOD (N:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    dsimp [N,z]
    push_cast
    simp
  have h1 : Ssc.D1.dyadicContent z ∣ (z.val:ℤ) := by
    unfold Ssc.D1.dyadicContent
    exact_mod_cast Nat.gcd_dvd_left z.val (2^(a+1))
  have h2 := dvd_trans (dividesSize z) congr.dvd
  have same : Ssc.D1.dyadicContent z ∣
      (z.val:ℤ) - ((z.val:ℤ) - ((t.val:ℤ) - q.val)) := dvd_sub h1 h2
  simpa only [sub_sub_cancel] using same

theorem solution (a : ℕ) (t r : Ssc.D1.Grid a) :
    Polynomial.C (Ssc.D1.commonContent a) ∣ Ssc.D1.shiftedNumerator t r := by
  classical
  let swap := Equiv.swap r t
  have st : swap r = t := Equiv.swap_apply_left _ _
  have perm : (Finset.univ.erase r).prod (fun q => Ssc.D1.dyadicContent (t-swap q)) =
      (Finset.univ.erase t).prod (fun q => Ssc.D1.dyadicContent (t-q)) := by
    apply Finset.prod_bij (fun q _ => swap q)
    · intro q h
      exact Finset.mem_erase.mpr ⟨fun eq => (Finset.mem_erase.mp h).1
        (swap.injective (eq.trans st.symm)),Finset.mem_univ _⟩
    · exact fun _ _ _ _ eq => swap.injective eq
    · intro y hy
      refine ⟨swap.symm y,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,swap.apply_symm_apply _⟩
      intro eq
      exact (Finset.mem_erase.mp hy).1 ((swap.symm_apply_eq.mp eq).trans st)
    · intros
      rfl
  have common := perm.trans (ssc_d1_difference_grid a t Ssc.D1.dyadicContent)
  change Polynomial.C (Ssc.D1.commonContent a) ∣ _
  rw [show Ssc.D1.commonContent a = _ from common.symm, map_prod]
  apply Finset.prod_dvd_prod_of_dvd
  intro q hq
  have size := map_dvd Polynomial.C (dividesSize (t-swap q))
  apply dvd_add _ (dvd_mul_of_dvd_left size _)
  by_cases eq : q = t
  · subst q
    simp
  · have nonswap : swap q = q := Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hq).1 eq
    rw [nonswap]
    exact map_dvd Polynomial.C (dividesDifference t q)
