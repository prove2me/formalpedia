-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a064796
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:31:06.376642+00:00
-- url     : https://prove2.me/submissions/2333f2b7-8e19-4354-803e-306df6107c5d

import Mathlib
import Definitions.hex_44.hex_c0.Def_Sublemma_Rem_oeis_a064796

set_option autoImplicit false

open Problem

open Problem (f)

theorem C (n : ℕ) : f n = ((n + 1) / 2) * (n + 2 - (n + 1) / 2) := by
  let k := n / 2
  by_cases hp : n % 2 = 1
  · have h : (n + 1) * (n + 3) = (k + 1) * (k + 2) * 4 := by rw [show n = 2 * k + 1 by omega]; ring
    rw [f, if_pos hp, h, show (n + 1) / 2 = k + 1 by omega, show n + 2 - (k + 1) = k + 2 by omega]; omega
  · have h : n * (n + 4) = k * (k + 2) * 4 := by rw [show n = 2 * k by omega]; ring
    rw [f, if_neg hp, h, show (n + 1) / 2 = k by omega, show n + 2 - k = k + 2 by omega]; omega

theorem R {n : ℕ} (i : Fin n) : (finRotate n i).1 = if i.1 + 1 < n then i.1 + 1 else 0 := by
  have := i.neZero
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [show i.1 + 1 = n by omega, Nat.mod_self]

def Z {n : ℕ} (i : Fin n) : Fin n := ⟨if i.1 % 2 = 0 then i.1 / 2 else n - 1 - i.1 / 2, by split <;> omega⟩

theorem ZI (n : ℕ) : Function.Injective (@Z n) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [Z] at this
  ext; split at this <;> split at this <;> omega

theorem ZV {n : ℕ} (i : Fin n) : (Z i).1 + 1 = if i.1 % 2 = 0 then i.1 / 2 + 1 else n - i.1 / 2 := by
  simp only [Z]; split <;> omega

theorem P (n u v : ℕ) (hu : u ≤ (n + 1) / 2) (hv : u + v ≤ n + 2) : u * v ≤ f n := by
  rw [C]
  have : (n + 1) / 2 * 2 ≤ n + 1 := by omega
  generalize (n + 1) / 2 = m at *
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
  calc u * v ≤ u * (n + 2 - (u + d) + d) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by
      have : u ≤ n + 2 - (u + d) := by omega
      generalize n + 2 - (u + d) = w at *; nlinarith

theorem L (n : ℕ) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    ∃ i : Fin n, f n ≤ ((σ i : ℕ) + 1) * ((σ (finRotate n i) : ℕ) + 1) := by
  let m := n / 2
  let t (a : Fin n) := σ (finRotate n (σ.symm a))
  have ti : Function.Injective t := σ.injective.comp ((finRotate n).injective.comp σ.symm.injective)
  have t2 (a : Fin n) : (t (t a)).1 ≠ a := by
    intro h
    have h1 := R (σ.symm a); have h2 := R (finRotate n (σ.symm a))
    have := congrArg Fin.val (show finRotate n (finRotate n (σ.symm a)) = σ.symm a by
      simpa [t] using congrArg σ.symm (Fin.ext h))
    have := (σ.symm a).isLt
    split at h1 <;> split at h2 <;> omega
  suffices ∃ a : Fin n, f n ≤ (a.1 + 1) * ((t a).1 + 1) by
    obtain ⟨a, ha⟩ := this
    exact ⟨σ.symm a, by simpa only [t, σ.apply_symm_apply] using ha⟩
  by_cases hh : ∃ a : Fin n, m ≤ a.1 ∧ m ≤ (t a).1
  · obtain ⟨a, ha, hb⟩ := hh
    have : (t a).1 ≠ a.1 := fun h => t2 a (by rw [Fin.ext h, Fin.ext h])
    refine ⟨a, (show f n ≤ (m + 1) * (m + 2) by rw [C]; exact Nat.mul_le_mul (by omega) (by omega)).trans ?_⟩
    by_cases h : m + 1 ≤ (t a).1
    · exact Nat.mul_le_mul (by omega) (by omega)
    · rw [Nat.mul_comm (a.1 + 1)]; exact Nat.mul_le_mul (by omega) (by omega)
  · push Not at hh
    let H (j : Fin (n - m)) : Fin n := ⟨m + j.1, by omega⟩
    let D (j : Fin (n - m)) : Fin m := ⟨(t (H j)).1, hh _ (Nat.le_add_right _ _)⟩
    have hD : Function.Injective D := fun i j h => by
      have := congrArg Fin.val (ti (Fin.ext (congrArg (fun z : Fin m => z.1) h) : t (H i) = t (H j)))
      ext; simp only [H] at this; omega
    have hc : n - m ≤ m := by simpa using Fintype.card_le_of_injective D hD
    have hs := ((Fintype.bijective_iff_injective_and_card D).2 ⟨hD, by simp; omega⟩).2
    have hp (y : Fin n) (hy : y.1 < m) : ∃ j, t (H j) = y := by
      obtain ⟨j, hj⟩ := hs ⟨y.1, hy⟩
      exact ⟨j, Fin.ext (congrArg (fun z : Fin m => z.1) hj)⟩
    obtain ⟨j, hj⟩ := hp ⟨m - 1, by omega⟩ (by simp; omega)
    have hx : m ≤ (t ⟨m - 1, by omega⟩).1 := by
      by_contra! hl
      obtain ⟨k, hk⟩ := hp _ hl
      have := congrArg Fin.val (ti hk)
      simp only [H] at this; omega
    have : (t ⟨m - 1, by omega⟩).1 ≠ (H j).1 := fun he => t2 (H j) (by rw [hj, he])
    have hf : f n = m * (m + 2) := by
      rw [C, show (n + 1) / 2 = m by omega, show n + 2 - m = m + 2 by omega]
    simp only [H] at this
    by_cases h : m + 1 ≤ (t ⟨m - 1, by omega⟩).1
    · refine ⟨⟨m - 1, by omega⟩, ?_⟩
      rw [hf, show m - 1 + 1 = m by omega]; exact Nat.mul_le_mul_left _ (by omega)
    · refine ⟨H j, ?_⟩
      rw [hj, hf, show m - 1 + 1 = m by omega, Nat.mul_comm m]
      exact Nat.mul_le_mul_right _ (by simp only [H]; omega)

theorem solution : ∀ n : ℕ, 3 ≤ n →
    IsGreatest {m : ℕ | ∀ σ : Equiv.Perm (Fin n), ∃ i : Fin n,
      m ≤ ((σ i : ℕ) + 1) * ((σ (finRotate n i) : ℕ) + 1)} (f n) := fun n hn => ⟨L n hn, fun _ hb => by
  obtain ⟨i, hi⟩ := hb (Equiv.ofBijective Z ⟨ZI n, Finite.surjective_of_injective (ZI n)⟩)
  refine hi.trans ?_
  show ((Z i).1 + 1) * ((Z (finRotate n i)).1 + 1) ≤ f n
  have := R i
  rw [ZV, ZV]
  split at this <;> split <;> split <;> first
    | exact P n _ _ (by omega) (by omega)
    | (rw [Nat.mul_comm]; exact P n _ _ (by omega) (by omega))⟩
