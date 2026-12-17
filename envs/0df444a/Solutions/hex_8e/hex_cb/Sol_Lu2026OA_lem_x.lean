-- Prove2me | solution 1 for Lu2026OA.lem_x
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T15:51:10.031367+00:00
-- url     : https://prove2.me/submissions/317a9fa7-aa36-4720-84b9-d26d9083ec3c

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

open Lu2026OA

namespace A_LuX

def Good (s : ℕ) (x : ZMod (3 * s)) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ 2 * k < 3 * s ∧ (x = k ∨ x = -k)

lemma good_neg {s : ℕ} {x : ZMod (3 * s)} (h : Good s x) : Good s (-x) := by
  obtain ⟨k, h1, h2, h3 | h3⟩ := h
  · exact ⟨k, h1, h2, Or.inr (by rw [h3])⟩
  · exact ⟨k, h1, h2, Or.inl (by rw [h3, neg_neg])⟩

lemma good_int {s : ℕ} (a : ℤ) (h : (1 ≤ a ∧ 2 * a < 3 * (s : ℤ)) ∨ (1 ≤ -a ∧ -2 * a < 3 * (s : ℤ))) :
    Good s (a : ZMod (3 * s)) := by
  rcases h with h | h
  · refine ⟨a.toNat, by omega, by omega, Or.inl ?_⟩
    have : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
    rw [← this]; push_cast; rfl
  · refine ⟨(-a).toNat, by omega, by omega, Or.inr ?_⟩
    have : (((-a).toNat : ℕ) : ℤ) = -a := Int.toNat_of_nonneg (by omega)
    have h' : a = -(((-a).toNat : ℕ) : ℤ) := by omega
    conv_lhs => rw [h']
    push_cast; rfl

lemma good_ne_zero {s : ℕ} {x : ZMod (3 * s)} (h : Good s x) : x ≠ 0 := by
  obtain ⟨k, h1, h2, h3⟩ := h
  have hk : (k : ZMod (3 * s)) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  rcases h3 with h3 | h3
  · rwa [h3]
  · rw [h3]; exact neg_ne_zero.mpr hk

lemma ne_zero_good {s : ℕ} (hs : s % 2 = 1) (y : ZMod (3 * s)) (hy : y ≠ 0) : Good s y := by
  have : NeZero (3 * s) := ⟨by omega⟩
  have hv : y.val < 3 * s := ZMod.val_lt y
  have hv0 : y.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
  have hy' : y = (y.val : ZMod (3 * s)) := (ZMod.natCast_zmod_val y).symm
  by_cases hc : 2 * y.val < 3 * s
  · exact ⟨y.val, by omega, hc, Or.inl hy'⟩
  · refine ⟨3 * s - y.val, by omega, by omega, Or.inr ?_⟩
    rw [Nat.cast_sub hv.le, ZMod.natCast_self]
    rw [hy']; simp


lemma odd_of_cop {s : ℕ} (hcop : Nat.Coprime s 6) : s % 6 = 1 ∨ s % 6 = 5 := by
  have h2 : ¬ 2 ∣ s := fun h => by
    have := Nat.dvd_gcd h (by norm_num : 2 ∣ 6); rw [hcop] at this; norm_num at this
  have h3 : ¬ 3 ∣ s := fun h => by
    have := Nat.dvd_gcd h (by norm_num : 3 ∣ 6); rw [hcop] at this; norm_num at this
  omega

lemma C_fst (s : ℕ) : (Cquad s).1 = 0 := by
  unfold Cquad; split_ifs <;> simp [mkQ]

lemma P_good (s : ℕ) (hs : 5 ≤ s) (hodd : s % 2 = 1) :
    ∀ q ∈ Pset s, (q ≠ Cquad s → Good s q.1) ∧ Good s q.2.1 ∧ Good s q.2.2.1 := by
  have hm : s = 2 * ((s - 1) / 2) + 1 := by omega
  intro q hq
  unfold Pset at hq
  split_ifs at hq with h1
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc] at hq
    rcases hq with ⟨j, hj, rfl⟩ | rfl | rfl
    · refine ⟨fun _ => good_int _ (by omega), good_int _ (by omega), good_int _ (by omega)⟩
    · refine ⟨fun _ => good_int _ (by omega), good_int _ (by omega), good_int _ (by omega)⟩
    · refine ⟨fun h => absurd ?_ h, good_int _ (by omega), good_int _ (by omega)⟩
      unfold Cquad; rw [if_pos h1]
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc] at hq
    rcases hq with ⟨j, hj, rfl⟩ | rfl | rfl | rfl
    · refine ⟨fun _ => good_int _ (by omega), good_int _ (by omega), good_int _ (by omega)⟩
    · refine ⟨fun _ => good_int _ (by omega), good_int _ (by omega), good_int _ (by omega)⟩
    · refine ⟨fun _ => good_int _ (by omega), good_int _ (by omega), good_int _ (by omega)⟩
    · refine ⟨fun h => absurd ?_ h, good_int _ (by omega), good_int _ (by omega)⟩
      unfold Cquad; rw [if_neg h1]

lemma mem_H (s : ℕ) (q : Quad (ZMod (3 * s))) : q ∈ Hset s ↔
    q = rho s (Cquad s) ∨ (q ∈ Pset s ∧ q ≠ Cquad s) ∨
    (∃ q' ∈ Pset s, q' ≠ Cquad s ∧ rho s q' = q) ∨
    (∃ q' ∈ Pset s, q' ≠ Cquad s ∧ rho s (rho s q') = q) := by
  unfold Hset
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro (((h | ⟨h1, h2⟩) | ⟨q', ⟨h1, h2⟩, h3⟩) | ⟨q', ⟨h1, h2⟩, h3⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨q', h2, h1, h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨q', h2, h1, h3⟩))
  · rintro (h | ⟨h1, h2⟩ | ⟨q', h1, h2, h3⟩ | ⟨q', h1, h2, h3⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr ⟨h2, h1⟩))
    · exact Or.inl (Or.inr ⟨q', ⟨h2, h1⟩, h3⟩)
    · exact Or.inr ⟨q', ⟨h2, h1⟩, h3⟩

lemma H_good (s : ℕ) (hs : 5 ≤ s) (hodd : s % 2 = 1) : ∀ q ∈ Hset s, Good s q.1 := by
  intro q hq
  rw [mem_H] at hq
  rcases hq with rfl | ⟨h1, h2⟩ | ⟨q', h1, h2, rfl⟩ | ⟨q', h1, h2, rfl⟩
  · have hC : Cquad s ∈ Pset s := by
      unfold Cquad Pset; split_ifs <;> simp
    exact (P_good s hs hodd _ hC).2.1
  · exact (P_good s hs hodd _ h1).1 h2
  · exact (P_good s hs hodd _ h1).2.1
  · exact (P_good s hs hodd _ h1).2.2


lemma cast_eq {n : ℕ} {a : ℤ} {k : ℕ} (h : a = k) : (a : ZMod n) = k := by rw [h]; simp
lemma cast_eq_neg {n : ℕ} {a : ℤ} {k : ℕ} (h : a = -k) : (a : ZMod n) = -k := by rw [h]; simp

lemma ne_C {s : ℕ} {q : Quad (ZMod (3 * s))} (h : q.1 ≠ 0) : q ≠ Cquad s := by
  rintro rfl; exact h (C_fst s)

lemma memH0 {s : ℕ} {q : Quad (ZMod (3 * s))} (hq : q ∈ Pset s) (h : q.1 ≠ 0) : q ∈ Hset s :=
  (mem_H s q).2 (Or.inr (Or.inl ⟨hq, ne_C h⟩))
lemma memH1 {s : ℕ} {q : Quad (ZMod (3 * s))} (hq : q ∈ Pset s) (h : q.1 ≠ 0) :
    rho s q ∈ Hset s :=
  (mem_H s _).2 (Or.inr (Or.inr (Or.inl ⟨q, hq, ne_C h, rfl⟩)))
lemma memH2 {s : ℕ} {q : Quad (ZMod (3 * s))} (hq : q ∈ Pset s) (h : q.1 ≠ 0) :
    rho s (rho s q) ∈ Hset s :=
  (mem_H s _).2 (Or.inr (Or.inr (Or.inr ⟨q, hq, ne_C h, rfl⟩)))
lemma memHC (s : ℕ) : rho s (Cquad s) ∈ Hset s := (mem_H s _).2 (Or.inl rfl)

lemma P1j {s : ℕ} (h1 : s % 6 = 1) (j : ℕ) (hj : 2 ≤ j ∧ j ≤ (s - 1) / 2) :
    mkQ s (j : ℤ) ((j : ℤ) + (((s - 1) / 2 : ℕ) : ℤ)) ((j : ℤ) + 2 * (((s - 1) / 2 : ℕ) : ℤ))
      ((s : ℤ) * (j : ℤ)) ∈ Pset s := by
  unfold Pset; rw [if_pos h1]
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, by simp; omega, rfl⟩)

lemma P1D {s : ℕ} (h1 : s % 6 = 1) :
    mkQ s 1 (-3 * (((s - 1) / 2 : ℕ) : ℤ) - 1) (-2 * (((s - 1) / 2 : ℕ) : ℤ) - 1)
      (2 * (((s - 1) / 2 : ℕ) : ℤ) + 1) ∈ Pset s := by
  unfold Pset; rw [if_pos h1]; simp

lemma P5j {s : ℕ} (h5 : ¬ s % 6 = 1) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ (s - 1) / 2 - 2) :
    mkQ s (j : ℤ) ((j : ℤ) - 2 * (((s - 1) / 2 : ℕ) : ℤ) - 2)
      ((j : ℤ) + 2 * (((s - 1) / 2 : ℕ) : ℤ) + 2) (-(s : ℤ) * (j : ℤ)) ∈ Pset s := by
  unfold Pset; rw [if_neg h5]
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, by simp; omega, rfl⟩)

lemma P5E1 {s : ℕ} (h5 : ¬ s % 6 = 1) :
    mkQ s (-(((s - 1) / 2 : ℕ) : ℤ) - 3) (((s - 1) / 2 : ℕ) : ℤ)
      (-(((s - 1) / 2 : ℕ) : ℤ) - 2) 0 ∈ Pset s := by
  unfold Pset; rw [if_neg h5]; simp

lemma P5E2 {s : ℕ} (h5 : ¬ s % 6 = 1) :
    mkQ s (-3 * (((s - 1) / 2 : ℕ) : ℤ) - 1) (1 - (((s - 1) / 2 : ℕ) : ℤ))
      (-(((s - 1) / 2 : ℕ) : ℤ) - 1) (2 * (((s - 1) / 2 : ℕ) : ℤ) + 1) ∈ Pset s := by
  unfold Pset; rw [if_neg h5]; simp

lemma H_cover (s : ℕ) (hs : 5 ≤ s) (h6 : s % 6 = 1 ∨ s % 6 = 5) (k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : 2 * k < 3 * s) : ∃ q ∈ Hset s, q.1 = (k : ZMod (3 * s)) ∨ q.1 = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * ((s - 1) / 2) + 1 := by omega
  set m := (s - 1) / 2 with hmdef
  rcases h6 with h1 | h5
  · by_cases c1 : k = 1
    · refine ⟨_, memH0 (P1D h1) (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ]; exact Or.inl (cast_eq (by omega))
    by_cases c2 : k ≤ m
    · refine ⟨_, memH0 (P1j h1 k (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ]; exact Or.inl (cast_eq (by omega))
    by_cases c3 : k = m + 1
    · refine ⟨_, memHC s, ?_⟩
      unfold Cquad; rw [if_pos h1]
      simp only [mkQ, rho]; exact Or.inl (cast_eq (by omega))
    by_cases c4 : k ≤ 2 * m
    · refine ⟨_, memH1 (P1j h1 (k - m) (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inl (cast_eq (by omega))
    by_cases c5 : k = 2 * m + 1
    · refine ⟨_, memH2 (P1D h1) (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inr (cast_eq_neg (by omega))
    by_cases c6 : k ≤ 3 * m
    · refine ⟨_, memH2 (P1j h1 (k - 2 * m) (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inl (cast_eq (by omega))
    · refine ⟨_, memH1 (P1D h1) (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inr (cast_eq_neg (by omega))
  · have h5' : ¬ s % 6 = 1 := by omega
    by_cases c1 : k ≤ m - 2
    · refine ⟨_, memH0 (P5j h5' k (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ]; exact Or.inl (cast_eq (by omega))
    by_cases c2 : k = m - 1
    · refine ⟨_, memH1 (P5E2 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inr (cast_eq_neg (by omega))
    by_cases c3 : k = m
    · refine ⟨_, memH1 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inl (cast_eq (by omega))
    by_cases c4 : k = m + 1
    · refine ⟨_, memH2 (P5E2 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inr (cast_eq_neg (by omega))
    by_cases c5 : k = m + 2
    · refine ⟨_, memH2 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inr (cast_eq_neg (by omega))
    by_cases c6 : k = m + 3
    · refine ⟨_, memH0 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ]; exact Or.inr (cast_eq_neg (by omega))
    by_cases c7 : k ≤ 2 * m + 1
    · refine ⟨_, memH1 (P5j h5' (2 * m + 2 - k) (by omega))
        (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inr (cast_eq_neg (by omega))
    by_cases c8 : k = 2 * m + 2
    · refine ⟨_, memHC s, ?_⟩
      unfold Cquad; rw [if_neg h5']
      simp only [mkQ, rho]; exact Or.inr (cast_eq_neg (by omega))
    by_cases c9 : k ≤ 3 * m
    · refine ⟨_, memH2 (P5j h5' (k - 2 * m - 2) (by omega))
        (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inl (cast_eq (by omega))
    · refine ⟨_, memH0 (P5E2 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ]; exact Or.inr (cast_eq_neg (by omega))

end A_LuX

theorem solution (s : ℕ) (hs : 5 ≤ s) (hcop : Nat.Coprime s 6) :
    ∀ y : ZMod (3 * s), y ≠ 0 ↔
      y ∈ ((Lu2026OA.Hset s).image (fun q => q.1) ∪ (Lu2026OA.Hset s).image (fun q => -q.1)) := by
  have h6 := A_LuX.odd_of_cop hcop
  have hodd : s % 2 = 1 := by omega
  intro y
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · intro hy
    obtain ⟨k, hk1, hk2, hk | hk⟩ := A_LuX.ne_zero_good hodd y hy
    · obtain ⟨q, hq, h | h⟩ := A_LuX.H_cover s hs h6 k hk1 hk2
      · exact Or.inl ⟨q, hq, by rw [h, hk]⟩
      · exact Or.inr ⟨q, hq, by rw [h, hk, neg_neg]⟩
    · obtain ⟨q, hq, h | h⟩ := A_LuX.H_cover s hs h6 k hk1 hk2
      · exact Or.inr ⟨q, hq, by rw [h, hk]⟩
      · exact Or.inl ⟨q, hq, by rw [h, hk]⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact A_LuX.good_ne_zero (A_LuX.H_good s hs hodd q hq)
    · exact A_LuX.good_ne_zero (A_LuX.good_neg (A_LuX.H_good s hs hodd q hq))
