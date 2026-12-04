-- Prove2me | solution 1 for SmallSecretLWE.Classical.observation_4_13
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:23:13.43321+00:00
-- url     : https://prove2.me/submissions/8ab9d7bd-a19e-4d6d-8155-28f3e512179f

import Mathlib
import Definitions.hex_c1.hex_09.Def_SmallSecretLWE_Classical_Kikuchi

open SmallSecretLWE.Classical

lemma obs413_mem {n q : ℕ} (l : ℕ) (R : ℝ) (x : Fin n → ZMod q) (j : Fin n) (b : ℕ) :
    (j.val, b) ∈ hashKey l R x ↔ x j ≠ 0 ∧ b = ((x j).val - 1) / hashWidth q l R := by
  unfold hashKey
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, hij, hb⟩
    have : i = j := Fin.ext hij
    subst this
    exact ⟨hi, hb.symm⟩
  · rintro ⟨hj, hb⟩
    exact ⟨j, hj, rfl, hb.symm⟩

lemma obs413_bucket (a b h : ℕ) (hh : 0 < h) (he : (a - 1) / h = (b - 1) / h)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : ((a : ℤ) - b).natAbs ≤ h - 1 := by
  have h1 := Nat.div_add_mod (a - 1) h
  have h2 := Nat.div_add_mod (b - 1) h
  have h3 := Nat.mod_lt (a - 1) hh
  have h4 := Nat.mod_lt (b - 1) hh
  rw [he] at h1
  omega

lemma obs413_cabs {q : ℕ} [NeZero q] (u v : ZMod q) :
    cabs (u - v) ≤ (((u.val : ℤ) - v.val).natAbs : ℝ) := by
  unfold cabs
  have hc : (((u - v).valMinAbs : ℤ) : ZMod q) = (((u.val : ℤ) - v.val : ℤ) : ZMod q) := by
    simp [ZMod.coe_valMinAbs]
  have := ZMod.natAbs_min_of_le_div_two q _ _ hc (ZMod.natAbs_valMinAbs_le _)
  rw [show |(((u - v).valMinAbs : ℤ) : ℝ)| = (((u - v).valMinAbs.natAbs : ℕ) : ℝ) by
    rw [Nat.cast_natAbs, Int.cast_abs]]
  exact_mod_cast this

theorem solution {n q : ℕ} [NeZero q] (l : ℕ) (R : ℝ) (hR₀ : 0 ≤ R)
    (hRq : R < (q : ℝ) / 2) (x y : Fin n → ZMod q) (hx : l0 x = l) (hy : l0 y = l)
    (h : hashKey l R x = hashKey l R y) :
    l1 (x - y) ≤ R := by
  set w := hashWidth q l R with hw
  have key : ∀ j, cabs ((x - y) j) ≤ if x j ≠ 0 then (⌊R / l⌋₊ : ℝ) else 0 := by
    intro j
    by_cases hxj : x j = 0
    · have hyj : y j = 0 := by
        by_contra hyj
        have hm := (obs413_mem l R y j _).2 ⟨hyj, rfl⟩
        rw [← h] at hm
        exact (obs413_mem l R x j _).1 hm |>.1 hxj
      simp [hxj, hyj, cabs]
    · have hm := (obs413_mem l R x j _).2 ⟨hxj, rfl⟩
      rw [h] at hm
      obtain ⟨hyj, hb⟩ := (obs413_mem l R y j _).1 hm
      simp only [ne_eq, hxj, not_false_eq_true, if_true, Pi.sub_apply]
      have hq : 1 < q := by
        by_contra hq
        have : q = 1 := by have := NeZero.pos q; omega
        subst this
        exact hxj (Subsingleton.elim _ _)
      have hwpos : 0 < w := by
        simp only [hw, hashWidth]; omega
      have hwle : w - 1 ≤ ⌊R / l⌋₊ := by
        simp only [hw, hashWidth]; omega
      have ha : 1 ≤ (x j).val := Nat.one_le_iff_ne_zero.2 ((ZMod.val_ne_zero _).2 hxj)
      have hb' : 1 ≤ (y j).val := Nat.one_le_iff_ne_zero.2 ((ZMod.val_ne_zero _).2 hyj)
      have hd := obs413_bucket _ _ _ hwpos hb ha hb'
      refine (obs413_cabs _ _).trans ?_
      exact_mod_cast hd.trans hwle
  calc l1 (x - y) = ∑ j, cabs ((x - y) j) := rfl
    _ ≤ ∑ j, if x j ≠ 0 then (⌊R / l⌋₊ : ℝ) else 0 := Finset.sum_le_sum fun j _ => key j
    _ = l * (⌊R / l⌋₊ : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [show (Finset.univ.filter fun j => x j ≠ 0).card = l from hx]
    _ ≤ R := by
      rcases Nat.eq_zero_or_pos l with hl | hl
      · simp [hl, hR₀]
      · have hlr : (0 : ℝ) < l := by exact_mod_cast hl
        have := Nat.floor_le (div_nonneg hR₀ hlr.le)
        calc (l : ℝ) * ⌊R / l⌋₊ ≤ l * (R / l) := by gcongr
          _ = R := by field_simp
