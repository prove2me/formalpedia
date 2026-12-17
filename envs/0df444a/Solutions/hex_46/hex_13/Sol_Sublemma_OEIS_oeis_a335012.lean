-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a335012
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:58.507617+00:00
-- url     : https://prove2.me/submissions/17a48a73-9cb9-4c13-9d89-d4152f1a8ff9

import Mathlib
import Definitions.hex_85.hex_e2.Def_Sublemma_Rem_oeis_a335012

set_option autoImplicit false

open Problem

open Finset Problem

private abbrev f (n j : ℕ) : ZMod n := repunit (j + 1)
private abbrev residues (n : ℕ) := (range n).image (f n)

private lemma order_dvd {n : ℕ} (hc : n.Coprime 10) : orderOf (10 : ZMod n) ∣ n.totient := by
  apply orderOf_dvd_of_pow_eq_one
  simpa using (ZMod.natCast_eq_natCast_iff _ 1 n).mpr (Nat.ModEq.pow_totient hc.symm)

private lemma card_order {n : ℕ} (hn : 0 < n) (hc : n.Coprime 10) (h3 : ¬ 3 ∣ n) :
    (residues n).card = orderOf (10 : ZMod n) := by
  let x : ZMod n := 10
  have hu : IsUnit x := (ZMod.isUnit_iff_coprime 10 n).2 hc.symm
  have h9 : IsUnit (9 : ZMod n) :=
    (ZMod.isUnit_iff_coprime 9 n).2 ((Nat.prime_three.coprime_iff_not_dvd.2 h3).pow_left 2)
  let g (v : ZMod n) := 9 * v + 1
  have inj : Function.Injective g := fun _ _ h => h9.mul_right_inj.mp (add_right_cancel h)
  have hmap : (residues n).image g = ((range n).image (x ^ ·)).image (· * x) := by
    simp only [residues, image_image]
    apply image_congr
    intro j _
    change 9 * (repunit (j + 1) : ZMod n) + 1 = x ^ j * x
    rw [← pow_succ]
    have eq : repunit (j + 1) * 9 + 1 = 10 ^ (j + 1) := geom_sum_mul_add 9 _
    simpa [x, mul_comm] using congrArg (Nat.cast : ℕ → ZMod n) eq
  have hd := order_dvd hc
  have ht := Nat.totient_pos.mpr hn
  have heq : (range n).image (x ^ ·) = (range (orderOf x)).image (x ^ ·) := by
    apply Subset.antisymm
    · rintro v hv
      obtain ⟨j, _, rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨_, mem_range.mpr (Nat.mod_lt j (Nat.pos_of_dvd_of_pos hd ht)), pow_mod_orderOf x j⟩
    · exact image_mono _ (range_mono ((Nat.le_of_dvd ht hd).trans (Nat.totient_le n)))
  rw [← card_image_of_injective _ inj, hmap, card_image_of_injective _ (fun _ _ h => hu.mul_left_inj.mp h),
    heq, card_image_of_injOn, card_range]
  exact fun _ ha _ hb => pow_injOn_Iio_orderOf (mem_range.mp ha) (mem_range.mp hb)

-- A collision gives a positive period d < n. If only one residue is missing,
-- d must equal n - 1, yet reduction modulo three forces 3 ∣ d.
private lemma three_excludes {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) (hc : n.Coprime 10) :
    (residues n).card ≠ n - 1 := by
  intro hcard
  have hlt : (residues n).card < (range n).card := by rw [hcard, card_range]; omega
  obtain ⟨i, hi, j, hj, hne, he⟩ := exists_ne_map_eq_of_card_image_lt hlt
  have pair : ∃ a b, a < b ∧ b < n ∧ f n a = f n b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, mem_range.mp hj, he⟩
    · exact ⟨j, i, h, mem_range.mp hi, he.symm⟩
  obtain ⟨a, b, hab, hbn, he⟩ := pair
  let d := b - a
  have hd : 0 < d := by dsimp [d]; omega
  have shift (t : ℕ) : f n (t + d) = f n t + 10 ^ (t + 1) * (repunit d : ZMod n) := by
    simp [f, repunit, show t + d + 1 = t + 1 + d by omega, sum_range_add, pow_add, mul_sum]
  have hz := shift a
  rw [show a + d = b by dsimp [d]; omega, ← he] at hz
  have hu := (ZMod.isUnit_iff_coprime 10 n).2 hc.symm
  have zero : (repunit d : ZMod n) = 0 := (hu.pow (a + 1)).mul_right_inj.mp (by simpa using hz.symm)
  have per : Function.Periodic (f n) d := fun t => by simp [shift, zero]
  have sub : residues n ⊆ (range d).image (f n) := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_, mem_range.mpr (Nat.mod_lt t hd), per.map_mod_nat t⟩
  have le := (card_le_card sub).trans card_image_le
  rw [hcard, card_range] at le
  have mod3 := (ZMod.natCast_eq_zero_iff _ 3).2 (h3.trans ((ZMod.natCast_eq_zero_iff _ n).1 zero))
  have one : (10 : ZMod 3) = 1 := by decide
  simp [repunit, one] at mod3
  have := (ZMod.natCast_eq_zero_iff d 3).1 mod3
  dsimp [d] at *
  omega

-- All repunits are 1 modulo any prime common to n and 10, excluding both 0 and 2.
private lemma nonunit_excludes {n : ℕ} (hn : 2 < n) (hc : ¬ n.Coprime 10) :
    (residues n).card ≠ n - 1 := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨p, hp, hpn, hp10⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff 10 p).2 hp10
  have hmap {x : ZMod n} (hx : x ∈ residues n) : ZMod.castHom hpn (ZMod p) x = 1 := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    rw [f, map_natCast]
    simp [repunit, sum_range_succ', pow_succ, show (10 : ZMod p) = 0 from hz]
  have distinct : (2 : ZMod n) ≠ 0 := by
    intro e
    exact hn.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).1 e))
  have sub : residues n ⊆ (univ.erase (0 : ZMod n)).erase 2 := by
    intro x hx
    have h := hmap hx
    simp only [mem_erase, mem_univ, and_true]
    constructor <;> rintro rfl
    · apply (one_ne_zero : (1 : ZMod p) ≠ 0)
      simp only [map_ofNat] at h
      linear_combination h
    · simp at h
  have le := card_le_card sub
  rw [card_erase_of_mem (by simp [distinct]), card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at le
  omega

theorem solution : ∀ n : ℕ, 0<n → (countRemainders n = n-1 ↔ isLongPeriodPrime n) := by
  intro n hn
  change (residues n).card = n - 1 ↔ _
  constructor
  · intro h
    by_cases h2 : n = 2
    · exact Or.inl h2
    right
    have h1 : n ≠ 1 := by rintro rfl; exact (by decide : (residues 1).card ≠ 1 - 1) h
    have hc : n.Coprime 10 := by by_contra hc; exact nonunit_excludes (by omega) hc h
    rw [card_order hn hc (fun hd => three_excludes hn hd hc h)] at h
    have := Nat.le_of_dvd (Nat.totient_pos.mpr hn) (order_dvd hc)
    have := Nat.totient_lt n (by omega)
    exact ⟨(Nat.totient_eq_iff_prime hn).mp (by omega), hc, h⟩
  · rintro (rfl | ⟨hp, hc, ho⟩)
    · decide
    · apply (card_order hn hc _).trans ho
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with h | h
      · omega
      · subst n
        rw [show (10 : ZMod 3) = 1 by decide, orderOf_one] at ho
        omega
