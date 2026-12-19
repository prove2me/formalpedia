-- Prove2me | solution 1 for Nishibuchi2026.lemma3
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-19T14:06:36.404437+00:00
-- url     : https://prove2.me/submissions/58150ae0-4ad3-4fee-8e6e-13d4d15c5c51

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
import Mathlib

namespace Nishibuchi2026

open Finset
open scoped Matrix

/-!
Standalone proof of `Nishibuchi2026.lemma1`:
For a Wall-Sun-Sun prime `p ≥ 7`, both alternating harmonic sums
`∑_{p/5 < k < p/3} (-1)^k / k` and `∑_{p/3 < k < 3p/5} (-1)^k / k` vanish in `ZMod p`.

Part I proves `S₁ = S₂` for every prime `p ≥ 7` via Lehmer's Fermat-quotient congruence
`m * q_m = - ∑_{j=1}^{m-1} H(j/m)` applied to `m ∈ {2, 3, 5, 6, 10}`.
Part II proves `S₁ + S₂ = 5 * (F_{p - (p/5)} / p)` in `ZMod p` via the 5-section
binomial recurrence `C(p, 4p) - C(p, 3p) = F_{p - (p/5)}`.
-/

private def H (p m j : ℕ) : ZMod p :=
  ∑ k ∈ (Ico 1 p).filter (fun k => m * k < j * p), (k : ZMod p)⁻¹

private def A (p num den : ℕ) : ZMod p :=
  ∑ k ∈ (Ico 1 p).filter (fun k => den * k < num * p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹)

private def fq (p m : ℕ) : ZMod p :=
  (((m ^ (p - 1) - 1) / p : ℕ) : ZMod p)

private lemma zmod_natCast_ne_zero_of_lt {p a : ℕ} [Fact p.Prime] (ha0 : 0 < a) (hap : a < p) :
    (a : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt ha0 hap

private lemma sum_inv_Ico_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹ = 0 := by
  have hp2 : (2 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 2) (by omega) (by omega)
  have hsym : ∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹ = - ∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_Ico] at hk ⊢
      omega
    · intro k1 hk1 k2 hk2 h
      simp only [mem_Ico] at hk1 hk2
      omega
    · intro b hb
      simp only [mem_Ico] at hb
      refine ⟨p - b, ?_, by omega⟩
      simp only [mem_Ico]; omega
    · intro k hk
      simp only [mem_Ico] at hk
      have hsub : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        rw [Nat.cast_sub (le_of_lt hk.2), ZMod.natCast_self, zero_sub]
      rw [hsub, inv_neg, neg_neg]
  have h2 : (2 : ZMod p) * ∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹ = 0 := by
    calc (2 : ZMod p) * ∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹
        = (∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹) + (∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹) := two_mul _
      _ = (∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹) + -(∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹) := by nth_rw 2 [hsym]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left hp2

private lemma mul_ne_mul_p {p m j k : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (hk0 : 0 < k) (hkp : k < p) :
    m * k ≠ j * p := by
  intro h
  have hdvd : p ∣ m * k := ⟨j, by linarith⟩
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · exact hm h1
  · exact Nat.not_dvd_of_pos_of_lt hk0 hkp h2

private lemma sum_inv_gt_eq_neg_H {p m j : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hm : ¬ p ∣ m) :
    ∑ k ∈ (Ico 1 p).filter (fun k => j * p < m * k), (k : ZMod p)⁻¹ = - H p m j := by
  have hpart := Finset.sum_filter_add_sum_filter_not (s := Ico 1 p)
    (p := fun k => m * k < j * p) (f := fun k => (k : ZMod p)⁻¹)
  rw [sum_inv_Ico_eq_zero hp3] at hpart
  have hfilt : (Ico 1 p).filter (fun k => ¬ m * k < j * p) =
      (Ico 1 p).filter (fun k => j * p < m * k) := by
    ext k
    simp only [mem_filter, mem_Ico, not_lt]
    constructor
    · rintro ⟨⟨hk1, hkp⟩, hge⟩
      refine ⟨⟨hk1, hkp⟩, lt_of_le_of_ne hge ?_⟩
      exact (mul_ne_mul_p Fact.out hm (by omega) hkp).symm
    · rintro ⟨hk, hlt⟩
      exact ⟨hk, le_of_lt hlt⟩
  rw [hfilt] at hpart
  unfold H
  exact eq_neg_of_add_eq_zero_right hpart

private lemma H_symm {p m j : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hm : ¬ p ∣ m) (hj : j ≤ m) :
    H p m (m - j) = H p m j := by
  have hgt := sum_inv_gt_eq_neg_H (p := p) (m := m) (j := j) hp3 hm
  have hbij : ∑ k ∈ (Ico 1 p).filter (fun k => j * p < m * k), (k : ZMod p)⁻¹ =
      - H p m (m - j) := by
    unfold H
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_filter, mem_Ico] at hk ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have h1 : m * (p - k) + m * k = m * p := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hk.1.2)]
      have h2 : (m - j) * p + j * p = m * p := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hj]
      omega
    · intro k1 hk1 k2 hk2 h
      simp only [mem_filter, mem_Ico] at hk1 hk2
      omega
    · intro b hb
      simp only [mem_filter, mem_Ico] at hb
      refine ⟨p - b, ?_, by omega⟩
      simp only [mem_filter, mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have h1 : m * (p - b) + m * b = m * p := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hb.1.2)]
      have h2 : (m - j) * p + j * p = m * p := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hj]
      omega
    · intro k hk
      simp only [mem_filter, mem_Ico] at hk
      have hsub : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        rw [Nat.cast_sub (le_of_lt hk.1.2), ZMod.natCast_self, zero_sub]
      rw [hsub, inv_neg, neg_neg]
  have : - H p m (m - j) = - H p m j := hbij.symm.trans hgt
  exact neg_inj.mp this

private lemma H_scale {p m j c : ℕ} (hc : 0 < c) :
    H p (c * m) (c * j) = H p m j := by
  unfold H
  congr 1
  ext k
  simp only [mem_filter, mem_Ico]
  constructor
  · rintro ⟨hk, hlt⟩
    refine ⟨hk, ?_⟩
    have : c * (m * k) < c * (j * p) := by linarith
    exact lt_of_mul_lt_mul_left this (Nat.zero_le c)
  · rintro ⟨hk, hlt⟩
    refine ⟨hk, ?_⟩
    have := Nat.mul_lt_mul_of_pos_left hlt hc
    linarith

private lemma fq_mul {p a b : ℕ} [Fact p.Prime] (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    fq p (a * b) = fq p a + fq p b := by
  have hp : p.Prime := Fact.out
  have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun h => ha (by simp [h]))
  have hb_pos : 0 < b := Nat.pos_of_ne_zero (fun h => hb (by simp [h]))
  have ha1 : 1 ≤ a ^ (p - 1) := Nat.one_le_pow _ _ ha_pos
  have hb1 : 1 ≤ b ^ (p - 1) := Nat.one_le_pow _ _ hb_pos
  have hdvd_a : p ∣ a ^ (p - 1) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ha1, Nat.cast_pow, Nat.cast_one]
    have haz : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    rw [ZMod.pow_card_sub_one_eq_one haz, sub_self]
  have hdvd_b : p ∣ b ^ (p - 1) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hb1, Nat.cast_pow, Nat.cast_one]
    have hbz : (b : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    rw [ZMod.pow_card_sub_one_eq_one hbz, sub_self]
  set qa := (a ^ (p - 1) - 1) / p
  set qb := (b ^ (p - 1) - 1) / p
  have hqa : a ^ (p - 1) = 1 + p * qa := by
    have := Nat.mul_div_cancel' hdvd_a; dsimp [qa] at *; omega
  have hqb : b ^ (p - 1) = 1 + p * qb := by
    have := Nat.mul_div_cancel' hdvd_b; dsimp [qb] at *; omega
  have hmul : (a * b) ^ (p - 1) - 1 = p * (qa + qb + p * qa * qb) := by
    rw [mul_pow, hqa, hqb]
    have : (1 + p * qa) * (1 + p * qb) = 1 + p * (qa + qb + p * qa * qb) := by ring
    omega
  unfold fq
  rw [hmul, Nat.mul_div_cancel_left _ hp.pos]
  push_cast
  rw [ZMod.natCast_self]
  ring

private lemma prod_add_mul_of_sq_zero {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (π : R) (hπ2 : π * π = 0) (s : Finset α) (c d : α → R) :
    ∏ x ∈ s, (c x + π * d x) = (∏ x ∈ s, c x) + π * ∑ x ∈ s, d x * ∏ y ∈ s.erase x, c y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.prod_insert ha, Finset.sum_insert ha]
    have herase_a : (insert a s).erase a = s := Finset.erase_insert ha
    have hsum_er : ∑ x ∈ s, d x * ∏ y ∈ (insert a s).erase x, c y =
        c a * ∑ x ∈ s, d x * ∏ y ∈ s.erase x, c y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hax : a ≠ x := fun h => ha (h ▸ hx)
      have her : (insert a s).erase x = insert a (s.erase x) := Finset.erase_insert_of_ne hax
      rw [her, Finset.prod_insert (by simp [ha])]
      ring
    rw [herase_a, hsum_er]
    calc (c a + π * d a) * ((∏ x ∈ s, c x) + π * ∑ x ∈ s, d x * ∏ y ∈ s.erase x, c y)
        = c a * ∏ x ∈ s, c x + π * (d a * ∏ x ∈ s, c x + c a * ∑ x ∈ s, d x * ∏ y ∈ s.erase x, c y) +
          (π * π) * (d a * ∑ x ∈ s, d x * ∏ y ∈ s.erase x, c y) := by ring
      _ = c a * ∏ x ∈ s, c x + π * (d a * ∏ x ∈ s, c x + c a * ∑ x ∈ s, d x * ∏ y ∈ s.erase x, c y) := by
          rw [hπ2, zero_mul, add_zero]

private lemma zmod_eq_of_mul_p_eq_zmod_sq {p : ℕ} [Fact p.Prime] {x y : ℕ}
    (h : ((p : ℕ) : ZMod (p ^ 2)) * (x : ZMod (p ^ 2)) =
         ((p : ℕ) : ZMod (p ^ 2)) * (y : ZMod (p ^ 2))) :
    (x : ZMod p) = (y : ZMod p) := by
  have hp : p.Prime := Fact.out
  have h1 : ((p * x : ℕ) : ZMod (p ^ 2)) = ((p * y : ℕ) : ZMod (p ^ 2)) := by
    simpa [Nat.cast_mul] using h
  rw [ZMod.natCast_eq_natCast_iff] at h1
  have h2 : ((p * x : ℕ) : ℤ) ≡ ((p * y : ℕ) : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] :=
    Int.natCast_modEq_iff.mpr h1
  rw [Int.modEq_iff_dvd] at h2
  have hdvd : (p : ℤ) ∣ (y : ℤ) - (x : ℤ) := by
    rcases h2 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hk' : (p : ℤ) * ((y : ℤ) - (x : ℤ)) = (p : ℤ) * ((p : ℤ) * k) := by
      push_cast at hk; linarith
    exact mul_left_cancel₀ hp0 hk'
  have hmod : (x : ℤ) ≡ (y : ℤ) [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.mpr hdvd
  have hmodN : x ≡ y [MOD p] := Int.natCast_modEq_iff.mp hmod
  exact (ZMod.natCast_eq_natCast_iff x y p).mpr hmodN

private lemma lehmer_sum {p m : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hm : ¬ p ∣ m) :
    (m : ZMod p) * fq p m = - ∑ j ∈ Ico 1 m, H p m j := by
  have hp : p.Prime := Fact.out
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun h => hm (by simp [h]))
  have hm1 : 1 ≤ m ^ (p - 1) := Nat.one_le_pow _ _ hm_pos
  have hdvd_m : p ∣ m ^ (p - 1) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hm1, Nat.cast_pow, Nat.cast_one]
    have hmz : (m : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    rw [ZMod.pow_card_sub_one_eq_one hmz, sub_self]
  set qm := (m ^ (p - 1) - 1) / p
  have hqm : m ^ (p - 1) = 1 + p * qm := by
    have := Nat.mul_div_cancel' hdvd_m; dsimp [qm] at *; omega
  let r : ℕ → ℕ := fun a => (m * a) % p
  let q : ℕ → ℕ := fun a => (m * a) / p
  have hr_mem : ∀ a ∈ Ico 1 p, r a ∈ Ico 1 p := by
    intro a ha
    simp only [mem_Ico] at ha ⊢
    refine ⟨?_, Nat.mod_lt _ hp.pos⟩
    by_contra h0
    have hrem : m * a % p = 0 := by dsimp [r] at h0; omega
    have hdvd : p ∣ m * a := Nat.dvd_of_mod_eq_zero hrem
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact hm h1
    · exact Nat.not_dvd_of_pos_of_lt (by omega) ha.2 h2
  have hr_inj : ∀ a1 ∈ Ico 1 p, ∀ a2 ∈ Ico 1 p, r a1 = r a2 → a1 = a2 := by
    intro a1 ha1 a2 ha2 h
    simp only [mem_Ico] at ha1 ha2
    have hz : ((m * a1 : ℕ) : ZMod p) = ((m * a2 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact h
    have hmz : (m : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    push_cast at hz
    have haeq : (a1 : ZMod p) = (a2 : ZMod p) := mul_left_cancel₀ hmz hz
    rw [ZMod.natCast_eq_natCast_iff] at haeq
    change a1 % p = a2 % p at haeq
    rw [Nat.mod_eq_of_lt ha1.2, Nat.mod_eq_of_lt ha2.2] at haeq
    exact haeq
  have hr_surj : ∀ b ∈ Ico 1 p, ∃ a ∈ Ico 1 p, r a = b := by
    intro b hb
    have hsurj := Finset.surj_on_of_inj_on_of_card_le (fun a _ => r a)
      (fun a ha => hr_mem a ha)
      (fun a1 a2 ha1 ha2 h => hr_inj a1 ha1 a2 ha2 h)
      (le_refl _) b hb
    rcases hsurj with ⟨a, ha, hab⟩
    exact ⟨a, ha, hab.symm⟩
  set F : ℕ := ∏ a ∈ Ico 1 p, a
  have hprod_r : ∏ a ∈ Ico 1 p, r a = F := by
    exact Finset.prod_bij (fun a _ => r a)
      (fun a ha => hr_mem a ha)
      (fun a1 ha1 a2 ha2 h => hr_inj a1 ha1 a2 ha2 h)
      (fun b hb => by obtain ⟨a, ha, hab⟩ := hr_surj b hb; exact ⟨a, ha, hab⟩)
      (fun _ _ => rfl)
  -- Product identity in ZMod (p^2)
  have hpi2 : ((p : ℕ) : ZMod (p ^ 2)) * ((p : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
  have hlhs : ∏ a ∈ Ico 1 p, ((m * a : ℕ) : ZMod (p ^ 2)) =
      (F : ZMod (p ^ 2)) + ((p : ℕ) : ZMod (p ^ 2)) * ((qm * F : ℕ) : ZMod (p ^ 2)) := by
    have h1 : ∏ a ∈ Ico 1 p, ((m * a : ℕ) : ZMod (p ^ 2)) =
        ((m : ZMod (p ^ 2)) ^ (Ico 1 p).card) * (F : ZMod (p ^ 2)) := by
      simp_rw [Nat.cast_mul, Finset.prod_mul_distrib, Finset.prod_const, F, Nat.cast_prod]
    rw [h1, Nat.card_Ico, ← Nat.cast_pow, hqm]
    push_cast; ring
  have hrhs : ∏ a ∈ Ico 1 p, ((m * a : ℕ) : ZMod (p ^ 2)) =
      (F : ZMod (p ^ 2)) +
      ((p : ℕ) : ZMod (p ^ 2)) *
        ((∑ a ∈ Ico 1 p, q a * ∏ y ∈ (Ico 1 p).erase a, r y : ℕ) : ZMod (p ^ 2)) := by
    have hrewrite : ∀ a ∈ Ico 1 p,
        ((m * a : ℕ) : ZMod (p ^ 2)) =
          (r a : ZMod (p ^ 2)) + ((p : ℕ) : ZMod (p ^ 2)) * (q a : ZMod (p ^ 2)) := by
      intro a _
      have hdiv : m * a = r a + p * q a := by
        dsimp [r, q]; have := Nat.div_add_mod (m * a) p; omega
      conv_lhs => rw [hdiv]
      push_cast; ring
    rw [Finset.prod_congr rfl hrewrite]
    rw [prod_add_mul_of_sq_zero ((p : ℕ) : ZMod (p ^ 2)) hpi2]
    have hF1 : ∏ a ∈ Ico 1 p, (r a : ZMod (p ^ 2)) = (F : ZMod (p ^ 2)) := by
      rw [← Nat.cast_prod, hprod_r]
    rw [hF1]
    congr 2
    push_cast
    rfl
  have hmul_p_eq :
      ((p : ℕ) : ZMod (p ^ 2)) * ((qm * F : ℕ) : ZMod (p ^ 2)) =
      ((p : ℕ) : ZMod (p ^ 2)) *
        ((∑ a ∈ Ico 1 p, q a * ∏ y ∈ (Ico 1 p).erase a, r y : ℕ) : ZMod (p ^ 2)) :=
    add_left_cancel (hlhs.symm.trans hrhs)
  have hmodp : ((qm * F : ℕ) : ZMod p) =
      ((∑ a ∈ Ico 1 p, q a * ∏ y ∈ (Ico 1 p).erase a, r y : ℕ) : ZMod p) :=
    zmod_eq_of_mul_p_eq_zmod_sq hmul_p_eq
  have hF_ne : (F : ZMod p) ≠ 0 := by
    rw [Nat.cast_prod]
    rw [Finset.prod_ne_zero_iff]
    intro a ha
    simp only [mem_Ico] at ha
    exact zmod_natCast_ne_zero_of_lt (by omega) ha.2
  have hterm : ∀ a ∈ Ico 1 p,
      ((q a * ∏ y ∈ (Ico 1 p).erase a, r y : ℕ) : ZMod p) =
        (F : ZMod p) * ((q a : ZMod p) * ((m : ZMod p) * (a : ZMod p))⁻¹) := by
    intro a ha
    have hprod_split : r a * ∏ y ∈ (Ico 1 p).erase a, r y = F := by
      rw [Finset.mul_prod_erase (Ico 1 p) r ha, hprod_r]
    have hra_eq : (r a : ZMod p) = (m : ZMod p) * (a : ZMod p) := by
      dsimp [r]
      rw [← Nat.cast_mul]
      exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr (Nat.mod_modEq (m * a) p)
    have hra_ne : (r a : ZMod p) ≠ 0 := by
      have hm_mem := hr_mem a ha
      simp only [mem_Ico] at hm_mem
      exact zmod_natCast_ne_zero_of_lt (by omega) hm_mem.2
    have hprod_z : ((∏ y ∈ (Ico 1 p).erase a, r y : ℕ) : ZMod p) =
        (F : ZMod p) * (r a : ZMod p)⁻¹ := by
      have hz : (r a : ZMod p) * ((∏ y ∈ (Ico 1 p).erase a, r y : ℕ) : ZMod p) = (F : ZMod p) := by
        rw [← Nat.cast_mul, hprod_split]
      rw [← hz, mul_comm (r a : ZMod p), mul_assoc, mul_inv_cancel₀ hra_ne, mul_one]
    rw [Nat.cast_mul, hprod_z, hra_eq]
    ring
  have hfq_eq : fq p m = ∑ a ∈ Ico 1 p, (q a : ZMod p) * ((m : ZMod p) * (a : ZMod p))⁻¹ := by
    have h1 : (F : ZMod p) * fq p m =
        (F : ZMod p) * ∑ a ∈ Ico 1 p, (q a : ZMod p) * ((m : ZMod p) * (a : ZMod p))⁻¹ := by
      rw [Finset.mul_sum]
      calc (F : ZMod p) * fq p m
          = ((qm * F : ℕ) : ZMod p) := by unfold fq; rw [Nat.cast_mul]; ring
        _ = ((∑ a ∈ Ico 1 p, q a * ∏ y ∈ (Ico 1 p).erase a, r y : ℕ) : ZMod p) := hmodp
        _ = ∑ a ∈ Ico 1 p, ((q a * ∏ y ∈ (Ico 1 p).erase a, r y : ℕ) : ZMod p) := by push_cast; rfl
        _ = ∑ a ∈ Ico 1 p, (F : ZMod p) * ((q a : ZMod p) * ((m : ZMod p) * (a : ZMod p))⁻¹) :=
            Finset.sum_congr rfl hterm
    exact mul_left_cancel₀ hF_ne h1
  have hmz : (m : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hmfq : (m : ZMod p) * fq p m = ∑ a ∈ Ico 1 p, (q a : ZMod p) * (a : ZMod p)⁻¹ := by
    rw [hfq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    calc (m : ZMod p) * ((q a : ZMod p) * ((m : ZMod p) * (a : ZMod p))⁻¹)
          = (q a : ZMod p) * (((m : ZMod p) * (m : ZMod p)⁻¹) * (a : ZMod p)⁻¹) := by rw [mul_inv]; ring
        _ = (q a : ZMod p) * (a : ZMod p)⁻¹ := by rw [mul_inv_cancel₀ hmz, one_mul]
  -- Expand q a = ∑ j ∈ Ico 1 m, if j * p < m * a then 1 else 0
  have hq_exp : ∀ a ∈ Ico 1 p,
      (q a : ZMod p) = ∑ j ∈ Ico 1 m, if j * p < m * a then (1 : ZMod p) else 0 := by
    intro a ha
    simp only [mem_Ico] at ha
    have hq_lt : q a < m := by
      dsimp [q]
      exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by nlinarith)
    have hfilt_eq : (Ico 1 m).filter (fun j => j * p < m * a) = Ico 1 (q a + 1) := by
      ext j
      simp only [mem_filter, mem_Ico]
      constructor
      · rintro ⟨⟨hj1, _⟩, hlt⟩
        refine ⟨hj1, ?_⟩
        have : j ≤ q a := by
          dsimp [q]
          exact (Nat.le_div_iff_mul_le hp.pos).mpr (le_of_lt hlt)
        omega
      · rintro ⟨hj1, hjle⟩
        refine ⟨⟨hj1, by omega⟩, ?_⟩
        have hle : j * p ≤ m * a := (Nat.le_div_iff_mul_le hp.pos).mp (by dsimp [q] at hjle; omega)
        exact lt_of_le_of_ne hle (mul_ne_mul_p hp hm (by omega) ha.2).symm
    rw [← Finset.sum_filter, hfilt_eq, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  calc (m : ZMod p) * fq p m
      = ∑ a ∈ Ico 1 p, (∑ j ∈ Ico 1 m, if j * p < m * a then (1 : ZMod p) else 0) * (a : ZMod p)⁻¹ := by
        rw [hmfq]
        exact Finset.sum_congr rfl (fun a ha => by rw [hq_exp a ha])
    _ = ∑ a ∈ Ico 1 p, ∑ j ∈ Ico 1 m, if j * p < m * a then (a : ZMod p)⁻¹ else 0 := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs <;> simp
    _ = ∑ j ∈ Ico 1 m, ∑ a ∈ Ico 1 p, if j * p < m * a then (a : ZMod p)⁻¹ else 0 :=
        Finset.sum_comm
    _ = ∑ j ∈ Ico 1 m, ∑ a ∈ (Ico 1 p).filter (fun a => j * p < m * a), (a : ZMod p)⁻¹ := by
        refine Finset.sum_congr rfl (fun j _ => (Finset.sum_filter _ _).symm)
    _ = ∑ j ∈ Ico 1 m, (- H p m j) :=
        Finset.sum_congr rfl (fun j _ => sum_inv_gt_eq_neg_H hp3 hm)
    _ = - ∑ j ∈ Ico 1 m, H p m j := Finset.sum_neg_distrib (f := fun j => H p m j)

private lemma A_eq_H_sub_H {p num den : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hnum : num ≤ den) :
    A p num den = H p (2 * den) num - H p den num := by
  have hp2 : (2 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 2) (by omega) (by omega)
  unfold A H
  have hsplit : ∀ k : ℕ, ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹) =
      (if Even k then (2 : ZMod p) * (k : ZMod p)⁻¹ else 0) - (k : ZMod p)⁻¹ := by
    intro k
    by_cases hk : Even k
    · rcases hk with ⟨j, rfl⟩
      simp only [show Even (j + j) from ⟨j, rfl⟩, ↓reduceIte]
      have h1 : (-1 : ZMod p) ^ (j + j) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [h1]; ring
    · simp only [hk, ↓reduceIte]
      have hodd : Odd k := Nat.not_even_iff_odd.mp hk
      rcases hodd with ⟨j, rfl⟩
      have h1 : (-1 : ZMod p) ^ (2 * j + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [h1]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_filter]
  congr 1
  -- Reindex even k = 2 * j
  refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_Ico] at hk ⊢
    rcases hk.2 with ⟨j, rfl⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : (j + j) / 2 = j := by omega
    rw [this]; linarith
  · intro k1 hk1 k2 hk2 h
    simp only [mem_filter, mem_Ico] at hk1 hk2
    rcases hk1.2 with ⟨j1, rfl⟩
    rcases hk2.2 with ⟨j2, rfl⟩
    omega
  · intro j hj
    simp only [mem_filter, mem_Ico] at hj
    refine ⟨2 * j, ?_, by omega⟩
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨⟨by omega, ?_⟩, by linarith⟩, ⟨j, by omega⟩⟩
    have hle : den * (2 * j) < num * p := by linarith
    have hnp : num * p ≤ den * p := Nat.mul_le_mul_right p hnum
    have hden_pos : 0 < den := by
      rcases Nat.eq_zero_or_pos den with rfl | hpos
      · have : num = 0 := by omega
        subst this; simp at hle
      · exact hpos
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hle hnp) (Nat.zero_le den)
  · intro k hk
    simp only [mem_filter, mem_Ico] at hk
    rcases hk.2 with ⟨j, rfl⟩
    have hdiv : (j + j) / 2 = j := by omega
    have hcast : ((j + j : ℕ) : ZMod p) = (2 : ZMod p) * (j : ZMod p) := by push_cast; ring
    rw [hdiv, hcast, mul_inv, ← mul_assoc, mul_inv_cancel₀ hp2, one_mul]

private lemma S1_eq_S2 {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) :
    (∑ k ∈ (range p).filter (fun k => p < 5 * k ∧ 3 * k < p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹)) =
    (∑ k ∈ (range p).filter (fun k => p < 3 * k ∧ 5 * k < 3 * p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹)) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by omega
  have hnd2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnd3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnd5 : ¬ p ∣ 5 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnd6 : ¬ p ∣ 6 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hnd10 : ¬ p ∣ 10 := fun h => by
    rcases hp.dvd_mul.mp (show p ∣ 2 * 5 from h) with h2 | h5
    · exact hnd2 h2
    · exact hnd5 h5
  have hL2 := lehmer_sum (p := p) (m := 2) hp3 hnd2
  have hL3 := lehmer_sum (p := p) (m := 3) hp3 hnd3
  have hL5 := lehmer_sum (p := p) (m := 5) hp3 hnd5
  have hL6 := lehmer_sum (p := p) (m := 6) hp3 hnd6
  have hL10 := lehmer_sum (p := p) (m := 10) hp3 hnd10
  have hIco2 : (Ico 1 2 : Finset ℕ) = {1} := by decide
  have hIco3 : (Ico 1 3 : Finset ℕ) = {1, 2} := by decide
  have hIco5 : (Ico 1 5 : Finset ℕ) = {1, 2, 3, 4} := by decide
  have hIco6 : (Ico 1 6 : Finset ℕ) = {1, 2, 3, 4, 5} := by decide
  have hIco10 : (Ico 1 10 : Finset ℕ) = {1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [hIco2, Finset.sum_singleton] at hL2
  rw [hIco3, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at hL3
  rw [hIco5] at hL5; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, not_false_eq_true] at hL5
  rw [hIco6] at hL6; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, not_false_eq_true] at hL6
  rw [hIco10] at hL10; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, not_false_eq_true] at hL10
  -- Symmetries and scalings
  have hs32 : H p 3 2 = H p 3 1 := H_symm (j := 1) hp3 hnd3 (by omega)
  have hs54 : H p 5 4 = H p 5 1 := H_symm (j := 1) hp3 hnd5 (by omega)
  have hs53 : H p 5 3 = H p 5 2 := H_symm (j := 2) hp3 hnd5 (by omega)
  have hs65 : H p 6 5 = H p 6 1 := H_symm (j := 1) hp3 hnd6 (by omega)
  have hs64 : H p 6 4 = H p 6 2 := H_symm (j := 2) hp3 hnd6 (by omega)
  have hs109 : H p 10 9 = H p 10 1 := H_symm (j := 1) hp3 hnd10 (by omega)
  have hs108 : H p 10 8 = H p 10 2 := H_symm (j := 2) hp3 hnd10 (by omega)
  have hs107 : H p 10 7 = H p 10 3 := H_symm (j := 3) hp3 hnd10 (by omega)
  have hs106 : H p 10 6 = H p 10 4 := H_symm (j := 4) hp3 hnd10 (by omega)
  have hsc62 : H p 6 2 = H p 3 1 := H_scale (p := p) (m := 3) (j := 1) (c := 2) (by omega)
  have hsc63 : H p 6 3 = H p 2 1 := H_scale (p := p) (m := 2) (j := 1) (c := 3) (by omega)
  have hsc102 : H p 10 2 = H p 5 1 := H_scale (p := p) (m := 5) (j := 1) (c := 2) (by omega)
  have hsc104 : H p 10 4 = H p 5 2 := H_scale (p := p) (m := 5) (j := 2) (c := 2) (by omega)
  have hsc105 : H p 10 5 = H p 2 1 := H_scale (p := p) (m := 2) (j := 1) (c := 5) (by omega)
  have hfq6 : fq p 6 = fq p 2 + fq p 3 := fq_mul hnd2 hnd3
  have hfq10 : fq p 10 = fq p 2 + fq p 5 := fq_mul hnd2 hnd5
  have hp2 : (2 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 2) (by omega) (by omega)
  -- Deduce A(1/3) = -2 fq(2) and A(1/5) + A(3/5) = -4 fq(2)
  have hA13 : A p 1 3 = -2 * fq p 2 := by
    rw [A_eq_H_sub_H hp3 (by omega)]
    change H p 6 1 - H p 3 1 = -2 * fq p 2
    have h2eq : (2 : ZMod p) * (H p 6 1 - H p 3 1) = (2 : ZMod p) * (-2 * fq p 2) := by
      rw [hs32] at hL3
      rw [hs65, hs64, hsc62, hsc63, hfq6] at hL6
      push_cast at hL2 hL3 hL6
      linear_combination hL6 - 2 * hL3 - hL2
    exact mul_left_cancel₀ hp2 h2eq
  have hA15_35 : A p 1 5 + A p 3 5 = -4 * fq p 2 := by
    rw [A_eq_H_sub_H hp3 (by omega), A_eq_H_sub_H hp3 (by omega)]
    change (H p 10 1 - H p 5 1) + (H p 10 3 - H p 5 3) = -4 * fq p 2
    rw [hs53]
    have h2eq : (2 : ZMod p) * ((H p 10 1 - H p 5 1) + (H p 10 3 - H p 5 2)) =
        (2 : ZMod p) * (-4 * fq p 2) := by
      rw [hs54, hs53] at hL5
      rw [hs109, hs108, hs107, hs106, hsc102, hsc104, hsc105, hfq10] at hL10
      push_cast at hL2 hL5 hL10
      linear_combination hL10 - 2 * hL5 - hL2
    exact mul_left_cancel₀ hp2 h2eq
  -- Relate S1 and S2 to A(1/5), A(1/3), A(3/5)
  have hS1_eq : (∑ k ∈ (range p).filter (fun k => p < 5 * k ∧ 3 * k < p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹)) =
      A p 1 3 - A p 1 5 := by
    unfold A
    have hsub : (Ico 1 p).filter (fun k => 5 * k < 1 * p) ⊆ (Ico 1 p).filter (fun k => 3 * k < 1 * p) := by
      intro k hk; simp only [mem_filter, mem_Ico] at hk ⊢; exact ⟨hk.1, by omega⟩
    have hsdiff : ((Ico 1 p).filter (fun k => 3 * k < 1 * p)) \ ((Ico 1 p).filter (fun k => 5 * k < 1 * p)) =
        (range p).filter (fun k => p < 5 * k ∧ 3 * k < p) := by
      ext k
      simp only [mem_sdiff, mem_filter, mem_Ico, mem_range, not_and, not_lt]
      constructor
      · rintro ⟨⟨⟨hk1, hkp⟩, h3⟩, h5⟩
        have hge : p ≤ 5 * k := by have := h5 ⟨hk1, hkp⟩; omega
        have hne : 5 * k ≠ 1 * p := mul_ne_mul_p hp hnd5 (by omega) hkp
        exact ⟨hkp, by omega, by omega⟩
      · rintro ⟨hkp, h5, h3⟩
        exact ⟨⟨⟨by omega, hkp⟩, by omega⟩, fun _ => by omega⟩
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  have hS2_eq : (∑ k ∈ (range p).filter (fun k => p < 3 * k ∧ 5 * k < 3 * p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹)) =
      A p 3 5 - A p 1 3 := by
    unfold A
    have hsub : (Ico 1 p).filter (fun k => 3 * k < 1 * p) ⊆ (Ico 1 p).filter (fun k => 5 * k < 3 * p) := by
      intro k hk; simp only [mem_filter, mem_Ico] at hk ⊢; exact ⟨hk.1, by omega⟩
    have hsdiff : ((Ico 1 p).filter (fun k => 5 * k < 3 * p)) \ ((Ico 1 p).filter (fun k => 3 * k < 1 * p)) =
        (range p).filter (fun k => p < 3 * k ∧ 5 * k < 3 * p) := by
      ext k
      simp only [mem_sdiff, mem_filter, mem_Ico, mem_range, not_and, not_lt]
      constructor
      · rintro ⟨⟨⟨hk1, hkp⟩, h5⟩, h3⟩
        have hge : p ≤ 3 * k := by have := h3 ⟨hk1, hkp⟩; omega
        have hne : 3 * k ≠ 1 * p := mul_ne_mul_p hp hnd3 (by omega) hkp
        exact ⟨hkp, by omega, by omega⟩
      · rintro ⟨hkp, h3, h5⟩
        exact ⟨⟨⟨by omega, hkp⟩, by omega⟩, fun _ => by omega⟩
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  rw [hS1_eq, hS2_eq]
  linear_combination 2 * hA13 - hA15_35

/-! ### Part II: 5-section binomial identity and `S₁ + S₂ = 0` for Wall-Sun-Sun primes -/

private def C5 (n r : ℕ) : ℤ :=
  ∑ k ∈ (range (n + 1)).filter (fun k => k % 5 = r % 5), (Nat.choose n k : ℤ)

private lemma C5_mod (n r1 r2 : ℕ) (h : r1 % 5 = r2 % 5) : C5 n r1 = C5 n r2 := by
  unfold C5; simp only [h]

private lemma C5_symm (n r : ℕ) : C5 n (n + 5 - r % 5) = C5 n r := by
  unfold C5
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_range] at hk ⊢
    refine ⟨by omega, ?_⟩
    omega
  · intro k1 hk1 k2 hk2 h
    simp only [mem_filter, mem_range] at hk1 hk2
    omega
  · intro b hb
    simp only [mem_filter, mem_range] at hb
    refine ⟨n - b, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    exact ⟨by omega, by omega⟩
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    rw [Nat.choose_symm (by omega)]

private lemma C5_succ (n r : ℕ) : C5 (n + 1) r = C5 n r + C5 n (r + 4) := by
  unfold C5
  have hsplit : ∑ k ∈ (range (n + 2)).filter (fun k => k % 5 = r % 5), (Nat.choose (n + 1) k : ℤ) =
      (if 0 % 5 = r % 5 then (1 : ℤ) else 0) +
      ∑ k ∈ (range (n + 1)).filter (fun k => (k + 1) % 5 = r % 5), (Nat.choose (n + 1) (k + 1) : ℤ) := by
    rw [Finset.sum_filter, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, add_comm]
    congr 1
    rw [Finset.sum_filter]
  rw [hsplit]
  have hrec : ∑ k ∈ (range (n + 1)).filter (fun k => (k + 1) % 5 = r % 5), (Nat.choose (n + 1) (k + 1) : ℤ) =
      (∑ k ∈ (range (n + 1)).filter (fun k => (k + 1) % 5 = r % 5), (Nat.choose n k : ℤ)) +
      (∑ k ∈ (range (n + 1)).filter (fun k => (k + 1) % 5 = r % 5), (Nat.choose n (k + 1) : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]
  rw [hrec]
  have h1 : (range (n + 1)).filter (fun k => (k + 1) % 5 = r % 5) =
      (range (n + 1)).filter (fun k => k % 5 = (r + 4) % 5) := by
    ext k; simp only [mem_filter, mem_range]; constructor <;> rintro ⟨hk, h⟩ <;> exact ⟨hk, by omega⟩
  have h2 : (if 0 % 5 = r % 5 then (1 : ℤ) else 0) +
      ∑ k ∈ (range (n + 1)).filter (fun k => (k + 1) % 5 = r % 5), (Nat.choose n (k + 1) : ℤ) =
      ∑ k ∈ (range (n + 1)).filter (fun k => k % 5 = r % 5), (Nat.choose n k : ℤ) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    conv_rhs => rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, add_comm]
    congr 1
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, ite_self, add_zero]
  have h1s : ∑ k ∈ (range (n + 1)).filter (fun k => (k + 1) % 5 = r % 5), (Nat.choose n k : ℤ) =
      ∑ k ∈ (range (n + 1)).filter (fun k => k % 5 = (r + 4) % 5), (Nat.choose n k : ℤ) := by
    rw [h1]
  linarith

private lemma C5_fib_pair : ∀ n : ℕ,
    (C5 (n + 1) (3 * (n + 1)) - C5 (n + 1) (3 * (n + 1) + 1) = (-1 : ℤ) ^ (n + 1) * (Nat.fib n : ℤ)) ∧
    (C5 (n + 1) (3 * (n + 1) + 1) - C5 (n + 1) (3 * (n + 1) + 2) = (-1 : ℤ) ^ (n + 1) * (Nat.fib (n + 1) : ℤ))
  | 0 => by
    constructor <;> (unfold C5; decide)
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := C5_fib_pair n
    set m := n + 1
    set A := C5 m (3 * m)
    set B := C5 m (3 * m + 1)
    set E := C5 m (3 * m + 2)
    have hBm : C5 m (3 * m + 4) = B := by
      have h := C5_symm m (3 * m + 1)
      have hmod : (m + 5 - (3 * m + 1) % 5) % 5 = (3 * m + 4) % 5 := by omega
      exact (C5_mod m _ _ hmod).symm.trans h
    have hEm : C5 m (3 * m + 3) = E := by
      have h := C5_symm m (3 * m + 2)
      have hmod : (m + 5 - (3 * m + 2) % 5) % 5 = (3 * m + 3) % 5 := by omega
      exact (C5_mod m _ _ hmod).symm.trans h
    have hA' : C5 (m + 1) (3 * (m + 1)) = 2 * E := by
      rw [C5_succ]
      have h1 : C5 m (3 * (m + 1)) = E :=
        (C5_mod m _ (3 * m + 3) (by omega)).trans hEm
      have h2 : C5 m (3 * (m + 1) + 4) = E :=
        C5_mod m _ (3 * m + 2) (by omega)
      rw [h1, h2]; ring
    have hB' : C5 (m + 1) (3 * (m + 1) + 1) = B + E := by
      rw [C5_succ]
      have h1 : C5 m (3 * (m + 1) + 1) = B :=
        (C5_mod m _ (3 * m + 4) (by omega)).trans hBm
      have h2 : C5 m (3 * (m + 1) + 1 + 4) = E :=
        (C5_mod m _ (3 * m + 3) (by omega)).trans hEm
      rw [h1, h2]
    have hE' : C5 (m + 1) (3 * (m + 1) + 2) = A + B := by
      rw [C5_succ]
      have h1 : C5 m (3 * (m + 1) + 2) = A :=
        C5_mod m _ (3 * m) (by omega)
      have h2 : C5 m (3 * (m + 1) + 2 + 4) = B :=
        (C5_mod m _ (3 * m + 4) (by omega)).trans hBm
      rw [h1, h2]
    constructor
    · rw [hA', hB']
      change 2 * E - (B + E) = (-1 : ℤ) ^ (m + 1) * (Nat.fib m : ℤ)
      rw [pow_succ]
      linarith
    · rw [hB', hE']
      change (B + E) - (A + B) = (-1 : ℤ) ^ (m + 1) * (Nat.fib (n + 2) : ℤ)
      rw [Nat.fib_add_two, Nat.cast_add, pow_succ]
      linarith

private lemma C5_diff_eq_fib {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    C5 p (4 * p) - C5 p (3 * p) = (Nat.fib (fibIndex p) : ℤ) := by
  have hp_odd : p % 2 = 1 := by
    have h2 : p ≠ 2 := by omega
    have := hp.eq_two_or_odd.resolve_left h2
    exact this
  have hneg1 : (-1 : ℤ) ^ p = -1 := by
    obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
    rw [hk, pow_succ, pow_mul]; norm_num
  have hnd5 : ¬ p ∣ 5 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hmod5_ne : p % 5 ≠ 0 := by
    intro h0
    have hdvd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2 <;> omega
  obtain ⟨h1, h2⟩ := C5_fib_pair (p - 1)
  have hsub1 : p - 1 + 1 = p := by omega
  rw [hsub1, hneg1] at h1 h2
  have hjac : jacobiSym (p : ℤ) 5 = if p % 5 = 1 ∨ p % 5 = 4 then 1 else -1 := by
    rw [jacobiSym.mod_left]
    have hrem : (p : ℤ) % ((5 : ℕ) : ℤ) = ((p % 5 : ℕ) : ℤ) := by norm_cast
    rw [hrem]
    have hlt : p % 5 < 5 := Nat.mod_lt p (by omega)
    interval_cases (p % 5)
    · omega
    · simp
    · simp [jacobiSym.at_two (by decide : Odd (5 : ℕ))]
    · have h3 : jacobiSym 3 5 = -1 := by
        have hm : jacobiSym 3 5 = jacobiSym (2 * 2 * 2) 5 := by
          rw [jacobiSym.mod_left 3 5, jacobiSym.mod_left (2 * 2 * 2) 5]; norm_num
        rw [hm, jacobiSym.mul_left, jacobiSym.mul_left,
            jacobiSym.at_two (by decide : Odd (5 : ℕ))]
        decide
      simp [h3]
    · have h4 : jacobiSym 4 5 = 1 := by
        rw [show (4 : ℤ) = 2 * 2 by norm_num, jacobiSym.mul_left,
            jacobiSym.at_two (by decide : Odd (5 : ℕ))]
        decide
      simp [h4]
  have hsym1 : C5 p (3 * p + 4) = C5 p (3 * p + 1) := by
    have h := C5_symm p (3 * p + 1)
    have hmod : (p + 5 - (3 * p + 1) % 5) % 5 = (3 * p + 4) % 5 := by omega
    exact (C5_mod p _ _ hmod).symm.trans h
  have hsym2 : C5 p (3 * p + 3) = C5 p (3 * p + 2) := by
    have h := C5_symm p (3 * p + 2)
    have hmod : (p + 5 - (3 * p + 2) % 5) % 5 = (3 * p + 3) % 5 := by omega
    exact (C5_mod p _ _ hmod).symm.trans h
  have hlt5 : p % 5 < 5 := Nat.mod_lt p (by omega)
  interval_cases hpm : p % 5
  · omega
  · have hfi : fibIndex p = p - 1 := by
      unfold fibIndex; rw [hjac]; simp
    have h4 : C5 p (4 * p) = C5 p (3 * p + 1) := C5_mod p _ _ (by omega)
    rw [hfi, h4]; linarith
  · have hfi : fibIndex p = p + 1 := by
      unfold fibIndex; rw [hjac]; simp
    have h4 : C5 p (4 * p) = C5 p (3 * p + 2) := C5_mod p _ _ (by omega)
    have hfib : (Nat.fib (p + 1) : ℤ) = (Nat.fib (p - 1) : ℤ) + (Nat.fib p : ℤ) := by
      have : p + 1 = (p - 1) + 2 := by omega
      rw [this, Nat.fib_add_two, Nat.cast_add]
      have : p - 1 + 1 = p := by omega
      rw [this]
    rw [hfi, h4, hfib]; linarith
  · have hfi : fibIndex p = p + 1 := by
      unfold fibIndex; rw [hjac]; simp
    have h4 : C5 p (4 * p) = C5 p (3 * p + 2) :=
      (C5_mod p _ (3 * p + 3) (by omega)).trans hsym2
    have hfib : (Nat.fib (p + 1) : ℤ) = (Nat.fib (p - 1) : ℤ) + (Nat.fib p : ℤ) := by
      have : p + 1 = (p - 1) + 2 := by omega
      rw [this, Nat.fib_add_two, Nat.cast_add]
      have : p - 1 + 1 = p := by omega
      rw [this]
    rw [hfi, h4, hfib]; linarith
  · have hfi : fibIndex p = p - 1 := by
      unfold fibIndex; rw [hjac]; simp
    have h4 : C5 p (4 * p) = C5 p (3 * p + 1) :=
      (C5_mod p _ (3 * p + 4) (by omega)).trans hsym1
    rw [hfi, h4]; linarith

private lemma choose_pred_zmod {p : ℕ} [Fact p.Prime] :
    ∀ k : ℕ, k < p → (Nat.choose (p - 1) k : ZMod p) = (-1 : ZMod p) ^ k
  | 0, _ => by simp
  | k + 1, hk => by
    have hp : p.Prime := Fact.out
    have ih := choose_pred_zmod (p := p) k (by omega)
    have hadd : Nat.choose (p - 1) k + Nat.choose (p - 1) (k + 1) = Nat.choose p (k + 1) := by
      have h1 : p - 1 + 1 = p := by have := hp.pos; omega
      simpa [h1] using (Nat.choose_succ_succ (p - 1) k).symm
    have hdvd : p ∣ Nat.choose p (k + 1) := hp.dvd_choose_self (by omega) hk
    have hzero : (Nat.choose p (k + 1) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hsum : (Nat.choose (p - 1) k : ZMod p) + (Nat.choose (p - 1) (k + 1) : ZMod p) = 0 := by
      rw [← Nat.cast_add, hadd, hzero]
    rw [ih] at hsum
    rw [pow_succ]
    linear_combination hsum

private lemma choose_div_p_zmod {p k : ℕ} [Fact p.Prime] (hk0 : 0 < k) (hkp : k < p) :
    ((Nat.choose p k / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hdvd : p ∣ Nat.choose p k := hp.dvd_choose_self (by omega) hkp
  have hmul_gen : ∀ a b : ℕ, (b + 1) * Nat.choose (a + 1) (b + 1) = (a + 1) * Nat.choose a b := by
    intro a
    induction a with
    | zero =>
      intro b
      cases b with
      | zero => decide
      | succ b => simp [Nat.choose_eq_zero_of_lt]
    | succ a iha =>
      intro b
      cases b with
      | zero => simp
      | succ b =>
        have h1 := iha (b + 1)
        have h2 := iha b
        have h3 := Nat.choose_succ_succ (a + 1) (b + 1)
        have h4 := Nat.choose_succ_succ a b
        nlinarith
  have hmul : k * Nat.choose p k = p * Nat.choose (p - 1) (k - 1) := by
    have hk1 : k - 1 + 1 = k := by omega
    have hp1 : p - 1 + 1 = p := by omega
    have := hmul_gen (p - 1) (k - 1)
    rwa [hp1, hk1] at this
  have hdiv_eq : k * (Nat.choose p k / p) = Nat.choose (p - 1) (k - 1) := by
    have h1 : p * (k * (Nat.choose p k / p)) = p * Nat.choose (p - 1) (k - 1) := by
      calc p * (k * (Nat.choose p k / p))
          = k * (p * (Nat.choose p k / p)) := by ring
        _ = k * Nat.choose p k := by rw [Nat.mul_div_cancel' hdvd]
        _ = p * Nat.choose (p - 1) (k - 1) := hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos h1
  have hz : (k : ZMod p) * ((Nat.choose p k / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ (k - 1) := by
    rw [← Nat.cast_mul, hdiv_eq]
    exact choose_pred_zmod (k - 1) (by omega)
  have hkz : (k : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt hk0 hkp
  calc ((Nat.choose p k / p : ℕ) : ZMod p)
      = (k : ZMod p)⁻¹ * ((k : ZMod p) * ((Nat.choose p k / p : ℕ) : ZMod p)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hkz, one_mul]
    _ = (k : ZMod p)⁻¹ * (-1 : ZMod p) ^ (k - 1) := by rw [hz]
    _ = (-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹ := mul_comm _ _

private lemma block_sum_eq {p a : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (ha : a = 1 ∨ a = 2) :
    ∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = ((5 - a) * p) % 5),
        ((-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹) =
      (5 : ZMod p)⁻¹ * (-1 : ZMod p) ^ (a + 1) *
        ∑ u ∈ (range p).filter (fun u => a * p < 5 * u ∧ 5 * u < (a + 1) * p),
          ((-1 : ZMod p) ^ u * (u : ZMod p)⁻¹) := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hsq : ∀ n : ℕ, (-1 : ZMod p) ^ n = if n % 2 = 0 then 1 else -1 := by
    intro n
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [if_pos (by omega), ← two_mul, pow_mul]; norm_num
    · rw [if_neg (by omega), pow_succ, pow_mul]; norm_num
  rw [Finset.mul_sum]
  have ha12 : a = 1 ∨ a = 2 := ha
  refine Finset.sum_bij (fun k _ => (k + a * p) / 5) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_Ico, mem_range] at hk ⊢
    rcases ha12 with rfl | rfl <;> refine ⟨by omega, by omega, by omega⟩
  · intro k1 hk1 k2 hk2 h
    simp only [mem_filter, mem_Ico] at hk1 hk2
    rcases ha12 with rfl | rfl <;> omega
  · intro u hu
    simp only [mem_filter, mem_range] at hu
    refine ⟨5 * u - a * p, ?_, ?_⟩
    · simp only [mem_filter, mem_Ico]
      rcases ha12 with rfl | rfl <;> exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rcases ha12 with rfl | rfl <;> omega
  · intro k hk
    simp only [mem_filter, mem_Ico] at hk
    set u := (k + a * p) / 5
    have hu : 5 * u = k + a * p := by dsimp [u]; rcases ha12 with rfl | rfl <;> omega
    have hk_zmod : (k : ZMod p) = (5 : ZMod p) * (u : ZMod p) := by
      have hcast : ((5 * u : ℕ) : ZMod p) = ((k + a * p : ℕ) : ZMod p) := by rw [hu]
      push_cast at hcast
      rw [ZMod.natCast_self] at hcast
      linear_combination -hcast
    have hpar : (k - 1) % 2 = (u + (a + 1)) % 2 := by dsimp [u]; rcases ha12 with rfl | rfl <;> omega
    have hpow : (-1 : ZMod p) ^ (k - 1) = (-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ u := by
      rw [← pow_add, add_comm (a + 1) u, hsq (k - 1), hsq (u + (a + 1)), hpar]
    rw [hk_zmod, mul_inv, hpow]
    ring

private lemma lemma1_local (p : ℕ) (hp7 : 7 ≤ p) (hw : IsWSS p) :
    (∑ k ∈ (range p).filter (fun k => p < 5 * k ∧ 3 * k < p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹) = 0) ∧
    (∑ k ∈ (range p).filter (fun k => p < 3 * k ∧ 5 * k < 3 * p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹) = 0) := by
  haveI : Fact p.Prime := ⟨hw.1⟩
  have hp : p.Prime := hw.1
  have hS1_eq_S2 := S1_eq_S2 (p := p) hp7
  have hp2 : (2 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 2) (by omega) (by omega)
  have hp5 : (5 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 5) (by omega) (by omega)
  have hmod5_ne : p % 5 ≠ 0 := by
    intro h0
    have hdvd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2 <;> omega
  -- Rewrite C5 p (4*p) and C5 p (3*p) over Ico 1 p (since k=0 and k=p do not match 4*p or 3*p mod 5)
  have hfilt_eq : ∀ a : ℕ, (a = 1 ∨ a = 2) →
      (range (p + 1)).filter (fun k => k % 5 = ((5 - a) * p) % 5) =
      (Ico 1 p).filter (fun k => k % 5 = ((5 - a) * p) % 5) := by
    intro a ha
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨hk, hmod⟩
      have hk0 : k ≠ 0 := by intro h; subst h; rcases ha with rfl | rfl <;> omega
      have hkp : k ≠ p := by intro h; subst h; rcases ha with rfl | rfl <;> omega
      exact ⟨⟨by omega, by omega⟩, hmod⟩
    · rintro ⟨⟨_, hkp⟩, hmod⟩
      exact ⟨by omega, hmod⟩
  -- Divide C5 p (4*p) - C5 p (3*p) = fib (fibIndex p) by p
  have hC_div : ∀ a : ℕ, (a = 1 ∨ a = 2) →
      C5 p ((5 - a) * p) =
        (p : ℤ) * ∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = ((5 - a) * p) % 5),
          ((Nat.choose p k / p : ℕ) : ℤ) := by
    intro a ha
    unfold C5
    rw [hfilt_eq a ha, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp only [mem_filter, mem_Ico] at hk
    have hdvd : p ∣ Nat.choose p k := hp.dvd_choose_self (by omega) hk.1.2
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hdiff := C5_diff_eq_fib hp hp7
  have h4 := hC_div 1 (Or.inl rfl)
  have h3 := hC_div 2 (Or.inr rfl)
  have h4' : C5 p (4 * p) =
      (p : ℤ) * ∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = (4 * p) % 5),
        ((Nat.choose p k / p : ℕ) : ℤ) := h4
  have h3' : C5 p (3 * p) =
      (p : ℤ) * ∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = (3 * p) % 5),
        ((Nat.choose p k / p : ℕ) : ℤ) := h3
  -- From p^2 ∣ fib (fibIndex p), deduce p ∣ (sum4 - sum3)
  rcases hw.2 with ⟨m, hm⟩
  have hdiv_int :
      (∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = (4 * p) % 5), ((Nat.choose p k / p : ℕ) : ℤ)) -
      (∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = (3 * p) % 5), ((Nat.choose p k / p : ℕ) : ℤ)) =
      (p : ℤ) * (m : ℤ) := by
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hmul : (p : ℤ) *
        ((∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = (4 * p) % 5), ((Nat.choose p k / p : ℕ) : ℤ)) -
         (∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = (3 * p) % 5), ((Nat.choose p k / p : ℕ) : ℤ))) =
        (p : ℤ) * ((p : ℤ) * (m : ℤ)) := by
      have hmZ : (Nat.fib (fibIndex p) : ℤ) = (p : ℤ) * ((p : ℤ) * (m : ℤ)) := by
        rw [hm]; push_cast; ring
      linarith
    exact mul_left_cancel₀ hp0 hmul
  -- Cast hdiv_int to ZMod p
  have hzero_zmod :
      (∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = (4 * p) % 5), ((-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹)) -
      (∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = (3 * p) % 5), ((-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹)) = 0 := by
    have hc := congr_arg (Int.cast : ℤ → ZMod p) hdiv_int
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_natCast, Int.cast_mul, ZMod.natCast_self, zero_mul] at hc
    have hrew : ∀ r : ℕ,
        (∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = r % 5), ((Nat.choose p k / p : ℕ) : ZMod p)) =
        ∑ k ∈ (Ico 1 p).filter (fun k => k % 5 = r % 5), ((-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹) := by
      intro r
      refine Finset.sum_congr rfl (fun k hk => ?_)
      simp only [mem_filter, mem_Ico] at hk
      exact choose_div_p_zmod (by omega) hk.1.2
    rw [hrew (4 * p), hrew (3 * p)] at hc
    exact hc
  -- Apply block_sum_eq for a = 1 and a = 2
  have hb1 := block_sum_eq (p := p) (a := 1) hp7 (Or.inl rfl)
  have hb2 := block_sum_eq (p := p) (a := 2) hp7 (Or.inr rfl)
  norm_num at hb1 hb2
  rw [hb1, hb2] at hzero_zmod
  have hB12 :
      (∑ u ∈ (range p).filter (fun u => p < 5 * u ∧ 5 * u < 2 * p), ((-1 : ZMod p) ^ u * (u : ZMod p)⁻¹)) +
      (∑ u ∈ (range p).filter (fun u => 2 * p < 5 * u ∧ 5 * u < 3 * p), ((-1 : ZMod p) ^ u * (u : ZMod p)⁻¹)) = 0 := by
    have h5inv : (5 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero hp5
    have hfac : (5 : ZMod p)⁻¹ *
        ((∑ u ∈ (range p).filter (fun u => p < 5 * u ∧ 5 * u < 2 * p), ((-1 : ZMod p) ^ u * (u : ZMod p)⁻¹)) +
         (∑ u ∈ (range p).filter (fun u => 2 * p < 5 * u ∧ 5 * u < 3 * p), ((-1 : ZMod p) ^ u * (u : ZMod p)⁻¹))) = 0 := by
      linear_combination hzero_zmod
    exact (mul_eq_zero.mp hfac).resolve_left h5inv
  -- Both (S1 + S2) and (B1 + B2) equal the sum over p < 5 * u ∧ 5 * u < 3 * p
  have hdisj_B : Disjoint ((range p).filter (fun u => p < 5 * u ∧ 5 * u < 2 * p))
      ((range p).filter (fun u => 2 * p < 5 * u ∧ 5 * u < 3 * p)) := by
    rw [Finset.disjoint_left]; intro u h1 h2; simp only [mem_filter] at h1 h2; omega
  have hunion_B :
      ((range p).filter (fun u => p < 5 * u ∧ 5 * u < 2 * p)) ∪
      ((range p).filter (fun u => 2 * p < 5 * u ∧ 5 * u < 3 * p)) =
      (range p).filter (fun u => p < 5 * u ∧ 5 * u < 3 * p) := by
    ext u
    simp only [mem_union, mem_filter, mem_range]
    constructor
    · rintro (⟨hu, h1, h2⟩ | ⟨hu, h1, h2⟩) <;> exact ⟨hu, by omega, by omega⟩
    · rintro ⟨hu, h1, h2⟩
      have hne : 5 * u ≠ 2 * p := mul_ne_mul_p hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) (by omega) hu
      by_cases hlt : 5 * u < 2 * p
      · left; exact ⟨hu, h1, hlt⟩
      · right; exact ⟨hu, by omega, h2⟩
  have hdisj_S : Disjoint ((range p).filter (fun k => p < 5 * k ∧ 3 * k < p))
      ((range p).filter (fun k => p < 3 * k ∧ 5 * k < 3 * p)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [mem_filter] at h1 h2; omega
  have hunion_S :
      ((range p).filter (fun k => p < 5 * k ∧ 3 * k < p)) ∪
      ((range p).filter (fun k => p < 3 * k ∧ 5 * k < 3 * p)) =
      (range p).filter (fun k => p < 5 * k ∧ 5 * k < 3 * p) := by
    ext k
    simp only [mem_union, mem_filter, mem_range]
    constructor
    · rintro (⟨hk, h1, h2⟩ | ⟨hk, h1, h2⟩) <;> exact ⟨hk, by omega, by omega⟩
    · rintro ⟨hk, h1, h2⟩
      have hne : 3 * k ≠ 1 * p := mul_ne_mul_p hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) (by omega) hk
      by_cases hlt : 3 * k < p
      · left; exact ⟨hk, h1, hlt⟩
      · right; exact ⟨hk, by omega, h2⟩
  have hS12 :
      (∑ k ∈ (range p).filter (fun k => p < 5 * k ∧ 3 * k < p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹)) +
      (∑ k ∈ (range p).filter (fun k => p < 3 * k ∧ 5 * k < 3 * p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹)) = 0 := by
    rw [← Finset.sum_union hdisj_S, hunion_S, ← hunion_B, Finset.sum_union hdisj_B]
    exact hB12
  have hS1_zero : ∑ k ∈ (range p).filter (fun k => p < 5 * k ∧ 3 * k < p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹) = 0 := by
    have h2S : (2 : ZMod p) * ∑ k ∈ (range p).filter (fun k => p < 5 * k ∧ 3 * k < p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹) = 0 := by
      linear_combination hS12 + hS1_eq_S2
    exact (mul_eq_zero.mp h2S).resolve_left hp2
  exact ⟨hS1_zero, hS1_eq_S2.symm.trans hS1_zero⟩


/-! ### Proof of `Nishibuchi2026.lemma3` (det K_n ≠ 0 when q = 15 N n + 1 is Wall-Sun-Sun) -/

private def QOk (q : ℕ) (x : ℚ) : Prop := ¬ q ∣ x.den

private def red (q : ℕ) (x : ℚ) : ZMod q :=
  (x.num : ZMod q) * (x.den : ZMod q)⁻¹

private lemma QOk_iff_den_ne_zero {q : ℕ} (x : ℚ) :
    QOk q x ↔ (x.den : ZMod q) ≠ 0 := by
  unfold QOk
  rw [Ne, ZMod.natCast_eq_zero_iff]

private lemma red_of_eq_div {q : ℕ} [Fact q.Prime] {x : ℚ} {a : ℤ} {b : ℕ}
    (hb : ¬ q ∣ b) (hx : x = (a : ℚ) / (b : ℚ)) :
    QOk q x ∧ red q x = (a : ZMod q) * (b : ZMod q)⁻¹ := by
  have hb0 : b ≠ 0 := fun h => hb (by simp [h])
  have hq : q.Prime := Fact.out
  have hden0 : x.den ≠ 0 := x.den_nz
  have hrat : (x.num : ℚ) / (x.den : ℚ) = (a : ℚ) / (b : ℚ) := by
    rw [Rat.num_div_den]; exact hx
  have hmulQ : (x.num : ℚ) * (b : ℚ) = (a : ℚ) * (x.den : ℚ) := by
    have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast hden0
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
    field_simp at hrat
    linarith
  have hmulZ : x.num * (b : ℤ) = a * (x.den : ℤ) := by exact_mod_cast hmulQ
  have hdvd_den : x.den ∣ b := by
    have hdvd_mul : x.den ∣ x.num.natAbs * b := by
      have h1 : (x.num.natAbs * b : ℕ) = (x.num * (b : ℤ)).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      rw [h1, hmulZ, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left x.den a.natAbs
    exact (x.reduced.symm).dvd_of_dvd_mul_left hdvd_mul
  have hok : QOk q x := fun hd => hb (dvd_trans hd hdvd_den)
  refine ⟨hok, ?_⟩
  have hden_ne : (x.den : ZMod q) ≠ 0 := (QOk_iff_den_ne_zero x).mp hok
  have hb_ne : (b : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hz : (x.num : ZMod q) * (b : ZMod q) = (a : ZMod q) * (x.den : ZMod q) := by
    have := congr_arg (Int.cast : ℤ → ZMod q) hmulZ
    simpa [Int.cast_mul, Int.cast_natCast] using this
  unfold red
  calc (x.num : ZMod q) * (x.den : ZMod q)⁻¹
      = ((x.num : ZMod q) * (b : ZMod q)) * (x.den : ZMod q)⁻¹ * (b : ZMod q)⁻¹ := by
        field_simp
    _ = ((a : ZMod q) * (x.den : ZMod q)) * (x.den : ZMod q)⁻¹ * (b : ZMod q)⁻¹ := by rw [hz]
    _ = (a : ZMod q) * (b : ZMod q)⁻¹ := by
        field_simp

private lemma QOk_zero {q : ℕ} [Fact q.Prime] : QOk q 0 := by
  have hp : q.Prime := Fact.out
  unfold QOk; simp [hp.ne_one]

private lemma red_zero {q : ℕ} : red q 0 = 0 := by
  unfold red; simp

private lemma QOk_one {q : ℕ} [Fact q.Prime] : QOk q 1 := by
  have hp : q.Prime := Fact.out
  unfold QOk; simp [hp.ne_one]

private lemma red_one {q : ℕ} : red q 1 = 1 := by
  unfold red; simp

private lemma QOk_add_red {q : ℕ} [Fact q.Prime] {x y : ℚ}
    (hx : QOk q x) (hy : QOk q y) :
    QOk q (x + y) ∧ red q (x + y) = red q x + red q y := by
  have hq : q.Prime := Fact.out
  have hmul : ¬ q ∣ x.den * y.den := fun h => (hq.dvd_mul.mp h).elim hx hy
  have heq : x + y = ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp
  obtain ⟨hok, hred⟩ := red_of_eq_div hmul heq
  refine ⟨hok, ?_⟩
  rw [hred]
  have hxd : (x.den : ZMod q) ≠ 0 := (QOk_iff_den_ne_zero x).mp hx
  have hyd : (y.den : ZMod q) ≠ 0 := (QOk_iff_den_ne_zero y).mp hy
  unfold red
  push_cast
  field_simp

private lemma QOk_neg_red {q : ℕ} [Fact q.Prime] {x : ℚ} (hx : QOk q x) :
    QOk q (-x) ∧ red q (-x) = - red q x := by
  have heq : -x = ((-x.num : ℤ) : ℚ) / (x.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x]
    push_cast; ring
  obtain ⟨hok, hred⟩ := red_of_eq_div hx heq
  refine ⟨hok, ?_⟩
  rw [hred]; unfold red; push_cast; ring

private lemma QOk_sub_red {q : ℕ} [Fact q.Prime] {x y : ℚ}
    (hx : QOk q x) (hy : QOk q y) :
    QOk q (x - y) ∧ red q (x - y) = red q x - red q y := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  obtain ⟨hny, hrny⟩ := QOk_neg_red hy
  obtain ⟨hadd, hradd⟩ := QOk_add_red hx hny
  exact ⟨hadd, by rw [hradd, hrny]⟩

private lemma QOk_mul_red {q : ℕ} [Fact q.Prime] {x y : ℚ}
    (hx : QOk q x) (hy : QOk q y) :
    QOk q (x * y) ∧ red q (x * y) = red q x * red q y := by
  have hq : q.Prime := Fact.out
  have hmul : ¬ q ∣ x.den * y.den := fun h => (hq.dvd_mul.mp h).elim hx hy
  have heq : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast; ring
  obtain ⟨hok, hred⟩ := red_of_eq_div hmul heq
  refine ⟨hok, ?_⟩
  rw [hred]
  unfold red
  push_cast
  rw [mul_inv]; ring

private lemma QOk_sum_red {q : ℕ} [Fact q.Prime] {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℚ) (hf : ∀ x ∈ s, QOk q (f x)) :
    QOk q (∑ x ∈ s, f x) ∧ red q (∑ x ∈ s, f x) = ∑ x ∈ s, red q (f x) := by
  induction s using Finset.induction_on with
  | empty => simp [QOk_zero, red_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_ok : QOk q (f a) := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_ok, hs_red⟩ := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    obtain ⟨hadd, hred⟩ := QOk_add_red ha_ok hs_ok
    exact ⟨hadd, by rw [hred, hs_red]⟩

private lemma QOk_prod_red {q : ℕ} [Fact q.Prime] {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℚ) (hf : ∀ x ∈ s, QOk q (f x)) :
    QOk q (∏ x ∈ s, f x) ∧ red q (∏ x ∈ s, f x) = ∏ x ∈ s, red q (f x) := by
  induction s using Finset.induction_on with
  | empty => simp [QOk_one, red_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_ok : QOk q (f a) := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_ok, hs_red⟩ := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    obtain ⟨hmul, hred⟩ := QOk_mul_red ha_ok hs_ok
    exact ⟨hmul, by rw [hred, hs_red]⟩

private lemma red_det {q : ℕ} [Fact q.Prime] {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℚ) (hM : ∀ i j, QOk q (M i j)) :
    red q M.det = (M.map (red q)).det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm α,
      QOk q (Equiv.Perm.sign σ • ∏ i : α, M (σ i) i) ∧
      red q (Equiv.Perm.sign σ • ∏ i : α, M (σ i) i) =
        Equiv.Perm.sign σ • ∏ i : α, red q (M (σ i) i) := by
    intro σ
    obtain ⟨hp_ok, hp_red⟩ := QOk_prod_red (Finset.univ : Finset α) (fun i => M (σ i) i)
      (fun i _ => hM (σ i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
    · rw [h1, one_smul, one_smul]
      exact ⟨hp_ok, hp_red⟩
    · rw [hm1, Units.smul_def, Units.smul_def]
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
      obtain ⟨hn_ok, hn_red⟩ := QOk_neg_red hp_ok
      exact ⟨hn_ok, by rw [hn_red, hp_red]⟩
  obtain ⟨_, hsum⟩ := QOk_sum_red (Finset.univ : Finset (Equiv.Perm α))
    (fun σ => Equiv.Perm.sign σ • ∏ i : α, M (σ i) i) (fun σ _ => (hterm σ).1)
  rw [hsum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  exact (hterm σ).2

private lemma cauchy_det_ne_zero {K : Type*} [Field K] [DecidableEq K] {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (x y : α → K) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) :
    (Matrix.of fun i j : α => (x i - y j)⁻¹).det ≠ 0 := by
  intro hdet
  have hex : ∃ c : α → K, c ≠ 0 ∧ c ᵥ* (Matrix.of fun i j : α => (x i - y j)⁻¹) = 0 := by
    have hdetT : (Matrix.of fun i j : α => (x i - y j)⁻¹)ᵀ.det = 0 := by
      rw [Matrix.det_transpose]; exact hdet
    obtain ⟨c, hc0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    refine ⟨c, hc0, ?_⟩
    ext j
    have hj := congr_fun hmul j
    simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using hj
  obtain ⟨c, hc0, hvec⟩ := hex
  let Q : Polynomial K :=
    ∑ i : α, Polynomial.C (c i) * ∏ k ∈ (Finset.univ : Finset α).erase i, (Polynomial.X - Polynomial.C (x k))
  have hQ_eval_y : ∀ j : α, Q.eval (y j) = 0 := by
    intro j
    have hj : ∑ i : α, c i * (x i - y j)⁻¹ = 0 := by
      have := congr_fun hvec j
      simpa [Matrix.vecMul, dotProduct] using this
    have hprod_eq : ∀ i : α,
        ∏ k ∈ (Finset.univ : Finset α).erase i, (y j - x k) =
          -(∏ k : α, (y j - x k)) * (x i - y j)⁻¹ := by
      intro i
      have hne : y j - x i ≠ 0 := sub_ne_zero.mpr (hxy i j).symm
      have hmul := Finset.mul_prod_erase (Finset.univ : Finset α) (fun k => y j - x k) (Finset.mem_univ i)
      have hneg : y j - x i = -(x i - y j) := by ring
      have hne' : x i - y j ≠ 0 := sub_ne_zero.mpr (hxy i j)
      calc ∏ k ∈ (Finset.univ : Finset α).erase i, (y j - x k)
          = ((y j - x i) * ∏ k ∈ (Finset.univ : Finset α).erase i, (y j - x k)) * (y j - x i)⁻¹ := by
            rw [mul_comm (y j - x i), mul_assoc, mul_inv_cancel₀ hne, mul_one]
        _ = (∏ k : α, (y j - x k)) * (y j - x i)⁻¹ := by rw [hmul]
        _ = -(∏ k : α, (y j - x k)) * (x i - y j)⁻¹ := by rw [hneg, inv_neg]; ring
    simp only [Q, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
               Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    calc ∑ i : α, c i * ∏ k ∈ (Finset.univ : Finset α).erase i, (y j - x k)
        = ∑ i : α, c i * (-(∏ k : α, (y j - x k)) * (x i - y j)⁻¹) :=
          Finset.sum_congr rfl (fun i _ => by rw [hprod_eq i])
      _ = -(∏ k : α, (y j - x k)) * ∑ i : α, c i * (x i - y j)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = 0 := by rw [hj, mul_zero]
  have hQ_zero : Q = 0 := by
    by_contra hQne
    have hdeg : Q.natDegree < Fintype.card α := by
      have hpos : 0 < Fintype.card α := Fintype.card_pos
      have hle : Q.natDegree ≤ Fintype.card α - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
        intro i _
        have h1 : (Polynomial.C (c i) *
            ∏ k ∈ (Finset.univ : Finset α).erase i, (Polynomial.X - Polynomial.C (x k))).natDegree ≤
            (Polynomial.C (c i)).natDegree +
            (∏ k ∈ (Finset.univ : Finset α).erase i, (Polynomial.X - Polynomial.C (x k))).natDegree :=
          Polynomial.natDegree_mul_le
        have h2 : (∏ k ∈ (Finset.univ : Finset α).erase i, (Polynomial.X - Polynomial.C (x k))).natDegree ≤
            ∑ k ∈ (Finset.univ : Finset α).erase i, (Polynomial.X - Polynomial.C (x k)).natDegree :=
          Polynomial.natDegree_prod_le _ _
        have h3 : ∀ k : α, (Polynomial.X - Polynomial.C (x k)).natDegree = 1 :=
          fun k => Polynomial.natDegree_X_sub_C (x k)
        simp_rw [h3, Finset.sum_const, smul_eq_mul, mul_one] at h2
        rw [Polynomial.natDegree_C, zero_add] at h1
        have hcard : ((Finset.univ : Finset α).erase i).card = Fintype.card α - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
        omega
      omega
    have hsub : (Finset.univ.image y) ⊆ Q.roots.toFinset := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
      exact hQ_eval_y j
    have hcard_le : (Finset.univ.image y).card ≤ Q.natDegree :=
      (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Q))
    rw [Finset.card_image_of_injective _ hy, Finset.card_univ] at hcard_le
    omega
  -- Evaluate Q = 0 at x i₀ where c i₀ ≠ 0
  have hex_nz : ∃ i₀ : α, c i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc0 (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex_nz
  have heval0 : Q.eval (x i₀) = 0 := by rw [hQ_zero, Polynomial.eval_zero]
  simp only [Q, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
             Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X] at heval0
  have hkill : ∀ i ∈ (Finset.univ : Finset α), i ≠ i₀ →
      c i * ∏ k ∈ (Finset.univ : Finset α).erase i, (x i₀ - x k) = 0 := by
    intro i _ hne
    have hmem : i₀ ∈ (Finset.univ : Finset α).erase i :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₀⟩
    have hp0 : ∏ k ∈ (Finset.univ : Finset α).erase i, (x i₀ - x k) = 0 :=
      Finset.prod_eq_zero hmem (sub_self _)
    rw [hp0, mul_zero]
  rw [Finset.sum_eq_single i₀ hkill (fun h => absurd (Finset.mem_univ i₀) h)] at heval0
  have hprod_ne : ∏ k ∈ (Finset.univ : Finset α).erase i₀, (x i₀ - x k) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    exact sub_ne_zero.mpr (fun heq => (Finset.mem_erase.mp hk).1 (hx heq).symm)
  exact (mul_eq_zero.mp heval0).elim hi₀ hprod_ne

private lemma S_q_eq_image (m : ℕ) (hm_even : Even m) :
    S (15 * m + 1) = (Icc 1 m).image (fun j => 3 * m + 2 * j) := by
  unfold S
  rcases hm_even with ⟨k, rfl⟩
  ext t
  simp only [mem_filter, mem_range, mem_image, mem_Icc]
  constructor
  · rintro ⟨ht_lt, ⟨r, rfl⟩, h5, h3⟩
    refine ⟨r - 3 * k, ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨j, ⟨hj1, hjm⟩, rfl⟩
    refine ⟨by omega, ⟨3 * k + j, by omega⟩, by omega, by omega⟩

private lemma Iθ_card_and_bounds (θ : ℚ) (hθ0 : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (N n : ℕ) (hN : 1 ≤ N) (hn : 1 ≤ n) (hint : ∃ z : ℕ, θ * N = z) :
    (Iθ θ (N * n)).card = N * n ∧ ∀ a ∈ Iθ θ (N * n), 1 ≤ a ∧ a < 2 * (N * n) := by
  rcases hint with ⟨z, hz⟩
  set m := N * n
  have hzm : θ * (m : ℚ) = ((z * n : ℕ) : ℚ) := by
    dsimp [m]; push_cast
    calc θ * ((N : ℚ) * (n : ℚ)) = (θ * (N : ℚ)) * (n : ℚ) := by ring
      _ = (z : ℚ) * (n : ℚ) := by rw [hz]
  have hzn_le : z * n ≤ m := by
    have h1 : ((z * n : ℕ) : ℚ) ≤ (m : ℚ) := by
      rw [← hzm]
      have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      nlinarith
    exact_mod_cast h1
  have hzn_lt : z * n < m := by
    have h1 : ((z * n : ℕ) : ℚ) < (m : ℚ) := by
      rw [← hzm]
      have hm_pos : (0 : ℚ) < (m : ℚ) := by
        have : 1 ≤ m := by dsimp [m]; nlinarith
        exact_mod_cast (show 0 < m by omega)
      nlinarith
    exact_mod_cast h1
  have h1mθ : (1 - θ) * (m : ℚ) = ((m - z * n : ℕ) : ℚ) := by
    rw [Nat.cast_sub hzn_le, ← hzm]; ring
  have hfilt1 : (Icc 1 m).filter (fun v : ℕ => (v : ℚ) ≤ θ * m) = Icc 1 (z * n) := by
    ext v
    simp only [mem_filter, mem_Icc, hzm, Nat.cast_le]
    omega
  have hfilt2 : (Icc 1 m).filter (fun v : ℕ => (v : ℚ) ≤ (1 - θ) * m) = Icc 1 (m - z * n) := by
    ext v
    simp only [mem_filter, mem_Icc, h1mθ, Nat.cast_le]
    omega
  unfold Iθ
  rw [hfilt1, hfilt2]
  have hdisj : Disjoint ((Icc 1 (z * n)).image (fun v => 2 * v - 1))
      ((Icc 1 (m - z * n)).image (fun v => 2 * v)) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    rcases Finset.mem_image.mp h1 with ⟨v1, hv1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨v2, _, heq⟩
    simp only [mem_Icc] at hv1
    omega
  have hinj1 : Set.InjOn (fun v => 2 * v - 1) (Icc 1 (z * n) : Set ℕ) := by
    intro v1 hv1 v2 hv2 h
    simp only [Finset.mem_coe, mem_Icc] at hv1 hv2
    dsimp only at h; omega
  have hinj2 : Set.InjOn (fun v => 2 * v) (Icc 1 (m - z * n) : Set ℕ) := by
    intro v1 _ v2 _ h; dsimp only at h; omega
  constructor
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
        Finset.card_image_of_injOn hinj2, Nat.card_Icc, Nat.card_Icc]
    omega
  · intro a ha
    rw [Finset.mem_union] at ha
    rcases ha with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨v, hv, rfl⟩
      simp only [mem_Icc] at hv
      omega
    · rcases Finset.mem_image.mp h2 with ⟨v, hv, rfl⟩
      simp only [mem_Icc] at hv
      have h2zn : m ≤ 2 * (z * n) := by
        have h1 : (m : ℚ) ≤ 2 * ((z * n : ℕ) : ℚ) := by
          rw [← hzm]
          have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
          nlinarith
        exact_mod_cast h1
      omega

private lemma F_filter_eq (a d : ℕ) (hd : 2 ≤ d) :
    (Icc (⌈(1 / (d : ℚ))⌉ - (a : ℤ)) (⌊(1 / (d : ℚ))⌋ + (a : ℤ))).filter
      (fun i : ℤ => |(i : ℚ) - 1 / (d : ℚ)| < a ∧ i % 2 = (a : ℤ) % 2) =
    (Ioc (-(a : ℤ)) (a : ℤ)).filter (fun i : ℤ => i % 2 = (a : ℤ) % 2) := by
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have h0lt : (0 : ℚ) < 1 / (d : ℚ) := by positivity
  have hlt1 : (1 / (d : ℚ)) < 1 := by
    rw [div_lt_one hd_pos]
    exact_mod_cast (show 1 < d by omega)
  have hceil : ⌈(1 / (d : ℚ))⌉ = 1 := by
    rw [Int.ceil_eq_iff]
    exact ⟨by simpa using h0lt, by simpa using le_of_lt hlt1⟩
  have hfloor : ⌊(1 / (d : ℚ))⌋ = 0 := by
    rw [Int.floor_eq_iff]
    exact ⟨by simpa using le_of_lt h0lt, by simpa using hlt1⟩
  rw [hceil, hfloor]
  ext i
  simp only [mem_filter, mem_Icc, mem_Ioc, abs_lt]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, _, hmod⟩
    exact ⟨⟨by omega, by omega⟩, hmod⟩
  · rintro ⟨⟨hlo, hhi⟩, hmod⟩
    refine ⟨⟨by omega, by omega⟩, ⟨?_, ?_⟩, hmod⟩
    · have hi1 : (-(a : ℤ) + 1 : ℤ) ≤ i := by omega
      have hi1Q : -(a : ℚ) + 1 ≤ (i : ℚ) := by exact_mod_cast hi1
      linarith
    · have hiQ : (i : ℚ) ≤ (a : ℚ) := by exact_mod_cast hhi
      linarith

private lemma F_red_eq {m d c a k : ℕ} [Fact (15 * m + 1).Prime]
    (hm_even : Even m) (hd : d = 3 ∨ d = 5) (hdc : d * c = 15 * m)
    (ha1 : 1 ≤ a) (ha2 : a < 2 * m) (hk : k = 1 ∨ k = 2) :
    QOk (15 * m + 1) (F a k (1 / (d : ℚ))) ∧
    red (15 * m + 1) (F a k (1 / (d : ℚ))) =
      (∑ u ∈ (Ioc c (c + a)).filter (fun u => u % 2 = a % 2), ((u : ZMod (15 * m + 1)) ^ k)⁻¹) +
      (-1 : ZMod (15 * m + 1)) ^ k *
      (∑ u ∈ (Ioc (c - a) c).filter (fun u => u % 2 = a % 2), ((u : ZMod (15 * m + 1)) ^ k)⁻¹) := by
  set q := 15 * m + 1
  have hq : q.Prime := Fact.out
  have hd2 : 2 ≤ d := by rcases hd with rfl | rfl <;> omega
  have hc_even : c % 2 = 0 := by
    rcases hm_even with ⟨r, rfl⟩
    rcases hd with rfl | rfl <;> omega
  have hc_ge : a < c := by
    rcases hd with rfl | rfl <;> omega
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have hdc_zmod : (d : ZMod q) * (c : ZMod q) = -1 := by
    have h1 : ((d * c + 1 : ℕ) : ZMod q) = 0 := by
      have : d * c + 1 = q := by dsimp [q]; omega
      rw [this, ZMod.natCast_self]
    push_cast at h1
    linear_combination h1
  have hd_ne : (d : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by rcases hd with rfl | rfl <;> omega)
  -- Check each term in F a k (1 / d)
  have hterm : ∀ i ∈ (Ioc (-(a : ℤ)) (a : ℤ)).filter (fun i : ℤ => i % 2 = (a : ℤ) % 2),
      QOk q (1 / |(i : ℚ) - 1 / (d : ℚ)| ^ k) ∧
      red q (1 / |(i : ℚ) - 1 / (d : ℚ)| ^ k) =
        (if 0 < i then (1 : ZMod q) else (-1 : ZMod q) ^ k) *
          ((((c : ℤ) + i).toNat : ZMod q) ^ k)⁻¹ := by
    intro i hi
    simp only [mem_filter, mem_Ioc] at hi
    rcases hi with ⟨⟨hlo, hhi⟩, hmod⟩
    have hci_pos : 0 < (c : ℤ) + i := by omega
    have hci_cast : ((((c : ℤ) + i).toNat : ℕ) : ZMod q) = (c : ZMod q) + (i : ZMod q) := by
      have h1 : (((c : ℤ) + i).toNat : ℤ) = (c : ℤ) + i := Int.toNat_of_nonneg (by omega)
      have h2 := congr_arg (Int.cast : ℤ → ZMod q) h1
      simpa only [Int.cast_natCast, Int.cast_add] using h2
    by_cases hipos : 0 < i
    · have hsub_pos : (0 : ℚ) < (i : ℚ) - 1 / (d : ℚ) := by
        have h1 : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast (show (1 : ℤ) ≤ i by omega)
        have h2 : (1 / (d : ℚ)) < 1 := by rw [div_lt_one hd_pos]; exact_mod_cast (show 1 < d by omega)
        linarith
      rw [abs_of_pos hsub_pos]
      set den := (d * i - 1).toNat
      have hden_eq : (den : ℤ) = (d : ℤ) * i - 1 := Int.toNat_of_nonneg (by nlinarith)
      have hden_pos : 0 < den := by dsimp [den] at *; rcases hd with rfl | rfl <;> omega
      have hden_lt : den < q := by dsimp [den] at *; rcases hd with rfl | rfl <;> omega
      have hndvd : ¬ q ∣ den ^ k := by
        intro h
        exact Nat.not_dvd_of_pos_of_lt hden_pos hden_lt (hq.dvd_of_dvd_pow h)
      have hrat_eq : 1 / ((i : ℚ) - 1 / (d : ℚ)) ^ k = ((d ^ k : ℤ) : ℚ) / ((den ^ k : ℕ) : ℚ) := by
        have h1 : (i : ℚ) - 1 / (d : ℚ) = ((den : ℕ) : ℚ) / (d : ℚ) := by
          have hdenQ : ((den : ℕ) : ℚ) = (d : ℚ) * (i : ℚ) - 1 := by exact_mod_cast hden_eq
          rw [hdenQ]; field_simp
        rw [h1, div_pow, one_div_div]; push_cast; rfl
      obtain ⟨hok, hred⟩ := red_of_eq_div hndvd hrat_eq
      refine ⟨hok, ?_⟩
      rw [hred, if_pos hipos, one_mul, hci_cast]
      have hden_zmod : (den : ZMod q) = (d : ZMod q) * ((c : ZMod q) + (i : ZMod q)) := by
        have h1 := congr_arg (Int.cast : ℤ → ZMod q) hden_eq
        push_cast at h1
        rw [h1, mul_add, hdc_zmod]; ring
      push_cast
      rw [hden_zmod, mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hd_ne), one_mul]
    · have hsub_neg : (i : ℚ) - 1 / (d : ℚ) < 0 := by
        have h1 : (i : ℚ) ≤ 0 := by exact_mod_cast (show i ≤ 0 by omega)
        have h2 : (0 : ℚ) < 1 / (d : ℚ) := by positivity
        linarith
      rw [abs_of_neg hsub_neg]
      set den := (1 - d * i).toNat
      have hden_eq : (den : ℤ) = 1 - (d : ℤ) * i := Int.toNat_of_nonneg (by nlinarith)
      have hden_pos : 0 < den := by dsimp [den] at *; rcases hd with rfl | rfl <;> omega
      have hden_lt : den < q := by dsimp [den] at *; rcases hd with rfl | rfl <;> omega
      have hndvd : ¬ q ∣ den ^ k := by
        intro h
        exact Nat.not_dvd_of_pos_of_lt hden_pos hden_lt (hq.dvd_of_dvd_pow h)
      have hrat_eq : 1 / (-((i : ℚ) - 1 / (d : ℚ))) ^ k = ((d ^ k : ℤ) : ℚ) / ((den ^ k : ℕ) : ℚ) := by
        have h1 : -((i : ℚ) - 1 / (d : ℚ)) = ((den : ℕ) : ℚ) / (d : ℚ) := by
          have hdenQ : ((den : ℕ) : ℚ) = 1 - (d : ℚ) * (i : ℚ) := by exact_mod_cast hden_eq
          rw [hdenQ]; field_simp; ring
        rw [h1, div_pow, one_div_div]; push_cast; rfl
      obtain ⟨hok, hred⟩ := red_of_eq_div hndvd hrat_eq
      refine ⟨hok, ?_⟩
      rw [hred, if_neg hipos, hci_cast]
      have hden_zmod : (den : ZMod q) = (-1 : ZMod q) * (d : ZMod q) * ((c : ZMod q) + (i : ZMod q)) := by
        have h1 := congr_arg (Int.cast : ℤ → ZMod q) hden_eq
        push_cast at h1
        rw [h1]; linear_combination hdc_zmod
      push_cast
      rw [hden_zmod, mul_pow, mul_pow, mul_inv, mul_inv]
      have hinv_m1 : ((-1 : ZMod q) ^ k)⁻¹ = (-1 : ZMod q) ^ k := by
        rcases hk with rfl | rfl <;> simp
      rw [hinv_m1]
      calc (d : ZMod q) ^ k * (((-1 : ZMod q) ^ k * ((d : ZMod q) ^ k)⁻¹) * (((c : ZMod q) + (i : ZMod q)) ^ k)⁻¹)
          = (-1 : ZMod q) ^ k * (((d : ZMod q) ^ k * ((d : ZMod q) ^ k)⁻¹) * (((c : ZMod q) + (i : ZMod q)) ^ k)⁻¹) := by ring
        _ = (-1 : ZMod q) ^ k * (((c : ZMod q) + (i : ZMod q)) ^ k)⁻¹ := by
            rw [mul_inv_cancel₀ (pow_ne_zero k hd_ne), one_mul]
  unfold F
  rw [F_filter_eq a d hd2]
  obtain ⟨hok, hsum⟩ := QOk_sum_red _ _ (fun i hi => (hterm i hi).1)
  refine ⟨hok, ?_⟩
  rw [hsum, Finset.sum_congr rfl (fun i hi => (hterm i hi).2)]
  -- Split Ioc (-a) a into i > 0 and i ≤ 0, then reindex u = (c + i).toNat
  set S_all := (Ioc (-(a : ℤ)) (a : ℤ)).filter (fun i : ℤ => i % 2 = (a : ℤ) % 2)
  have hpart := (Finset.sum_filter_add_sum_filter_not S_all (fun i : ℤ => 0 < i)
    (fun i : ℤ => (if 0 < i then (1 : ZMod q) else (-1 : ZMod q) ^ k) *
      ((((c : ℤ) + i).toNat : ZMod q) ^ k)⁻¹)).symm
  rw [hpart]
  congr 1
  · refine Finset.sum_bij (fun i _ => ((c : ℤ) + i).toNat) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [S_all, mem_filter, mem_Ioc] at hi ⊢
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · intro i1 hi1 i2 hi2 h
      simp only [S_all, mem_filter, mem_Ioc] at hi1 hi2
      omega
    · intro u hu
      simp only [mem_filter, mem_Ioc] at hu
      refine ⟨(u : ℤ) - (c : ℤ), ?_, by omega⟩
      simp only [S_all, mem_filter, mem_Ioc]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro i hi
      simp only [S_all, mem_filter, mem_Ioc] at hi
      rw [if_pos hi.2, one_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => ((c : ℤ) + i).toNat) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [S_all, mem_filter, mem_Ioc, not_lt] at hi ⊢
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · intro i1 hi1 i2 hi2 h
      simp only [S_all, mem_filter, mem_Ioc, not_lt] at hi1 hi2
      omega
    · intro u hu
      simp only [mem_filter, mem_Ioc] at hu
      refine ⟨(u : ℤ) - (c : ℤ), ?_, by omega⟩
      simp only [S_all, mem_filter, mem_Ioc, not_lt]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro i hi
      simp only [S_all, mem_filter, mem_Ioc, not_lt] at hi
      rw [if_neg (not_lt.mpr hi.2)]

private lemma sum_Ioc_shift_split {R : Type*} [AddCommGroup R] (f : ℕ → R)
    (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (par : ℕ) :
    (∑ u ∈ (Ioc a c).filter (fun u => u % 2 = par), f u) =
    (∑ u ∈ (Ioc a b).filter (fun u => u % 2 = par), f u) +
    (∑ u ∈ (Ioc b c).filter (fun u => u % 2 = par), f u) := by
  have hdisj : Disjoint ((Ioc a b).filter (fun u => u % 2 = par))
      ((Ioc b c).filter (fun u => u % 2 = par)) := by
    rw [Finset.disjoint_left]; intro u h1 h2; simp only [mem_filter, mem_Ioc] at h1 h2; omega
  rw [← Finset.sum_union hdisj]
  congr 1
  ext u
  simp only [mem_union, mem_filter, mem_Ioc]
  omega

private lemma sum_O1_eq {m a : ℕ} [Fact (15 * m + 1).Prime]
    (hm_even : Even m) (ha1 : 1 ≤ a) (ha2 : a < 2 * m) :
    (∑ t ∈ S (15 * m + 1), O (a : ZMod (15 * m + 1)) 1 (t : ZMod (15 * m + 1))) =
      2 * (∑ u ∈ (Ioc (3 * m) (5 * m)).filter (fun u => u % 2 = a % 2), (u : ZMod (15 * m + 1))⁻¹) +
      (red (15 * m + 1) (F a 1 (1 / 3)) - red (15 * m + 1) (F a 1 (1 / 5))) := by
  set q := 15 * m + 1
  have hm2 : 2 ≤ m := by rcases hm_even with ⟨r, hr⟩; omega
  have h3m_even : (3 * m) % 2 = 0 := by rcases hm_even with ⟨r, rfl⟩; omega
  have h5m_even : (5 * m) % 2 = 0 := by rcases hm_even with ⟨r, rfl⟩; omega
  have hS_eq := S_q_eq_image m hm_even
  have hO1_term : ∀ t ∈ S q,
      O (a : ZMod q) 1 (t : ZMod q) = ((t + a : ℕ) : ZMod q)⁻¹ + ((t - a : ℕ) : ZMod q)⁻¹ := by
    intro t ht
    rw [hS_eq] at ht
    rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
    simp only [mem_Icc] at hj
    unfold O
    have hge : a ≤ 3 * m + 2 * j := by omega
    have hadd_c : ((3 * m + 2 * j + a : ℕ) : ZMod q) = ((3 * m + 2 * j : ℕ) : ZMod q) + (a : ZMod q) :=
      Nat.cast_add (3 * m + 2 * j) a
    rw [hadd_c, Nat.cast_sub hge]
    simp only [pow_one, one_div, neg_div, sub_neg_eq_add]
  rw [Finset.sum_congr rfl hO1_term, Finset.sum_add_distrib]
  have hplus : (∑ t ∈ S q, ((t + a : ℕ) : ZMod q)⁻¹) =
      ∑ u ∈ (Ioc (3 * m + a) (5 * m + a)).filter (fun u => u % 2 = a % 2), (u : ZMod q)⁻¹ := by
    rw [hS_eq]
    refine Finset.sum_bij (fun t _ => t + a) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
      simp only [mem_Icc, mem_filter, mem_Ioc] at hj ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro t1 _ t2 _ h; omega
    · intro u hu
      simp only [mem_filter, mem_Ioc] at hu
      refine ⟨u - a, ?_, by omega⟩
      rw [Finset.mem_image]
      refine ⟨(u - a - 3 * m) / 2, ?_, by omega⟩
      simp only [mem_Icc]; omega
  have hminus : (∑ t ∈ S q, ((t - a : ℕ) : ZMod q)⁻¹) =
      ∑ u ∈ (Ioc (3 * m - a) (5 * m - a)).filter (fun u => u % 2 = a % 2), (u : ZMod q)⁻¹ := by
    rw [hS_eq]
    refine Finset.sum_bij (fun t _ => t - a) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
      simp only [mem_Icc, mem_filter, mem_Ioc] at hj ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro t1 ht1 t2 ht2 h
      rcases Finset.mem_image.mp ht1 with ⟨j1, hj1, rfl⟩
      rcases Finset.mem_image.mp ht2 with ⟨j2, hj2, rfl⟩
      simp only [mem_Icc] at hj1 hj2
      omega
    · intro u hu
      simp only [mem_filter, mem_Ioc] at hu
      refine ⟨u + a, ?_, by omega⟩
      rw [Finset.mem_image]
      refine ⟨(u + a - 3 * m) / 2, ?_, by omega⟩
      simp only [mem_Icc]; omega
  rw [hplus, hminus]
  set f : ℕ → ZMod q := fun u => (u : ZMod q)⁻¹
  have hsp1 := sum_Ioc_shift_split f (3 * m) (3 * m + a) (5 * m + a) (by omega) (by omega) (a % 2)
  have hsp2 := sum_Ioc_shift_split f (3 * m) (5 * m) (5 * m + a) (by omega) (by omega) (a % 2)
  have hsp3 := sum_Ioc_shift_split f (3 * m - a) (5 * m - a) (5 * m) (by omega) (by omega) (a % 2)
  have hsp4 := sum_Ioc_shift_split f (3 * m - a) (3 * m) (5 * m) (by omega) (by omega) (a % 2)
  obtain ⟨_, hF3⟩ := F_red_eq (m := m) (d := 3) (c := 5 * m) (a := a) (k := 1)
    hm_even (Or.inl rfl) (by omega) ha1 ha2 (Or.inl rfl)
  obtain ⟨_, hF5⟩ := F_red_eq (m := m) (d := 5) (c := 3 * m) (a := a) (k := 1)
    hm_even (Or.inr rfl) (by omega) ha1 ha2 (Or.inl rfl)
  simp only [pow_one, Nat.cast_ofNat] at hF3 hF5
  rw [hF3, hF5]
  change (∑ u ∈ (Ioc (3 * m + a) (5 * m + a)).filter (fun u => u % 2 = a % 2), f u) +
         (∑ u ∈ (Ioc (3 * m - a) (5 * m - a)).filter (fun u => u % 2 = a % 2), f u) = _
  linear_combination -hsp1 + hsp2 - hsp3 + hsp4

private lemma sum_O2_eq {m a : ℕ} [Fact (15 * m + 1).Prime]
    (hm_even : Even m) (ha1 : 1 ≤ a) (ha2 : a < 2 * m) :
    (∑ t ∈ S (15 * m + 1), O (a : ZMod (15 * m + 1)) 2 (t : ZMod (15 * m + 1))) =
      red (15 * m + 1) (F a 2 (1 / 3)) - red (15 * m + 1) (F a 2 (1 / 5)) := by
  set q := 15 * m + 1
  have hm2 : 2 ≤ m := by rcases hm_even with ⟨r, hr⟩; omega
  have h3m_even : (3 * m) % 2 = 0 := by rcases hm_even with ⟨r, rfl⟩; omega
  have h5m_even : (5 * m) % 2 = 0 := by rcases hm_even with ⟨r, rfl⟩; omega
  have hS_eq := S_q_eq_image m hm_even
  have hO2_term : ∀ t ∈ S q,
      O (a : ZMod q) 2 (t : ZMod q) = (((t + a : ℕ) : ZMod q) ^ 2)⁻¹ - (((t - a : ℕ) : ZMod q) ^ 2)⁻¹ := by
    intro t ht
    rw [hS_eq] at ht
    rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
    simp only [mem_Icc] at hj
    unfold O
    have hge : a ≤ 3 * m + 2 * j := by omega
    have hadd_c : ((3 * m + 2 * j + a : ℕ) : ZMod q) = ((3 * m + 2 * j : ℕ) : ZMod q) + (a : ZMod q) :=
      Nat.cast_add (3 * m + 2 * j) a
    rw [hadd_c, Nat.cast_sub hge]
    norm_num
  rw [Finset.sum_congr rfl hO2_term, Finset.sum_sub_distrib]
  have hplus : (∑ t ∈ S q, (((t + a : ℕ) : ZMod q) ^ 2)⁻¹) =
      ∑ u ∈ (Ioc (3 * m + a) (5 * m + a)).filter (fun u => u % 2 = a % 2), ((u : ZMod q) ^ 2)⁻¹ := by
    rw [hS_eq]
    refine Finset.sum_bij (fun t _ => t + a) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
      simp only [mem_Icc, mem_filter, mem_Ioc] at hj ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro t1 _ t2 _ h; omega
    · intro u hu
      simp only [mem_filter, mem_Ioc] at hu
      refine ⟨u - a, ?_, by omega⟩
      rw [Finset.mem_image]
      refine ⟨(u - a - 3 * m) / 2, ?_, by omega⟩
      simp only [mem_Icc]; omega
  have hminus : (∑ t ∈ S q, (((t - a : ℕ) : ZMod q) ^ 2)⁻¹) =
      ∑ u ∈ (Ioc (3 * m - a) (5 * m - a)).filter (fun u => u % 2 = a % 2), ((u : ZMod q) ^ 2)⁻¹ := by
    rw [hS_eq]
    refine Finset.sum_bij (fun t _ => t - a) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
      simp only [mem_Icc, mem_filter, mem_Ioc] at hj ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro t1 ht1 t2 ht2 h
      rcases Finset.mem_image.mp ht1 with ⟨j1, hj1, rfl⟩
      rcases Finset.mem_image.mp ht2 with ⟨j2, hj2, rfl⟩
      simp only [mem_Icc] at hj1 hj2
      omega
    · intro u hu
      simp only [mem_filter, mem_Ioc] at hu
      refine ⟨u + a, ?_, by omega⟩
      rw [Finset.mem_image]
      refine ⟨(u + a - 3 * m) / 2, ?_, by omega⟩
      simp only [mem_Icc]; omega
  rw [hplus, hminus]
  set f : ℕ → ZMod q := fun u => ((u : ZMod q) ^ 2)⁻¹
  have hsp1 := sum_Ioc_shift_split f (3 * m) (3 * m + a) (5 * m + a) (by omega) (by omega) (a % 2)
  have hsp2 := sum_Ioc_shift_split f (3 * m) (5 * m) (5 * m + a) (by omega) (by omega) (a % 2)
  have hsp3 := sum_Ioc_shift_split f (3 * m - a) (5 * m - a) (5 * m) (by omega) (by omega) (a % 2)
  have hsp4 := sum_Ioc_shift_split f (3 * m - a) (3 * m) (5 * m) (by omega) (by omega) (a % 2)
  obtain ⟨_, hF3⟩ := F_red_eq (m := m) (d := 3) (c := 5 * m) (a := a) (k := 2)
    hm_even (Or.inl rfl) (by omega) ha1 ha2 (Or.inr rfl)
  obtain ⟨_, hF5⟩ := F_red_eq (m := m) (d := 5) (c := 3 * m) (a := a) (k := 2)
    hm_even (Or.inr rfl) (by omega) ha1 ha2 (Or.inr rfl)
  simp only [Nat.cast_ofNat] at hF3 hF5
  have hneg_sq : (-1 : ZMod q) ^ 2 = 1 := by norm_num
  rw [hneg_sq, one_mul] at hF3 hF5
  rw [hF3, hF5]
  change (∑ u ∈ (Ioc (3 * m + a) (5 * m + a)).filter (fun u => u % 2 = a % 2), f u) -
         (∑ u ∈ (Ioc (3 * m - a) (5 * m - a)).filter (fun u => u % 2 = a % 2), f u) = _
  linear_combination -hsp1 + hsp2 + hsp3 - hsp4

private lemma E_mul_O_ne_local {K : Type*} [Field K] {a b x : K}
    (hab : b - a ≠ 0) (hab2 : b + a ≠ 0)
    (h1 : x + a ≠ 0) (h2 : x - a ≠ 0) (h3 : x + b ≠ 0) (h4 : x - b ≠ 0) :
    E a 1 x * O b 1 x = (1 / (b - a) - 1 / (b + a)) * (O a 1 x - O b 1 x) := by
  unfold E O
  simp only [pow_one]
  field_simp
  ring

private lemma E_mul_O_eq_local {K : Type*} [Field K] {a x : K}
    (h1 : x + a ≠ 0) (h2 : x - a ≠ 0) :
    E a 1 x * O a 1 x = O a 2 x := by
  unfold E O
  simp only [pow_one]
  norm_num
  field_simp
  ring

theorem _root_.solution (θ : ℚ) (hθ0 : 1 / 2 ≤ θ) (hθ1 : θ < 1) (N n : ℕ) (hN : 1 ≤ N) (hn : 1 ≤ n)
    (hint : ∃ z : ℕ, θ * N = z) (hw : IsWSS (15 * N * n + 1)) :
    (Kmat θ (N * n)).det ≠ 0 := by
  set m := N * n
  set q := 15 * m + 1
  have hq_eq : 15 * N * n + 1 = q := by dsimp [q, m]; ring
  rw [hq_eq] at hw
  haveI : Fact q.Prime := ⟨hw.1⟩
  have hq : q.Prime := hw.1
  have hm_pos : 1 ≤ m := by dsimp [m]; nlinarith
  have hq7 : 7 ≤ q := by omega
  have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hm_even : Even m := ⟨m / 2, by omega⟩
  have hm2 : 2 ≤ m := by rcases hm_even with ⟨r, hr⟩; omega
  obtain ⟨hI_card, hI_bounds⟩ := Iθ_card_and_bounds θ hθ0 hθ1 N n hN hn hint
  have hS_eq := S_q_eq_image m hm_even
  have hS_card : (S q).card = m := by
    rw [hS_eq, Finset.card_image_of_injective _ (fun _ _ h => by omega), Nat.card_Icc]
    omega
  -- Lemma 1 gives equality of even and odd harmonic sums on Ioc (3*m) (5*m)
  have hL1 := (lemma1_local q hq7 hw).1
  have hpar_eq :
      (∑ u ∈ (Ioc (3 * m) (5 * m)).filter (fun u => u % 2 = 0), (u : ZMod q)⁻¹) =
      (∑ u ∈ (Ioc (3 * m) (5 * m)).filter (fun u => u % 2 = 1), (u : ZMod q)⁻¹) := by
    have hfilt_rng : (range q).filter (fun k => q < 5 * k ∧ 3 * k < q) = Ioc (3 * m) (5 * m) := by
      ext k; simp only [mem_filter, mem_range, mem_Ioc]; dsimp [q] at *; omega
    rw [hfilt_rng] at hL1
    have hpart := (Finset.sum_filter_add_sum_filter_not (Ioc (3 * m) (5 * m)) (fun k => k % 2 = 0)
      (fun k => (-1 : ZMod q) ^ k * (k : ZMod q)⁻¹)).symm
    rw [hL1] at hpart
    have hev : ∑ k ∈ (Ioc (3 * m) (5 * m)).filter (fun k => k % 2 = 0), (-1 : ZMod q) ^ k * (k : ZMod q)⁻¹ =
        ∑ k ∈ (Ioc (3 * m) (5 * m)).filter (fun k => k % 2 = 0), (k : ZMod q)⁻¹ := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      simp only [mem_filter] at hk
      obtain ⟨r, hr⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
      rw [hr, pow_mul]; norm_num
    have hodd_filt : (Ioc (3 * m) (5 * m)).filter (fun k => ¬ k % 2 = 0) =
        (Ioc (3 * m) (5 * m)).filter (fun k => k % 2 = 1) := by
      ext k; simp only [mem_filter]; exact and_congr_right (fun _ => by omega)
    have hodd : ∑ k ∈ (Ioc (3 * m) (5 * m)).filter (fun k => ¬ k % 2 = 0), (-1 : ZMod q) ^ k * (k : ZMod q)⁻¹ =
        - ∑ k ∈ (Ioc (3 * m) (5 * m)).filter (fun k => k % 2 = 1), (k : ZMod q)⁻¹ := by
      rw [hodd_filt, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      simp only [mem_filter] at hk
      obtain ⟨r, hr⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
      rw [hr, pow_succ, pow_mul]; norm_num
    rw [hev, hodd] at hpart
    exact eq_of_sub_eq_zero (by linear_combination -hpart)
  have hpar_const : ∀ a b : ℕ,
      (∑ u ∈ (Ioc (3 * m) (5 * m)).filter (fun u => u % 2 = a % 2), (u : ZMod q)⁻¹) =
      (∑ u ∈ (Ioc (3 * m) (5 * m)).filter (fun u => u % 2 = b % 2), (u : ZMod q)⁻¹) := by
    intro a b
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, hpar_eq]
  -- Nonvanishing of t ± a in ZMod q for a ∈ Iθ, t ∈ S q
  have hta_ne : ∀ a ∈ Iθ θ m, ∀ t ∈ S q,
      (t : ZMod q) + (a : ZMod q) ≠ 0 ∧ (t : ZMod q) - (a : ZMod q) ≠ 0 := by
    intro a ha t ht
    have ⟨ha1, ha2⟩ := hI_bounds a ha
    rw [hS_eq] at ht
    rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
    simp only [mem_Icc] at hj
    constructor
    · rw [← Nat.cast_add]
      exact zmod_natCast_ne_zero_of_lt (by omega) (by omega)
    · rw [← Nat.cast_sub (by omega)]
      exact zmod_natCast_ne_zero_of_lt (by omega) (by omega)
  -- Check Kentry QOk and exact factorization mod q
  have hK_entry : ∀ a ∈ Iθ θ m, ∀ b ∈ Iθ θ m,
      QOk q (Kentry a b) ∧
      red q (Kentry a b) = ∑ t ∈ S q, E (a : ZMod q) 1 (t : ZMod q) * O (b : ZMod q) 1 (t : ZMod q) := by
    intro a ha b hb
    have ⟨ha1, ha2⟩ := hI_bounds a ha
    have ⟨hb1, hb2⟩ := hI_bounds b hb
    unfold Kentry
    by_cases hab : a ≠ b
    · rw [if_pos hab]
      obtain ⟨hFa3_ok, _⟩ := F_red_eq (m := m) (d := 3) (c := 5 * m) (a := a) (k := 1)
        hm_even (Or.inl rfl) (by omega) ha1 ha2 (Or.inl rfl)
      obtain ⟨hFa5_ok, _⟩ := F_red_eq (m := m) (d := 5) (c := 3 * m) (a := a) (k := 1)
        hm_even (Or.inr rfl) (by omega) ha1 ha2 (Or.inl rfl)
      obtain ⟨hFb3_ok, _⟩ := F_red_eq (m := m) (d := 3) (c := 5 * m) (a := b) (k := 1)
        hm_even (Or.inl rfl) (by omega) hb1 hb2 (Or.inl rfl)
      obtain ⟨hFb5_ok, _⟩ := F_red_eq (m := m) (d := 5) (c := 3 * m) (a := b) (k := 1)
        hm_even (Or.inr rfl) (by omega) hb1 hb2 (Or.inl rfl)
      simp only [Nat.cast_ofNat] at hFa3_ok hFa5_ok hFb3_ok hFb5_ok
      have hba_sub : QOk q (1 / ((b : ℚ) - a)) ∧
          red q (1 / ((b : ℚ) - a)) = 1 / ((b : ZMod q) - a) := by
        by_cases hlt : a < b
        · have heq : (1 : ℚ) / ((b : ℚ) - a) = ((1 : ℤ) : ℚ) / (((b - a : ℕ) : ℚ)) := by
            rw [Nat.cast_sub (le_of_lt hlt)]; norm_num
          have hnd : ¬ q ∣ (b - a) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
          obtain ⟨hok, hred⟩ := red_of_eq_div hnd heq
          refine ⟨hok, ?_⟩
          rw [hred, Int.cast_one, one_mul, Nat.cast_sub (le_of_lt hlt), one_div]
        · have hgt : b < a := by omega
          have heq : (1 : ℚ) / ((b : ℚ) - a) = ((-1 : ℤ) : ℚ) / (((a - b : ℕ) : ℚ)) := by
            have hgtQ : (b : ℚ) < (a : ℚ) := by exact_mod_cast hgt
            rw [Nat.cast_sub (le_of_lt hgt)]; push_cast; rw [div_eq_div_iff (by linarith) (by linarith)]; ring
          have hnd : ¬ q ∣ (a - b) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
          obtain ⟨hok, hred⟩ := red_of_eq_div hnd heq
          refine ⟨hok, ?_⟩
          rw [hred, Int.cast_neg, Int.cast_one, Nat.cast_sub (le_of_lt hgt), one_div]
          have hneg : (a : ZMod q) - b = -((b : ZMod q) - a) := by ring
          rw [hneg, inv_neg]; ring
      have hba_add : QOk q (1 / ((b : ℚ) + a)) ∧
          red q (1 / ((b : ℚ) + a)) = 1 / ((b : ZMod q) + a) := by
        have heq : (1 : ℚ) / ((b : ℚ) + a) = ((1 : ℤ) : ℚ) / (((b + a : ℕ) : ℚ)) := by
          push_cast; rfl
        have hnd : ¬ q ∣ (b + a) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        obtain ⟨hok, hred⟩ := red_of_eq_div hnd heq
        refine ⟨hok, ?_⟩
        rw [hred, Int.cast_one, one_mul, Nat.cast_add, one_div]
      obtain ⟨hpref_ok, hpref_red⟩ := QOk_sub_red hba_sub.1 hba_add.1
      rw [hba_sub.2, hba_add.2] at hpref_red
      obtain ⟨hFa_ok, hFa_red⟩ := QOk_sub_red hFa3_ok hFa5_ok
      obtain ⟨hFb_ok, hFb_red⟩ := QOk_sub_red hFb3_ok hFb5_ok
      have hdiff_eq : F a 1 (1 / 3) - F a 1 (1 / 5) - F b 1 (1 / 3) + F b 1 (1 / 5) =
          (F a 1 (1 / 3) - F a 1 (1 / 5)) - (F b 1 (1 / 3) - F b 1 (1 / 5)) := by ring
      rw [hdiff_eq]
      obtain ⟨hFdiff_ok, hFdiff_red⟩ := QOk_sub_red hFa_ok hFb_ok
      obtain ⟨hmul_ok, hmul_red⟩ := QOk_mul_red hpref_ok hFdiff_ok
      refine ⟨hmul_ok, ?_⟩
      rw [hmul_red, hpref_red, hFdiff_red, hFa_red, hFb_red]
      have hba_ne1 : (b : ZMod q) - a ≠ 0 := by
        intro h
        have h1 : (b : ZMod q) = (a : ZMod q) := sub_eq_zero.mp h
        rw [ZMod.natCast_eq_natCast_iff] at h1
        change b % q = a % q at h1
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        exact hab h1.symm
      have hba_ne2 : (b : ZMod q) + a ≠ 0 := by
        rw [← Nat.cast_add]
        exact zmod_natCast_ne_zero_of_lt (by omega) (by omega)
      have hEO : ∀ t ∈ S q,
          E (a : ZMod q) 1 (t : ZMod q) * O (b : ZMod q) 1 (t : ZMod q) =
            (1 / ((b : ZMod q) - a) - 1 / ((b : ZMod q) + a)) *
              (O (a : ZMod q) 1 (t : ZMod q) - O (b : ZMod q) 1 (t : ZMod q)) := fun t ht =>
        E_mul_O_ne_local hba_ne1 hba_ne2 (hta_ne a ha t ht).1 (hta_ne a ha t ht).2
          (hta_ne b hb t ht).1 (hta_ne b hb t ht).2
      rw [Finset.sum_congr rfl hEO, ← Finset.mul_sum, Finset.sum_sub_distrib,
          sum_O1_eq hm_even ha1 ha2, sum_O1_eq hm_even hb1 hb2, hpar_const a b]
      ring
    · push Not at hab
      subst hab
      rw [if_neg (not_not.mpr rfl)]
      obtain ⟨hFa3_ok, _⟩ := F_red_eq (m := m) (d := 3) (c := 5 * m) (a := a) (k := 2)
        hm_even (Or.inl rfl) (by omega) ha1 ha2 (Or.inr rfl)
      obtain ⟨hFa5_ok, _⟩ := F_red_eq (m := m) (d := 5) (c := 3 * m) (a := a) (k := 2)
        hm_even (Or.inr rfl) (by omega) ha1 ha2 (Or.inr rfl)
      simp only [Nat.cast_ofNat] at hFa3_ok hFa5_ok
      obtain ⟨hsub_ok, hsub_red⟩ := QOk_sub_red hFa3_ok hFa5_ok
      refine ⟨hsub_ok, ?_⟩
      rw [hsub_red, ← sum_O2_eq hm_even ha1 ha2]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      exact (E_mul_O_eq_local (hta_ne a ha t ht).1 (hta_ne a ha t ht).2).symm
  -- Build square E_sq and O_sq via bijection e : Iθ θ m ≃ S q
  haveI : Nonempty (Iθ θ m) := by
    rw [Finset.nonempty_coe_sort, ← Finset.card_pos, hI_card]; omega
  let e : {a // a ∈ Iθ θ m} ≃ {t // t ∈ S q} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hI_card, hS_card, m])
  let E_sq : Matrix {a // a ∈ Iθ θ m} {a // a ∈ Iθ θ m} (ZMod q) :=
    Matrix.of fun a b => E ((a : ℕ) : ZMod q) 1 (((e b : ℕ) : ZMod q))
  let O_sq : Matrix {a // a ∈ Iθ θ m} {a // a ∈ Iθ θ m} (ZMod q) :=
    Matrix.of fun a b => O ((b : ℕ) : ZMod q) 1 (((e a : ℕ) : ZMod q))
  have hK_map : (Kmat θ m).map (red q) = E_sq * O_sq := by
    ext a b
    simp only [Matrix.map_apply, Kmat, Matrix.of_apply, Matrix.mul_apply, E_sq, O_sq]
    rw [(hK_entry a.1 a.2 b.1 b.2).2]
    rw [← Finset.sum_attach (S q)]
    exact (Equiv.sum_comp e (fun t : {t // t ∈ S q} =>
      E (a.1 : ZMod q) 1 (t.1 : ZMod q) * O (b.1 : ZMod q) 1 (t.1 : ZMod q))).symm
  -- Prove E_sq.det ≠ 0 and O_sq.det ≠ 0 via Cauchy determinant!
  let x : {a // a ∈ Iθ θ m} → ZMod q := fun a => ((a.1 : ZMod q) ^ 2)
  let y : {a // a ∈ Iθ θ m} → ZMod q := fun b => (((e b).1 : ZMod q) ^ 2)
  have hx_inj : Function.Injective x := by
    intro a1 a2 h
    have ⟨h1a, h1b⟩ := hI_bounds a1.1 a1.2
    have ⟨h2a, h2b⟩ := hI_bounds a2.1 a2.2
    have hfac : ((a1.1 : ZMod q) - (a2.1 : ZMod q)) * ((a1.1 : ZMod q) + (a2.1 : ZMod q)) = 0 := by
      dsimp [x] at h; linear_combination h
    have hadd_ne : (a1.1 : ZMod q) + (a2.1 : ZMod q) ≠ 0 := by
      rw [← Nat.cast_add]; exact zmod_natCast_ne_zero_of_lt (by omega) (by omega)
    have hsub0 : (a1.1 : ZMod q) = (a2.1 : ZMod q) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hadd_ne)
    rw [ZMod.natCast_eq_natCast_iff] at hsub0
    change a1.1 % q = a2.1 % q at hsub0
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsub0
    exact Subtype.ext hsub0
  have hy_inj : Function.Injective y := by
    intro b1 b2 h
    have ht1 : (e b1).1 ∈ (Icc 1 m).image (fun j => 3 * m + 2 * j) := hS_eq ▸ (e b1).2
    rcases Finset.mem_image.mp ht1 with ⟨j1, hj1, he1⟩
    have ht2 : (e b2).1 ∈ (Icc 1 m).image (fun j => 3 * m + 2 * j) := hS_eq ▸ (e b2).2
    rcases Finset.mem_image.mp ht2 with ⟨j2, hj2, he2⟩
    simp only [mem_Icc] at hj1 hj2
    have hfac : (((e b1).1 : ZMod q) - ((e b2).1 : ZMod q)) * (((e b1).1 : ZMod q) + ((e b2).1 : ZMod q)) = 0 := by
      dsimp [y] at h; linear_combination h
    have hadd_ne : ((e b1).1 : ZMod q) + ((e b2).1 : ZMod q) ≠ 0 := by
      rw [← Nat.cast_add]; exact zmod_natCast_ne_zero_of_lt (by omega) (by omega)
    have hsub0 : ((e b1).1 : ZMod q) = ((e b2).1 : ZMod q) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hadd_ne)
    rw [ZMod.natCast_eq_natCast_iff] at hsub0
    change (e b1).1 % q = (e b2).1 % q at hsub0
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsub0
    exact e.injective (Subtype.ext hsub0)
  have hxy : ∀ a b, x a ≠ y b := by
    intro a b h
    have ⟨ha1, ha2⟩ := hI_bounds a.1 a.2
    have ht : (e b).1 ∈ (Icc 1 m).image (fun j => 3 * m + 2 * j) := hS_eq ▸ (e b).2
    rcases Finset.mem_image.mp ht with ⟨j, hj, hej⟩
    simp only [mem_Icc] at hj
    have hfac : (((e b).1 : ZMod q) - (a.1 : ZMod q)) * (((e b).1 : ZMod q) + (a.1 : ZMod q)) = 0 := by
      dsimp [x, y] at h; linear_combination -h
    have hne1 : ((e b).1 : ZMod q) - (a.1 : ZMod q) ≠ 0 := (hta_ne a.1 a.2 (e b).1 (e b).2).2
    have hne2 : ((e b).1 : ZMod q) + (a.1 : ZMod q) ≠ 0 := (hta_ne a.1 a.2 (e b).1 (e b).2).1
    exact (mul_eq_zero.mp hfac).elim hne1 hne2
  let Cmat : Matrix {a // a ∈ Iθ θ m} {a // a ∈ Iθ θ m} (ZMod q) :=
    Matrix.of fun a b => (x a - y b)⁻¹
  have hC_det : Cmat.det ≠ 0 := cauchy_det_ne_zero x y hx_inj hy_inj hxy
  have hq2 : (2 : ZMod q) ≠ 0 := zmod_natCast_ne_zero_of_lt (a := 2) (by omega) (by omega)
  have hE_eq : E_sq = Matrix.diagonal (fun a : {a // a ∈ Iθ θ m} => (2 : ZMod q) * (a.1 : ZMod q)) * Cmat := by
    ext a b
    simp only [E_sq, Cmat, Matrix.of_apply, Matrix.diagonal_mul, E, pow_one, x, y]
    have hne1 : ((e b).1 : ZMod q) + (a.1 : ZMod q) ≠ 0 := (hta_ne a.1 a.2 (e b).1 (e b).2).1
    have hne2 : ((e b).1 : ZMod q) - (a.1 : ZMod q) ≠ 0 := (hta_ne a.1 a.2 (e b).1 (e b).2).2
    have hne3 : (a.1 : ZMod q) ^ 2 - ((e b).1 : ZMod q) ^ 2 ≠ 0 := sub_ne_zero.mpr (hxy a b)
    field_simp
    ring
  have hO_eq : O_sq = Matrix.diagonal (fun a : {a // a ∈ Iθ θ m} => (-2 : ZMod q) * ((e a).1 : ZMod q)) * Cmatᵀ := by
    ext a b
    simp only [O_sq, Cmat, Matrix.of_apply, Matrix.diagonal_mul, Matrix.transpose_apply, O, pow_one, x, y]
    have hne1 : ((e a).1 : ZMod q) + (b.1 : ZMod q) ≠ 0 := (hta_ne b.1 b.2 (e a).1 (e a).2).1
    have hne2 : ((e a).1 : ZMod q) - (b.1 : ZMod q) ≠ 0 := (hta_ne b.1 b.2 (e a).1 (e a).2).2
    have hne3 : (b.1 : ZMod q) ^ 2 - ((e a).1 : ZMod q) ^ 2 ≠ 0 := sub_ne_zero.mpr (hxy b a)
    field_simp
    ring
  have hE_det : E_sq.det ≠ 0 := by
    rw [hE_eq, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero ?_ hC_det
    rw [Finset.prod_ne_zero_iff]
    intro a _
    have ⟨ha1, ha2⟩ := hI_bounds a.1 a.2
    exact mul_ne_zero hq2 (zmod_natCast_ne_zero_of_lt (by omega) (by omega))
  have hO_det : O_sq.det ≠ 0 := by
    rw [hO_eq, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    refine mul_ne_zero ?_ hC_det
    rw [Finset.prod_ne_zero_iff]
    intro a _
    have ht : (e a).1 ∈ (Icc 1 m).image (fun j => 3 * m + 2 * j) := hS_eq ▸ (e a).2
    rcases Finset.mem_image.mp ht with ⟨j, hj, hej⟩
    simp only [mem_Icc] at hj
    exact mul_ne_zero (neg_ne_zero.mpr hq2) (zmod_natCast_ne_zero_of_lt (by omega) (by omega))
  have hred_det_ne : red q (Kmat θ m).det ≠ 0 := by
    rw [red_det (Kmat θ m) (fun a b => (hK_entry a.1 a.2 b.1 b.2).1), hK_map, Matrix.det_mul]
    exact mul_ne_zero hE_det hO_det
  intro hdet0
  rw [hdet0, red_zero] at hred_det_ne
  exact hred_det_ne rfl

end Nishibuchi2026
