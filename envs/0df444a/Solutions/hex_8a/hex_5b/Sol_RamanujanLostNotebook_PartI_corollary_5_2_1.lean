-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_5_2_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:32:50.532478+00:00
-- url     : https://prove2.me/submissions/a71bcd35-6b36-486f-9ff7-31ef5aa7ad29

import Definitions.hex_f7.hex_23.Def_RamanujanLostNotebook_PartI_ch05_ch05G
import Definitions.hex_d9.hex_ff.Def_RamanujanLostNotebook_PartI_ch05_ch05Separated
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_5_2_1`

Title: Periodicity of restricted decomposition counts.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Corollary 5.2.1, p. 129, Corollary 5.2.1.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI
-- Membership in the platform's restricted decomposition family.
private lemma c521_mem (m r j : ℕ) (s : Finset ℕ) :
    s ∈ ch05G m r j ↔
      s ⊆ Finset.range m ∧ s.card = r ∧ ch05Separated s ∧
        (∀ i ∈ s, ∀ k ∈ s, k + 2 ≤ i + m) ∧ (∑ i ∈ s, i) % m = j := by
  classical
  simp only [ch05G, Finset.mem_filter, Finset.mem_powerset]

-- The endpoint condition and the ordinary gap condition together
-- prohibit precisely cyclic adjacency (including the singleton at m=1).
private lemma c521_cyclic (m : ℕ) (s : Finset ℕ) (hm : 0 < m)
    (hs : s ⊆ Finset.range m) :
    (ch05Separated s ∧ (∀ i ∈ s, ∀ j ∈ s, j + 2 ≤ i + m)) ↔
      ∀ i ∈ s, ∀ j ∈ s, (i : ZMod m) + 1 ≠ (j : ZMod m) := by
  constructor
  · rintro ⟨hsep, hend⟩ i hi j hj he
    have hil : i < m := Finset.mem_range.mp (hs hi)
    have hjl : j < m := Finset.mem_range.mp (hs hj)
    have he' : ((i + 1 : ℕ) : ZMod m) = (j : ZMod m) := by
      simpa only [Nat.cast_add, Nat.cast_one] using he
    have hmod := (ZMod.natCast_eq_natCast_iff' (i + 1) j m).mp he'
    rw [Nat.mod_eq_of_lt hjl] at hmod
    by_cases h : i + 1 < m
    · rw [Nat.mod_eq_of_lt h] at hmod
      have hh := hsep i hi j hj (by omega)
      omega
    · have hi1 : i + 1 = m := by omega
      rw [hi1, Nat.mod_self] at hmod
      have hh := hend j hj i hi
      omega
  · intro h
    constructor
    · intro i hi j hj hij
      by_contra hn
      have he : j = i + 1 := by omega
      apply h i hi j hj
      rw [he, Nat.cast_add, Nat.cast_one]
    · intro i hi j hj
      have hil : i < m := Finset.mem_range.mp (hs hi)
      have hjl : j < m := Finset.mem_range.mp (hs hj)
      by_contra hn
      have hi0 : i = 0 := by omega
      have hj1 : j + 1 = m := by omega
      apply h j hj i hi
      calc
        (j : ZMod m) + 1 = ((j + 1 : ℕ) : ZMod m) := by
          rw [Nat.cast_add, Nat.cast_one]
        _ = (i : ZMod m) := by
          rw [hj1, hi0, ZMod.natCast_self, Nat.cast_zero]

private def c521Rot (m : ℕ) (a : ZMod m) (i : ℕ) : ℕ :=
  ((i : ZMod m) + a).val

private lemma c521_rot_lt (m : ℕ) [NeZero m] (a : ZMod m) (i : ℕ) :
    c521Rot m a i < m :=
  ZMod.val_lt _

private lemma c521_rot_cast (m : ℕ) [NeZero m] (a : ZMod m) (i : ℕ) :
    (c521Rot m a i : ZMod m) = (i : ZMod m) + a :=
  ZMod.natCast_zmod_val _

private lemma c521_cast_inj (m i j : ℕ) (hi : i < m) (hj : j < m)
    (h : (i : ZMod m) = (j : ZMod m)) : i = j := by
  have he := (ZMod.natCast_eq_natCast_iff' i j m).mp h
  simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using he

private lemma c521_rot_inj (m : ℕ) [NeZero m] (a : ZMod m) (s : Finset ℕ)
    (hs : s ⊆ Finset.range m) : Set.InjOn (c521Rot m a) (s : Set ℕ) := by
  intro i hi j hj he
  have he' := congrArg (fun k : ℕ => (k : ZMod m)) he
  simp only [c521_rot_cast] at he'
  exact c521_cast_inj m i j (Finset.mem_range.mp (hs hi))
    (Finset.mem_range.mp (hs hj)) (add_right_cancel he')

private lemma c521_rot_inverse (m : ℕ) [NeZero m] (a : ZMod m)
    (s : Finset ℕ) (hs : s ⊆ Finset.range m) :
    (s.image (c521Rot m a)).image (c521Rot m (-a)) = s := by
  have hinv (i : ℕ) (hi : i ∈ s) : c521Rot m (-a) (c521Rot m a i) = i := by
    apply c521_cast_inj m _ _ (c521_rot_lt m (-a) _)
      (Finset.mem_range.mp (hs hi))
    rw [c521_rot_cast, c521_rot_cast]
    abel
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    rw [hinv k hk]
    exact hk
  · intro hi
    exact Finset.mem_image.mpr
      ⟨c521Rot m a i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, hinv i hi⟩

-- Rotation transports the restricted family with its sum residue
-- shifted by r times the rotation parameter.
private lemma c521_transport (m r j j' : ℕ) (hm : 0 < m)
    (hj : j < m) (hj' : j' < m) [NeZero m] (a : ZMod m)
    (hshift : (j : ZMod m) + (r : ZMod m) * a = (j' : ZMod m))
    (s : Finset ℕ) (hs : s ∈ ch05G m r j) :
    s.image (c521Rot m a) ∈ ch05G m r j' := by
  obtain ⟨hsub, hcard, hsep, hend, hsum⟩ := (c521_mem m r j s).mp hs
  let t := s.image (c521Rot m a)
  have ht : t ⊆ Finset.range m := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (c521_rot_lt m a k)
  have hinj := c521_rot_inj m a s hsub
  have hcard' : t.card = r := by
    change (s.image (c521Rot m a)).card = r
    rw [Finset.card_image_of_injOn hinj, hcard]
  have hcyc := (c521_cyclic m s hm hsub).mp ⟨hsep, hend⟩
  have hcyc' : ∀ i ∈ t, ∀ k ∈ t, (i : ZMod m) + 1 ≠ (k : ZMod m) := by
    intro i hi k hk he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    simp only [c521_rot_cast] at he
    apply hcyc u hu v hv
    calc
      (u : ZMod m) + 1 = ((u : ZMod m) + a) + 1 - a := by abel
      _ = ((v : ZMod m) + a) - a := by rw [he]
      _ = (v : ZMod m) := by abel
  obtain ⟨hsep', hend'⟩ := (c521_cyclic m t hm ht).mpr hcyc'
  have hsumcast : ((∑ i ∈ s, i : ℕ) : ZMod m) = (j : ZMod m) := by
    apply (ZMod.natCast_eq_natCast_iff' (∑ i ∈ s, i) j m).mpr
    rw [hsum, Nat.mod_eq_of_lt hj]
  have hrotSum : ((∑ i ∈ t, i : ℕ) : ZMod m) = (j' : ZMod m) := by
    calc
      ((∑ i ∈ t, i : ℕ) : ZMod m) =
          ∑ i ∈ s, ((i : ZMod m) + a) := by
        change ((∑ i ∈ s.image (c521Rot m a), i : ℕ) : ZMod m) = _
        rw [Nat.cast_sum, Finset.sum_image hinj]
        apply Finset.sum_congr rfl
        intro i hi
        exact c521_rot_cast m a i
      _ = ((∑ i ∈ s, i : ℕ) : ZMod m) + (s.card : ZMod m) * a := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
      _ = (j : ZMod m) + (r : ZMod m) * a := by rw [hsumcast, hcard]
      _ = (j' : ZMod m) := hshift
  have hsum' : (∑ i ∈ t, i) % m = j' := by
    have h := (ZMod.natCast_eq_natCast_iff' (∑ i ∈ t, i) j' m).mp hrotSum
    simpa only [Nat.mod_eq_of_lt hj'] using h
  exact (c521_mem m r j' t).mpr ⟨ht, hcard', hsep', hend', hsum'⟩

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (r m k l : ℕ) (hr : 0 < r) (hm : 0 < m)
    (hk : k < Nat.gcd r m) (hl : l < m / Nat.gcd r m) :
    (ch05G m r (l * Nat.gcd r m + k)).card = (ch05G m r k).card := by
  classical
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hd : Nat.gcd r m ∣ m := Nat.gcd_dvd_right r m
  have hdm : m / Nat.gcd r m * Nat.gcd r m = m := Nat.div_mul_cancel hd
  have hk' : k < m := hk.trans_le (Nat.le_of_dvd hm hd)
  have hj : l * Nat.gcd r m + k < m := by
    calc
      l * Nat.gcd r m + k < (l + 1) * Nat.gcd r m := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      _ ≤ (m / Nat.gcd r m) * Nat.gcd r m :=
        Nat.mul_le_mul_right _ (by omega)
      _ = m := hdm
  have hbez : (Nat.gcd r m : ZMod m) =
      (r : ZMod m) * (Nat.gcdA r m : ZMod m) := by
    have h := congrArg (fun z : ℤ => (z : ZMod m)) (Nat.gcd_eq_gcd_ab r m)
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero] using h
  let a : ZMod m := (l : ZMod m) * (Nat.gcdA r m : ZMod m)
  have hshift : (k : ZMod m) + (r : ZMod m) * a =
      ((l * Nat.gcd r m + k : ℕ) : ZMod m) := by
    rw [Nat.cast_add, Nat.cast_mul, hbez]
    dsimp only [a]
    ring
  have hback : ((l * Nat.gcd r m + k : ℕ) : ZMod m) +
      (r : ZMod m) * (-a) = (k : ZMod m) := by
    rw [← hshift]
    ring
  symm
  refine Finset.card_bij'
    (fun s _ => s.image (c521Rot m a))
    (fun s _ => s.image (c521Rot m (-a))) ?_ ?_ ?_ ?_
  · intro s hs
    exact c521_transport m r k (l * Nat.gcd r m + k) hm hk' hj a hshift s hs
  · intro s hs
    exact c521_transport m r (l * Nat.gcd r m + k) k hm hj hk' (-a) hback s hs
  · intro s hs
    exact c521_rot_inverse m a s ((c521_mem m r k s).mp hs).1
  · intro s hs
    simpa only [neg_neg] using
      c521_rot_inverse m (-a) s ((c521_mem m r (l * Nat.gcd r m + k) s).mp hs).1
