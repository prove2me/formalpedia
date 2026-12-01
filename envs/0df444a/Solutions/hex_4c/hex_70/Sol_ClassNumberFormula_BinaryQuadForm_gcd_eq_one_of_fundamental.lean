-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.gcd_eq_one_of_fundamental
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:38:50.076447+00:00
-- url     : https://prove2.me/submissions/6dc4ccd3-368e-4f93-bdf1-77a88a58b9fe

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula

theorem solution (d : ℤ) (hd : IsFundamentalDiscriminant d)
    (f : BinaryQuadForm) (hf : f.disc = d) :
    Int.gcd (Int.gcd f.a f.b) f.c = 1 := by
  obtain ⟨_, hcase⟩ := hd
  set g := Int.gcd (Int.gcd f.a f.b) f.c with hg
  have hg1 : (g : ℤ) ∣ (Int.gcd f.a f.b : ℤ) := Int.gcd_dvd_left _ _
  have hga : (g : ℤ) ∣ f.a := hg1.trans (Int.gcd_dvd_left _ _)
  have hgb : (g : ℤ) ∣ f.b := hg1.trans (Int.gcd_dvd_right _ _)
  have hgc : (g : ℤ) ∣ f.c := Int.gcd_dvd_right _ _
  obtain ⟨a', ha⟩ := hga
  obtain ⟨b', hb⟩ := hgb
  obtain ⟨c', hc⟩ := hgc
  have hdd : d = (g : ℤ) * (g : ℤ) * (b' ^ 2 - 4 * a' * c') := by
    rw [← hf]; simp only [BinaryQuadForm.disc]; rw [ha, hb, hc]; ring
  suffices hu : IsUnit (g : ℤ) by
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  rcases hcase with ⟨_, hsq⟩ | ⟨m, rfl, hm4, hsq⟩
  · exact hsq _ ⟨_, hdd⟩
  · rcases Nat.even_or_odd g with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso
      have hgk : (g : ℤ) = 2 * k := by omega
      rw [hgk] at hdd
      have h4 : 4 * m = 4 * ((k : ℤ) * k * (b' ^ 2 - 4 * a' * c')) := by rw [hdd]; ring
      have hm := Int.eq_of_mul_eq_mul_left (by norm_num : (4 : ℤ) ≠ 0) h4
      have hku : IsUnit (k : ℤ) := hsq _ ⟨_, hm⟩
      have hk1 : (k : ℤ) * k = 1 := by
        rcases Int.isUnit_iff.mp hku with h | h <;> rw [h] <;> norm_num
      rw [hk1, one_mul] at hm
      obtain ⟨t, ht | ht⟩ := Int.even_or_odd' b'
      · have : m = 4 * (t * t - a' * c') := by rw [hm, ht]; ring
        generalize t * t - a' * c' = z at this
        omega
      · have : m = 4 * (t * t + t - a' * c') + 1 := by rw [hm, ht]; ring
        generalize t * t + t - a' * c' = z at this
        omega
    · have hgk : (g : ℤ) = 2 * k + 1 := by omega
      set e := b' ^ 2 - 4 * a' * c' with he
      have h4 : 4 * m = 4 * ((g : ℤ) * g * (m - ((k : ℤ) * k + k) * e)) := by
        rw [hgk] at hdd ⊢
        linear_combination (1 - (2 * (k : ℤ) + 1) ^ 2) * hdd
      have hm := Int.eq_of_mul_eq_mul_left (by norm_num : (4 : ℤ) ≠ 0) h4
      exact hsq _ ⟨_, hm⟩
