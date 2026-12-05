-- Prove2me | solution 1 for ScatPoly.Construction.proposition_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:27:18.141809+00:00
-- url     : https://prove2.me/submissions/67920527-a10a-4788-a132-028a5cdf5cb1

import Mathlib
import Definitions.hex_aa.hex_80.Def_ScatCaps_LinearSets_Model
import Definitions.hex_44.hex_1b.Def_ScatPoly_Construction_Model
import Theorems.hex_5f.hex_c5.Thm_ScatPoly_Construction_proposition_3_2

open ScatPoly.Construction in
theorem solution (F : Type*) [Field F] [Fintype F] (p r t q : ℕ) [Fact p.Prime] [CharP F p]
    (hp : Odd p) (hr : 0 < r) (hq : q = p ^ r) (ht : 3 ≤ t)
    (hcard : Fintype.card F = q ^ (2 * t))
    (h : F) (hh : h ^ (q ^ t + 1) = -1)
    (u v b : F) (hu0 : u ≠ 0) (hu : Lmap q t h u = 0) (hv0 : v ≠ 0) (hv : Mmap q t h v = 0) :
    (Tmap q t h b = 0 ↔ Mmap q t h (b * u) = 0) ∧
    (Mmap q t h (b * u) = 0 ↔ b * Lmap q t h v ∈ Set.range (Mmap q t h)) := by
  obtain ⟨fr, hfr⟩ : ∃ fr : ℕ → F →+* F, ∀ k, fr k = iterateFrobenius F p (r * k) :=
    ⟨_, fun _ => rfl⟩
  have fr_apply : ∀ k x, fr k x = x ^ q ^ k := by
    intro k x; rw [hfr, iterateFrobenius_def, hq, pow_mul]
  have fr_comp : ∀ i j x, fr i (fr j x) = fr (i + j) x := by
    intro i j x; rw [fr_apply, fr_apply, fr_apply, ← pow_mul, ← pow_add, add_comm j i]
  have fr_per : ∀ x, fr (2 * t) x = x := by
    intro x; rw [fr_apply, ← hcard]; exact FiniteField.pow_card x
  obtain ⟨s, hs⟩ : ∃ s : F →+* F, s = fr 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : F →+* F, c = fr t := ⟨_, rfl⟩
  obtain ⟨si, hsi⟩ : ∃ si : F →+* F, si = fr (2 * t - 1) := ⟨_, rfl⟩
  have hssi : ∀ x, s (si x) = x := by
    intro x; rw [hs, hsi, fr_comp, show 1 + (2 * t - 1) = 2 * t by omega, fr_per]
  have hsis : ∀ x, si (s x) = x := by
    intro x; rw [hs, hsi, fr_comp, show 2 * t - 1 + 1 = 2 * t by omega, fr_per]
  have hcc : ∀ x, c (c x) = x := by
    intro x; rw [hc, fr_comp, show t + t = 2 * t by omega, fr_per]
  have hcs : ∀ x, c (s x) = s (c x) := by
    intro x; rw [hc, hs, fr_comp, fr_comp, add_comm]
  have hcsi : ∀ x, c (si x) = si (c x) := by
    intro x; rw [hc, hsi, fr_comp, fr_comp, add_comm]
  have hch : c h * h = -1 := by rw [hc, fr_apply, ← pow_succ]; exact hh
  have h0 : h ≠ 0 := by rintro rfl; simp at hch
  have hs0 : s h ≠ 0 := (map_ne_zero s).2 h0
  have hm : si h ≠ 0 := (map_ne_zero si).2 h0
  have ch : c h = -1 / h := (eq_div_iff h0).2 hch
  have hnu : s h * si h ≠ 1 := by
    intro H
    apply (proposition_3_2 F p r t q hp hr hq (by omega) hcard h hh).1
    have H' := congrArg s H
    rw [map_mul, hssi, map_one] at H'
    rw [hs, fr_comp, fr_apply] at H'
    rw [pow_succ]; exact H'
  have two : (2 : F) ≠ 0 := by
    intro H2
    have H3 : ((2 : ℕ) : F) = 0 := by exact_mod_cast H2
    rw [CharP.cast_eq_zero_iff F p] at H3
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 H3
    subst this
    exact absurd hp (by decide)

  have s_pow (x : F) : s x = x ^ q := by rw [hs, fr_apply, pow_one]
  have c_pow (x : F) : c x = x ^ q ^ t := by rw [hc, fr_apply]
  have si_pow (x : F) : si x = x ^ q ^ (2 * t - 1) := by rw [hsi, fr_apply]
  have cs_pow (x : F) : c (s x) = x ^ q ^ (t + 1) := by rw [hc, hs, fr_comp, fr_apply]
  have csi_pow (x : F) : c (si x) = x ^ q ^ (t - 1) := by
    rw [hc, hsi, fr_comp, show t + (2 * t - 1) = (t - 1) + 2 * t by omega, ← fr_comp,
      fr_per, fr_apply]
  have cs_h : c (s h) = -1 / s h := by rw [hcs, ch, map_div₀, map_neg, map_one]
  have csi_h : c (si h) = -1 / si h := by rw [hcsi, ch, map_div₀, map_neg, map_one]
  have Lout (x : F) : Lmap q t h x = s x + (s h * h) * c (s x) := by
    rw [Lmap, ← s_pow x, ← cs_pow h, ← cs_pow x, cs_h]
    field_simp [hs0] <;> ring
  have Mout (x : F) : Mmap q t h x = c (si x) + h / si h * si x := by
    rw [Mmap, csi_pow x, si_pow h, si_pow x]
  have Lker (x : F) : Lmap q t h x = 0 ↔ x + (h * si h) * c x = 0 := by
    have H : Lmap q t h x = s (x + (h * si h) * c x) := by
      rw [Lout, hcs]
      simp only [map_add, map_mul, hssi]
    rw [H, map_eq_zero_iff s (RingHom.injective s)]
  have Mker (x : F) : Mmap q t h x = 0 ↔ c x + s h / h * x = 0 := by
    have H : Mmap q t h x = si (c x + s h / h * x) := by
      rw [Mout, hcsi]
      simp only [map_add, map_mul, map_div₀, hsis]
    rw [H, map_eq_zero_iff si (RingHom.injective si)]

  have U := (Lker u).mp hu
  have cu : c u = -u / (h * si h) := (eq_div_iff (mul_ne_zero h0 hm)).2 (by linear_combination U)
  have V := (Mker v).mp hv
  have cv : c v = -(s h / h * v) := by linear_combination V
  have Lv : Lmap q t h v ≠ 0 := by
    intro H
    have Hv := (Lker v).mp H
    rw [cv] at Hv
    have Hprod : (1 - s h * si h) * v = 0 := calc
      (1 - s h * si h) * v = v + h * si h * (-(s h / h * v)) := by field_simp [h0] <;> ring
      _ = 0 := Hv
    exact hnu (sub_eq_zero.mp ((mul_eq_zero.mp Hprod).resolve_right hv0)).symm

  have cL : c (Lmap q t h v) = 1 / (s h * h) * Lmap q t h v := by
    rw [Lout]
    simp only [map_add, map_mul, hcc, cs_h, ch]
    field_simp [hs0, h0] <;> ring
  have cM (x : F) : c (Mmap q t h x) = si h / h * Mmap q t h x := by
    rw [Mout]
    simp only [map_add, map_mul, map_div₀, hcc, csi_h, ch]
    field_simp [hm, h0] <;> ring
  have Mimage (z : F) : z ∈ Set.range (Mmap q t h) ↔ c z = si h / h * z := by
    constructor
    · rintro ⟨x, rfl⟩
      exact cM x
    · intro Hz
      refine ⟨s (c z / 2), ?_⟩
      have ctwo : c (2 : F) = 2 := by
        rw [← one_add_one_eq_two, map_add, map_one]
      rw [Mout, hsis, map_div₀, hcc, ctwo, Hz]
      field_simp [two, h0, hm] <;> ring

  have Tzero : Tmap q t h b = 0 ↔ c b = (s h * si h) * b := by
    have H : Tmap q t h b = c b - (s h * si h) * b := by
      rw [Tmap, ← c_pow b, ← s_pow h, ← csi_pow h, csi_h]
      field_simp [hm] <;> ring
    rw [H, sub_eq_zero]
  have buZero : Mmap q t h (b * u) = 0 ↔ c b = (s h * si h) * b := by
    have H : c b * c u + s h / h * (b * u) =
        ((s h * si h) * b - c b) * (u / (h * si h)) := by
      rw [cu]
      field_simp [h0, hm] <;> ring
    rw [Mker, map_mul, H]
    constructor
    · intro Hz
      exact (sub_eq_zero.mp ((mul_eq_zero.mp Hz).resolve_right (div_ne_zero hu0 (mul_ne_zero h0 hm)))).symm
    · intro Hb
      rw [Hb, sub_self, zero_mul]
  have bLvImage : b * Lmap q t h v ∈ Set.range (Mmap q t h) ↔ c b = (s h * si h) * b := by
    rw [Mimage, map_mul, cL]
    have coeff : si h / h = (s h * si h) * (1 / (s h * h)) := by
      field_simp [h0, hs0] <;> ring
    rw [coeff]
    constructor
    · intro H
      apply mul_right_cancel₀ (mul_ne_zero (one_div_ne_zero (mul_ne_zero hs0 h0)) Lv)
      linear_combination H
    · intro Hb
      rw [Hb]
      ring
  exact ⟨Tzero.trans buZero.symm, buZero.trans bLvImage.symm⟩
