-- Prove2me | solution 1 for MlDsaRound.useHint_makeHint
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T00:59:28.507616+00:00
-- url     : https://prove2.me/submissions/2ae890b2-25a9-4773-951c-2d374e449900

import Mathlib
import Definitions.hex_82.hex_ea.Def_MlDsaRound

import Mathlib
import Definitions.hex_82.hex_ea.Def_MlDsaRound


private theorem modPM_spec (g : ℕ) (hg : 0 < g) (m : ℤ) :
    ((2 * g : ℕ) : ℤ) ∣ (m - MlDsaRound.modPM m (2 * g)) ∧
    -(g : ℤ) < MlDsaRound.modPM m (2 * g) ∧ MlDsaRound.modPM m (2 * g) ≤ (g : ℤ) := by
  have hpos : (0 : ℤ) < ((2 * g : ℕ) : ℤ) := by push_cast; omega
  have h0 := Int.emod_nonneg m hpos.ne'
  have h1 := Int.emod_lt_of_pos m hpos
  have hdiv : ((2 * g : ℕ) : ℤ) ∣ (m - m % ((2 * g : ℕ) : ℤ)) := by
    have := Int.emod_def m ((2 * g : ℕ) : ℤ)
    exact ⟨m / ((2 * g : ℕ) : ℤ), by rw [Int.emod_def]; ring⟩
  have hhalf : (2 * g) / 2 = g := by omega
  unfold MlDsaRound.modPM
  rw [hhalf]
  push_cast at *
  split_ifs with h
  · exact ⟨hdiv, by omega, h⟩
  · refine ⟨?_, by omega, by omega⟩
    have : m - (m % (2 * (g : ℤ)) - 2 * (g : ℤ)) = (m - m % (2 * (g : ℤ))) + 2 * (g : ℤ) := by ring
    rw [this]
    exact dvd_add hdiv dvd_rfl

private theorem modPM_unique (g : ℕ) (hg : 0 < g) (m l : ℤ)
    (hd : ((2 * g : ℕ) : ℤ) ∣ (m - l)) (h1 : -(g : ℤ) < l) (h2 : l ≤ (g : ℤ)) :
    MlDsaRound.modPM m (2 * g) = l := by
  obtain ⟨d1, h3, h4⟩ := modPM_spec g hg m
  have hd2 : ((2 * g : ℕ) : ℤ) ∣ (l - MlDsaRound.modPM m (2 * g)) := by
    have := dvd_sub (dvd_sub d1 hd) (dvd_refl _)
    have e : (m - MlDsaRound.modPM m (2 * g)) - (m - l) = l - MlDsaRound.modPM m (2 * g) := by ring
    rw [← e]; exact dvd_sub d1 hd
  have habs : |l - MlDsaRound.modPM m (2 * g)| < ((2 * g : ℕ) : ℤ) := by
    rw [abs_lt]; push_cast; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hd2 habs
  omega

private theorem decomp_struct (q g m : ℕ) (hg : 0 < g) (hm : 0 < m) (hq : q = 2 * g * m + 1)
    (r : ℤ) :
    ∃ t r0 : ℤ, (r % (q : ℤ) = 2 * (g : ℤ) * t + r0) ∧ -(g : ℤ) < r0 ∧ r0 ≤ (g : ℤ) ∧
      0 ≤ t ∧ t ≤ (m : ℤ) ∧ (t = (m : ℤ) → r0 ≤ 0) ∧
      MlDsaRound.decompose q g r = if t = (m : ℤ) then (0, r0 - 1) else (t, r0) := by
  have hqpos : (0 : ℤ) < (q : ℤ) := by rw [hq]; push_cast; positivity
  have hrp0 := Int.emod_nonneg r hqpos.ne'
  have hrp1 := Int.emod_lt_of_pos r hqpos
  set rp := r % (q : ℤ) with hrp
  obtain ⟨hd, hlo, hhi⟩ := modPM_spec g hg rp
  set r0 := MlDsaRound.modPM rp (2 * g) with hr0
  obtain ⟨t, ht⟩ := hd
  push_cast at ht
  have hgq : (q : ℤ) = 2 * (g : ℤ) * (m : ℤ) + 1 := by rw [hq]; push_cast; ring
  have hg1 : (1 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg
  have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have ht0 : 0 ≤ t := by
    by_contra hneg
    have hneg := not_le.mp hneg
    nlinarith
  have htm : t ≤ (m : ℤ) := by
    by_contra hgt
    have hgt := not_le.mp hgt
    nlinarith
  have htm' : t = (m : ℤ) → r0 ≤ 0 := by
    intro h; subst h; nlinarith
  refine ⟨t, r0, by linarith, hlo, hhi, ht0, htm, htm', ?_⟩
  unfold MlDsaRound.decompose
  simp only []
  rw [← hrp, ← hr0]
  have hcond : (rp - r0 = (q : ℤ) - 1) ↔ t = (m : ℤ) := by
    constructor
    · intro h
      have : 2 * (g : ℤ) * t = 2 * (g : ℤ) * m := by rw [← ht, h, hgq]; ring
      exact mul_left_cancel₀ (by positivity) this
    · intro h; rw [ht, h, hgq]; ring
  by_cases h : t = (m : ℤ)
  · rw [if_pos (hcond.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hcond.1 h')), if_neg h]
    have : (rp - r0) / (2 * (g : ℤ)) = t := by
      rw [ht]; exact Int.mul_ediv_cancel_left _ (by positivity)
    rw [this]

private theorem uniq_rep (g : ℕ) (hg : 0 < g) (t r0 t' l' : ℤ)
    (h : 2 * (g : ℤ) * t + r0 = 2 * (g : ℤ) * t' + l')
    (h1 : -(g : ℤ) < r0) (h2 : r0 ≤ (g : ℤ)) (h3 : -(g : ℤ) < l') (h4 : l' ≤ (g : ℤ)) :
    r0 = l' ∧ t = t' := by
  have hd : (2 * (g : ℤ)) ∣ (l' - r0) := ⟨t - t', by linarith⟩
  have habs : |l' - r0| < 2 * (g : ℤ) := by rw [abs_lt]; constructor <;> omega
  have h0 := Int.eq_zero_of_abs_lt_dvd hd habs
  have hr : r0 = l' := by omega
  refine ⟨hr, ?_⟩
  have : 2 * (g : ℤ) * (t - t') = 0 := by rw [hr] at h; linarith
  rcases mul_eq_zero.1 this with h5 | h5
  · omega
  · omega

private theorem decompose_of_rep (q g m : ℕ) (hg : 0 < g) (hm : 0 < m) (hq : q = 2 * g * m + 1)
    (x h l : ℤ) (hh0 : 0 ≤ h) (hh1 : h < (m : ℤ))
    (hl : (-(g : ℤ) < l ∧ l ≤ (g : ℤ)) ∨ (h = 0 ∧ l = -(g : ℤ)))
    (hx : x ≡ 2 * (g : ℤ) * h + l [ZMOD (q : ℤ)]) :
    MlDsaRound.decompose q g x = (h, l) := by
  obtain ⟨t, r0, hrp, hlo, hhi, ht0, htm, htm', hdec⟩ := decomp_struct q g m hg hm hq x
  have hgq : (q : ℤ) = 2 * (g : ℤ) * (m : ℤ) + 1 := by rw [hq]; push_cast; ring
  have hg1 : (1 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg
  have hqpos : (0 : ℤ) < (q : ℤ) := by rw [hgq]; positivity
  have hxm : x % (q : ℤ) = (2 * (g : ℤ) * h + l) % (q : ℤ) := hx
  rw [hdec]
  by_cases hneg : h = 0 ∧ l < 0
  · obtain ⟨rfl, hl0⟩ := hneg
    have hl' : -(g : ℤ) ≤ l := by omega
    have hgm : 2 * (g : ℤ) ≤ 2 * (g : ℤ) * (m : ℤ) := by
      have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      nlinarith
    have hy : (2 * (g : ℤ) * 0 + l) % (q : ℤ) = l + (q : ℤ) := by
      have : (2 * (g : ℤ) * 0 + l) = (l + (q : ℤ)) + (-1) * (q : ℤ) := by ring
      rw [this, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hy] at hxm
    rw [hxm, hgq] at hrp
    obtain ⟨h1, h2⟩ := uniq_rep g hg t r0 (m : ℤ) (l + 1) (by linarith) hlo hhi (by omega) (by omega)
    subst h2
    rw [if_pos rfl]
    ext <;> simp <;> omega
  · have hl2 : -(g : ℤ) < l ∧ l ≤ (g : ℤ) := by
      rcases hl with h' | ⟨h0, h1⟩
      · exact h'
      · exact absurd ⟨h0, by omega⟩ hneg
    have hy0 : 0 ≤ 2 * (g : ℤ) * h + l := by
      by_cases h0 : h = 0
      · subst h0; by_contra hcon; exact hneg ⟨rfl, by omega⟩
      · have : 1 ≤ h := by omega
        nlinarith
    have hy1 : 2 * (g : ℤ) * h + l < (q : ℤ) := by
      have : h + 1 ≤ (m : ℤ) := by omega
      nlinarith
    rw [Int.emod_eq_of_lt hy0 hy1] at hxm
    rw [hxm] at hrp
    obtain ⟨h1, h2⟩ := uniq_rep g hg t r0 h l hrp.symm hlo hhi hl2.1 hl2.2
    subst h1; subst h2
    have : r0 ≠ r0 - 1 := by omega
    rw [if_neg (by omega)]

private theorem decompose_exists (q g m : ℕ) (hg : 0 < g) (hm : 0 < m) (hq : q = 2 * g * m + 1)
    (r : ℤ) :
    ∃ h l : ℤ, MlDsaRound.decompose q g r = (h, l) ∧ h * (2 * (g : ℤ)) + l ≡ r [ZMOD (q : ℤ)] ∧
      0 ≤ h ∧ h < (m : ℤ) ∧ -(g : ℤ) ≤ l ∧ l ≤ (g : ℤ) := by
  obtain ⟨t, r0, hrp, hlo, hhi, ht0, htm, htm', hdec⟩ := decomp_struct q g m hg hm hq r
  have hmod : r % (q : ℤ) ≡ r [ZMOD (q : ℤ)] := Int.mod_modEq r q
  have hgq : (q : ℤ) = 2 * (g : ℤ) * (m : ℤ) + 1 := by rw [hq]; push_cast; ring
  by_cases h : t = (m : ℤ)
  · rw [if_pos h] at hdec
    refine ⟨0, r0 - 1, hdec, ?_, le_refl _, by exact_mod_cast hm, by omega, by omega⟩
    have h1 : (0 : ℤ) * (2 * (g : ℤ)) + (r0 - 1) = r % (q : ℤ) - (q : ℤ) := by
      subst h; linarith
    rw [h1]
    exact (Int.modEq_iff_dvd.2 ⟨1, by ring⟩ : r % (q : ℤ) - (q : ℤ) ≡ r % (q : ℤ) [ZMOD (q : ℤ)]).trans hmod
  · rw [if_neg h] at hdec
    refine ⟨t, r0, hdec, ?_, ht0, lt_of_le_of_ne htm h, by omega, hhi⟩
    have : t * (2 * (g : ℤ)) + r0 = r % (q : ℤ) := by linarith
    rw [this]; exact hmod

private theorem modEq_of_eq_add (q a b k : ℤ) (h : a = b + k * q) : a ≡ b [ZMOD q] := by
  rw [Int.modEq_iff_dvd]; exact ⟨-k, by rw [h]; ring⟩

private theorem neg_one_emod (m : ℤ) (hm : 0 < m) : (0 - 1 : ℤ) % m = m - 1 := by
  have : (0 - 1 : ℤ) = (m - 1) + (-1) * m := by ring
  rw [this, Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem solution (q gamma2 m : ℕ) (hg : 0 < gamma2) (hm : 0 < m)
    (hq : q = 2 * gamma2 * m + 1) (z r : ℤ) (hz : |z| ≤ (gamma2 : ℤ)) :
    MlDsaRound.useHint q gamma2 (MlDsaRound.makeHint q gamma2 z r) r =
      MlDsaRound.highBits q gamma2 (r + z) := by
  obtain ⟨h, l, hd, hc, h0, h1, l1, l2⟩ := decompose_exists q gamma2 m hg hm hq r
  rw [abs_le] at hz
  obtain ⟨hz1, hz2⟩ := hz
  have hgq : (q : ℤ) = 2 * (gamma2 : ℤ) * (m : ℤ) + 1 := by rw [hq]; push_cast; ring
  have hqd : (q - 1) / (2 * gamma2) = m := by
    rw [hq, Nat.add_sub_cancel]; exact Nat.mul_div_cancel_left m (by omega)
  have hx : r + z ≡ 2 * (gamma2 : ℤ) * h + (l + z) [ZMOD (q : ℤ)] := by
    have := (hc.symm).add_right z
    have e : h * (2 * (gamma2 : ℤ)) + l + z = 2 * (gamma2 : ℤ) * h + (l + z) := by ring
    rwa [e] at this
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  unfold MlDsaRound.useHint MlDsaRound.makeHint MlDsaRound.highBits
  simp only [hd, hqd]
  by_cases hA : -(gamma2 : ℤ) < l + z ∧ l + z ≤ (gamma2 : ℤ)
  · -- the high bits do not change
    have hX := decompose_of_rep q gamma2 m hg hm hq (r + z) h (l + z) h0 h1 (Or.inl hA) hx
    rw [hX]; simp
  · by_cases hB : (gamma2 : ℤ) < l + z
    · have hl0 : 0 < l := by omega
      by_cases hB1 : h + 1 < (m : ℤ)
      · have hx' : r + z ≡ 2 * (gamma2 : ℤ) * (h + 1) + (l + z - 2 * gamma2) [ZMOD (q : ℤ)] := by
          have e : 2 * (gamma2 : ℤ) * h + (l + z) = 2 * (gamma2 : ℤ) * (h + 1) + (l + z - 2 * gamma2) := by ring
          rwa [e] at hx
        have hX := decompose_of_rep q gamma2 m hg hm hq (r + z) (h + 1) (l + z - 2 * gamma2)
          (by omega) hB1 (Or.inl ⟨by omega, by omega⟩) hx'
        rw [hX]
        have hne : h ≠ h + 1 := by omega
        simp only [ne_eq, hne, not_false_eq_true, decide_true, hl0, and_self, if_true]
        exact Int.emod_eq_of_lt (by omega) hB1
      · have hmh : h + 1 = (m : ℤ) := by omega
        have hx' : r + z ≡ 2 * (gamma2 : ℤ) * 0 + (l + z - 2 * gamma2 - 1) [ZMOD (q : ℤ)] := by
          refine hx.trans (modEq_of_eq_add _ _ _ (1 : ℤ) ?_)
          rw [hgq, ← hmh]; ring
        have hX := decompose_of_rep q gamma2 m hg hm hq (r + z) 0 (l + z - 2 * gamma2 - 1)
          le_rfl hmz (by omega) hx'
        rw [hX]
        by_cases hh : h = 0
        · subst hh; simp
        · have hne : h ≠ 0 := hh
          simp only [ne_eq, hne, not_false_eq_true, decide_true, hl0, and_self, if_true]
          rw [hmh]; exact Int.emod_self
    · have hC : l + z ≤ -(gamma2 : ℤ) := by omega
      have hl0 : ¬ (0 < l) := by omega
      by_cases hC1 : 1 ≤ h
      · have hx' : r + z ≡ 2 * (gamma2 : ℤ) * (h - 1) + (l + z + 2 * gamma2) [ZMOD (q : ℤ)] := by
          have e : 2 * (gamma2 : ℤ) * h + (l + z) = 2 * (gamma2 : ℤ) * (h - 1) + (l + z + 2 * gamma2) := by ring
          rwa [e] at hx
        have hX := decompose_of_rep q gamma2 m hg hm hq (r + z) (h - 1) (l + z + 2 * gamma2)
          (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩) hx'
        rw [hX]
        have hne : h ≠ h - 1 := by omega
        simp only [ne_eq, hne, not_false_eq_true, decide_true, hl0, and_false, if_true, if_false]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      · have hh : h = 0 := by omega
        subst hh
        by_cases hC2 : l + z = -(gamma2 : ℤ)
        · have hx' : r + z ≡ 2 * (gamma2 : ℤ) * 0 + (-(gamma2 : ℤ)) [ZMOD (q : ℤ)] := by
            rw [← hC2]; exact hx
          have hX := decompose_of_rep q gamma2 m hg hm hq (r + z) 0 (-(gamma2 : ℤ))
            le_rfl hmz (Or.inr ⟨rfl, rfl⟩) hx'
          rw [hX]; simp
        · have hx' : r + z ≡ 2 * (gamma2 : ℤ) * ((m : ℤ) - 1) + (l + z + 2 * gamma2 + 1)
              [ZMOD (q : ℤ)] := by
            refine hx.trans (modEq_of_eq_add _ _ _ (-1 : ℤ) ?_)
            rw [hgq]; ring
          have hX := decompose_of_rep q gamma2 m hg hm hq (r + z) ((m : ℤ) - 1)
            (l + z + 2 * gamma2 + 1) (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩) hx'
          rw [hX]
          by_cases hm1 : (m : ℤ) = 1
          · rw [hm1]; simp
          · have hne : (0 : ℤ) ≠ (m : ℤ) - 1 := by omega
            simp only [ne_eq, hne, not_false_eq_true, decide_true, hl0, and_false, if_true, if_false]
            rw [neg_one_emod _ hmz]
