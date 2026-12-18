-- Prove2me | solution 1 for MlDsaCore.signature_verifies
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:27:03.643641+00:00
-- url     : https://prove2.me/submissions/bf819e63-b04a-48e3-bded-c77bb935b7ff

import Mathlib
import Definitions.hex_f3.hex_70.Def_MlDsaCore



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


private theorem useHint_makeHint_aux (q gamma2 m : ℕ) (hg : 0 < gamma2) (hm : 0 < m)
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

private theorem highBits_stable_aux (q gamma2 m beta : ℕ) (hg : 0 < gamma2) (hm : 0 < m)
    (hq : q = 2 * gamma2 * m + 1) (s r : ℤ) (hs : |s| ≤ (beta : ℤ))
    (hlow : |MlDsaRound.lowBits q gamma2 r| < (gamma2 : ℤ) - beta) :
    MlDsaRound.highBits q gamma2 (r + s) = MlDsaRound.highBits q gamma2 r := by
  obtain ⟨h, l, hd, hc, h0, h1, l1, l2⟩ := decompose_exists q gamma2 m hg hm hq r
  unfold MlDsaRound.lowBits at hlow
  unfold MlDsaRound.highBits
  rw [hd] at hlow ⊢
  simp only [] at hlow ⊢
  rw [abs_lt] at hlow
  rw [abs_le] at hs
  have hx : r + s ≡ 2 * (gamma2 : ℤ) * h + (l + s) [ZMOD (q : ℤ)] := by
    have := (hc.symm).add_right s
    have e : h * (2 * (gamma2 : ℤ)) + l + s = 2 * (gamma2 : ℤ) * h + (l + s) := by ring
    rwa [e] at this
  have hr := decompose_of_rep q gamma2 m hg hm hq (r + s) h (l + s) h0 h1
    (Or.inl ⟨by omega, by omega⟩) hx
  rw [hr]

private theorem p2r_spec (q d : ℕ) (hq : 0 < q) (hd : 0 < d) (r : ℤ) :
    (MlDsaRound.power2Round q d r).1 * 2 ^ d + (MlDsaRound.power2Round q d r).2 = r % (q : ℤ) ∧
    -(2 : ℤ) ^ (d - 1) < (MlDsaRound.power2Round q d r).2 ∧
    (MlDsaRound.power2Round q d r).2 ≤ (2 : ℤ) ^ (d - 1) := by
  have hg : 0 < 2 ^ (d - 1) := by positivity
  obtain ⟨⟨t, ht⟩, lo, hi⟩ := modPM_spec (2 ^ (d - 1)) hg (r % (q : ℤ))
  have h2 : (2 : ℕ) ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h2z : (2 : ℤ) ^ d = 2 * 2 ^ (d - 1) := by exact_mod_cast h2
  unfold MlDsaRound.power2Round
  simp only []
  rw [h2]
  push_cast at ht lo hi ⊢
  rw [ht, h2z, Int.mul_ediv_cancel_left _ (by positivity)]
  refine ⟨by linarith, lo, hi⟩


open MlDsaCore

private theorem cast_coeff {q : ℕ} [NeZero q] {Rq : Type*} [CommRing Rq] [Algebra (ZMod q) Rq]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι (ZMod q) Rq) (x : Rq) (i : ι) :
    ((coeff q b x i : ℤ) : ZMod q) = b.repr x i := by
  simp [coeff]

private theorem coeff_add {q : ℕ} [NeZero q] {Rq : Type*} [CommRing Rq] [Algebra (ZMod q) Rq]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι (ZMod q) Rq) (x y z : Rq) (h : x = y + z) (i : ι) :
    coeff q b x i ≡ coeff q b y i + coeff q b z i [ZMOD (q : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [cast_coeff, cast_coeff, cast_coeff, h, map_add]
  rfl

private theorem coeff_neg {q : ℕ} [NeZero q] {Rq : Type*} [CommRing Rq] [Algebra (ZMod q) Rq]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι (ZMod q) Rq) (u : Rq) (i : ι) :
    coeff q b (-u) i ≡ -(coeff q b u i) [ZMOD (q : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [cast_coeff, cast_coeff, map_neg]
  rfl

private theorem modPM_odd (q h : ℕ) (hq : q = 2 * h + 1) (x : ℤ) :
    ((q : ℕ) : ℤ) ∣ (x - MlDsaRound.modPM x q) ∧ -(h : ℤ) ≤ MlDsaRound.modPM x q ∧
      MlDsaRound.modPM x q ≤ (h : ℤ) := by
  have hpos : (0 : ℤ) < (q : ℤ) := by omega
  have h0 := Int.emod_nonneg x hpos.ne'
  have h1 := Int.emod_lt_of_pos x hpos
  have hdiv : (q : ℤ) ∣ (x - x % (q : ℤ)) := ⟨x / (q : ℤ), by rw [Int.emod_def]; ring⟩
  have hhalf : q / 2 = h := by omega
  unfold MlDsaRound.modPM
  rw [hhalf]
  have hqz : (q : ℤ) = 2 * (h : ℤ) + 1 := by exact_mod_cast hq
  split_ifs with hc
  · exact ⟨hdiv, by omega, hc⟩
  · refine ⟨?_, by omega, by omega⟩
    have : x - (x % (q : ℤ) - q) = (x - x % (q : ℤ)) + q := by ring
    rw [this]
    exact dvd_add hdiv dvd_rfl

private theorem modPM_congr (q : ℕ) (x x' : ℤ) (h : x ≡ x' [ZMOD (q : ℤ)]) :
    MlDsaRound.modPM x q = MlDsaRound.modPM x' q := by
  have : x % (q : ℤ) = x' % (q : ℤ) := h
  unfold MlDsaRound.modPM
  rw [this]

private theorem highBits_congr (q γ2 : ℕ) (a b : ℤ) (h : a ≡ b [ZMOD (q : ℤ)]) :
    MlDsaRound.highBits q γ2 a = MlDsaRound.highBits q γ2 b := by
  have : a % (q : ℤ) = b % (q : ℤ) := h
  unfold MlDsaRound.highBits MlDsaRound.decompose
  simp only [this]

private theorem abs_modPM_neg (q h : ℕ) (hq : q = 2 * h + 1) (x : ℤ) :
    |MlDsaRound.modPM (-x) q| = |MlDsaRound.modPM x q| := by
  obtain ⟨d1, l1, u1⟩ := modPM_odd q h hq (-x)
  obtain ⟨d2, l2, u2⟩ := modPM_odd q h hq x
  have hd : (q : ℤ) ∣ (MlDsaRound.modPM (-x) q + MlDsaRound.modPM x q) := by
    have := dvd_add d1 d2
    have e : (-x - MlDsaRound.modPM (-x) q) + (x - MlDsaRound.modPM x q) =
        -(MlDsaRound.modPM (-x) q + MlDsaRound.modPM x q) := by ring
    rw [e] at this
    exact (dvd_neg).mp this
  have hqz : (q : ℤ) = 2 * (h : ℤ) + 1 := by exact_mod_cast hq
  have hs : MlDsaRound.modPM (-x) q + MlDsaRound.modPM x q = 0 :=
    Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  have : MlDsaRound.modPM (-x) q = -MlDsaRound.modPM x q := by linarith
  rw [this, abs_neg]

private theorem p2r_recompose {q : ℕ} [NeZero q] (d : ℕ) (hd : 0 < d) {Rq : Type*} [CommRing Rq]
    [Algebra (ZMod q) Rq] {ι : Type*} [Fintype ι] (b : Module.Basis ι (ZMod q) Rq) (x : Rq) :
    (2 : Rq) ^ d * p2rHigh q d b x + p2rLow q d b x = x := by
  conv_rhs => rw [← b.sum_repr x]
  unfold p2rHigh p2rLow ofInts
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  obtain ⟨h1, -, -⟩ := p2r_spec q d (Nat.pos_of_ne_zero (NeZero.ne q)) hd (coeff q b x i)
  have hz : (((MlDsaRound.power2Round q d (coeff q b x i)).1 : ℤ) : ZMod q) * 2 ^ d +
      (((MlDsaRound.power2Round q d (coeff q b x i)).2 : ℤ) : ZMod q) = b.repr x i := by
    have := congrArg (fun z : ℤ => (z : ZMod q)) h1
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ZMod.intCast_mod] at this
    rw [this, cast_coeff]
  simp only [Algebra.smul_def]
  rw [← hz]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

private theorem abs_modPM_le {q : ℕ} {Rq : Type*} [CommRing Rq] [Algebra (ZMod q) Rq]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι (ZMod q) Rq) (x : Rq) (i : ι) :
    |MlDsaRound.modPM (coeff q b x i) q| ≤ (normInf q b x : ℤ) := by
  have h : MlDsaRing.normQ q (coeff q b x i) ≤ normInf q b x :=
    Finset.le_sup (f := fun i => MlDsaRing.normQ q (coeff q b x i)) (Finset.mem_univ i)
  unfold MlDsaRing.normQ at h
  have := Int.natCast_natAbs (MlDsaRound.modPM (coeff q b x i) q)
  rw [← this]
  exact_mod_cast h

private theorem recover_commitment_aux (q γ2 m β d : ℕ) (hg : 0 < γ2) (hm : 0 < m) (hd : 0 < d)
    (hq : q = 2 * γ2 * m + 1)
    {Rq : Type*} [CommRing Rq] [Algebra (ZMod q) Rq] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι (ZMod q) Rq) {k l : ℕ}
    (A : Matrix (Fin k) (Fin l) Rq) (s₁ : Fin l → Rq) (s₂ : Fin k → Rq) (y : Fin l → Rq)
    (c : Rq)
    (hcs₂ : ∀ j, normInf q b (c * s₂ j) ≤ β)
    (hlow : ∀ j i, |MlDsaRound.lowBits q γ2 (coeff q b ((A.mulVec y) j - c * s₂ j) i)| <
      (γ2 : ℤ) - β)
    (hct₀ : ∀ j, normInf q b (c * p2rLow q d b ((A.mulVec s₁ + s₂) j)) < γ2)
    (j : Fin k) :
    useHintOf q γ2 b
        (hintOf q γ2 b (-(c * p2rLow q d b ((A.mulVec s₁ + s₂) j)))
          ((A.mulVec y) j - c * s₂ j + c * p2rLow q d b ((A.mulVec s₁ + s₂) j)))
        ((A.mulVec (y + c • s₁) - c • (fun j => (2 : Rq) ^ d * p2rHigh q d b ((A.mulVec s₁ + s₂) j))) j)
      = highPart q γ2 b ((A.mulVec y) j) := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  have hqh : q = 2 * (γ2 * m) + 1 := by rw [hq]; ring
  have hdec := p2r_recompose (Rq := Rq) d hd b ((A.mulVec s₁ + s₂) j)
  have hw' : (A.mulVec (y + c • s₁) - c • (fun j => (2 : Rq) ^ d * p2rHigh q d b ((A.mulVec s₁ + s₂) j))) j =
      (A.mulVec y) j - c * s₂ j + c * p2rLow q d b ((A.mulVec s₁ + s₂) j) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hdec ⊢
    linear_combination (-c) * hdec
  rw [hw']
  funext i
  simp only [useHintOf, hintOf, highPart]
  set W := (A.mulVec y) j with hW
  set S := c * s₂ j with hS
  set U := c * p2rLow q d b ((A.mulVec s₁ + s₂) j) with hU
  set z0 := MlDsaRound.modPM (coeff q b (-U) i) q with hz0
  set r0 := coeff q b (W - S + U) i with hr0
  -- the hint lemma
  have hzU : |z0| ≤ (γ2 : ℤ) := by
    have h1 : z0 = MlDsaRound.modPM (-(coeff q b U i)) q := modPM_congr q _ _ (coeff_neg b U i)
    rw [h1, abs_modPM_neg q (γ2 * m) hqh]
    have h2 := abs_modPM_le b U i
    have h3 : (normInf q b U : ℤ) < γ2 := by exact_mod_cast hct₀ j
    omega
  have hA := useHint_makeHint_aux q γ2 m hg hm hq z0 r0 hzU
  rw [hA]
  -- r0 + z0 is congruent to the coefficient of W - S
  have hz0m : z0 ≡ coeff q b (-U) i [ZMOD (q : ℤ)] := by
    obtain ⟨hdv, -, -⟩ := modPM_odd q (γ2 * m) hqh (coeff q b (-U) i)
    exact Int.modEq_iff_dvd.mpr hdv
  have hX : coeff q b (W - S) i ≡ r0 + z0 [ZMOD (q : ℤ)] := by
    have e := coeff_add b (W - S) (W - S + U) (-U) (by ring) i
    exact e.trans (Int.ModEq.add_left _ hz0m.symm)
  rw [highBits_congr q γ2 _ _ hX.symm]
  -- stability: W = (W - S) + S
  set s0 := MlDsaRound.modPM (coeff q b S i) q with hs0
  have hs0m : s0 ≡ coeff q b S i [ZMOD (q : ℤ)] := by
    obtain ⟨hdv, -, -⟩ := modPM_odd q (γ2 * m) hqh (coeff q b S i)
    exact Int.modEq_iff_dvd.mpr hdv
  have hs0b : |s0| ≤ (β : ℤ) := by
    have h2 : |s0| ≤ (normInf q b S : ℤ) := abs_modPM_le b S i
    have h3 : (normInf q b S : ℤ) ≤ β := by exact_mod_cast hcs₂ j
    omega
  have hWm : coeff q b W i ≡ coeff q b (W - S) i + s0 [ZMOD (q : ℤ)] := by
    have e := coeff_add b W (W - S) S (by ring) i
    exact e.trans (Int.ModEq.add_left _ hs0m.symm)
  have hst := highBits_stable_aux q γ2 m β hg hm hq s0 (coeff q b (W - S) i) hs0b (hlow j i)
  rw [← hst]
  exact highBits_congr q γ2 _ _ hWm.symm

theorem solution (q γ2 m β d γ1 : ℕ) (hg : 0 < γ2) (hm : 0 < m) (hd : 0 < d)
    (hq : q = 2 * γ2 * m + 1)
    {Rq : Type*} [CommRing Rq] [Algebra (ZMod q) Rq] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι (ZMod q) Rq) {k l : ℕ}
    (A : Matrix (Fin k) (Fin l) Rq) (s₁ : Fin l → Rq) (s₂ : Fin k → Rq) (y : Fin l → Rq)
    {M C W : Type*} (μ : M) (H : M → W → C) (enc : (Fin k → ι → ℤ) → W) (sampleInBall : C → Rq)
    (ctilde : C) (c : Rq)
    (hc : c = sampleInBall ctilde)
    (hctilde : ctilde = H μ (enc (fun j => highPart q γ2 b ((A.mulVec y) j))))
    (hz : ∀ i, (normInf q b ((y + c • s₁) i) : ℤ) < (γ1 : ℤ) - β)
    (hcs₂ : ∀ j, normInf q b (c * s₂ j) ≤ β)
    (hlow : ∀ j i, |MlDsaRound.lowBits q γ2 (coeff q b ((A.mulVec y) j - c * s₂ j) i)| <
      (γ2 : ℤ) - β)
    (hct₀ : ∀ j, normInf q b (c * p2rLow q d b ((A.mulVec s₁ + s₂) j)) < γ2) :
    verifyAccepts q γ2 d γ1 β b A (fun j => p2rHigh q d b ((A.mulVec s₁ + s₂) j)) μ H enc sampleInBall
      ctilde (y + c • s₁)
      (fun j => hintOf q γ2 b (-(c * p2rLow q d b ((A.mulVec s₁ + s₂) j)))
        ((A.mulVec y) j - c * s₂ j + c * p2rLow q d b ((A.mulVec s₁ + s₂) j))) := by
  unfold verifyAccepts
  refine ⟨hz, ?_⟩
  rw [← hc]
  calc ctilde = H μ (enc (fun j => highPart q γ2 b ((A.mulVec y) j))) := hctilde
    _ = _ := by
      congr 2
      funext j
      exact (recover_commitment_aux q γ2 m β d hg hm hd hq b A s₁ s₂ y c hcs₂ hlow hct₀ j).symm
