-- Prove2me | solution 1 for HZTractability.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:48:12.767745+00:00
-- url     : https://prove2.me/submissions/eaa164b7-feb3-4326-83f9-37cfbab2db3d

import Mathlib
import Definitions.hex_10.hex_56.Def_HZTractability_kappa
import Definitions.hex_29.hex_26.Def_HZTractability_admissible
import Definitions.hex_6a.hex_61.Def_HZTractability_Lp
import Definitions.hex_a0.hex_a4.Def_HZTractability_bvQ
import Definitions.hex_c3.hex_7d.Def_HZTractability_FvQ
import Definitions.hex_d4.hex_0a.Def_HZTractability_SRFQ

section
namespace HZTractability
namespace Dev.A1

lemma pack (q : ℚ) (z : ℤ) (h : q = z) (hq : 0 < q) :
    ((⌈q⌉₊ : ℕ) : ℚ) = q ∧ 0 < q := by
  refine ⟨?_, hq⟩
  have hz : 0 ≤ z := by
    have : (0:ℚ) < z := h ▸ hq
    exact_mod_cast this.le
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  rw [h]; simp

lemma pack_ceil (y : ℚ) (hy : 0 < y) :
    ((⌈((⌈y⌉ : ℤ) : ℚ)⌉₊ : ℕ) : ℚ) = ((⌈y⌉ : ℤ) : ℚ) ∧ 0 < ((⌈y⌉ : ℤ) : ℚ) := by
  have : 0 < ⌈y⌉ := Int.ceil_pos.mpr hy
  exact pack _ ⌈y⌉ rfl (by exact_mod_cast this)

lemma pack_ceil1 (y : ℚ) (hy : 0 ≤ y) :
    ((⌈(((⌈y⌉ : ℤ) : ℚ) + 1)⌉₊ : ℕ) : ℚ) = ((⌈y⌉ : ℤ) : ℚ) + 1 ∧ 0 < ((⌈y⌉ : ℤ) : ℚ) + 1 := by
  have : 0 ≤ ⌈y⌉ := Int.ceil_nonneg hy
  have h2 : (0:ℚ) ≤ ((⌈y⌉ : ℤ) : ℚ) := by exact_mod_cast this
  exact pack _ (⌈y⌉ + 1) (by push_cast; rfl) (by linarith)


lemma stage2 (a : ℚ) (ha0 : 0 < a) (ha1 : a < 1) (τ : ℚ) (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 1 / 200 / 100) (K h o D A m : ℕ) (hh : h ≤ 2)
    (ho1 : 1 ≤ o) (ho2 : o ≤ 2) (hAD : (A:ℚ) = a * D) (hDq : (1:ℚ) ≤ D)
    (hAq0 : (0:ℚ) < A) (hK0 : (0:ℚ) < K) (G : ℚ) (hGdef : G = gam a * K)
    (hGval : G = a^2 * D^4 * m) (hG0 : 0 < G) (t : ℚ) (htdef : t = 1 / G) (ht0 : 0 < t)
    (hGt : G * t = 1) (hKt : a^2 * K * t = 1 - a^2) (hs : 1 / a^2 = 1 + K * t)
    (b : ℚ) (hbdef : b = 64 * (D:ℚ)^2) (hbpos : 64 ≤ b) (hCb : (Cc a : ℚ) = b / 4)
    (hbb : (bb a : ℚ) = b) (E : ℚ) (hE40 : 40000 ≤ E) (hEt : E * t ≤ 1 - a)
    (hK40 : 40000 ≤ (K:ℚ)) (hGE : E ≤ G)
    (hLq : Lp a K = 1 + (K - 3) * t) (hUq : Up a K = 1 + (K - 1) * t) (hwq : wp a K = 2 * t)
    (hηq : eta a τ K = 2 * τ * t) (hcq : cvQ a K o = o * G - b)
    (hSLq : SLQ a K o = o * K + b / 4) (hSMq : SMQ a K o = a * (o * G - b + b / 4))
    (hSHq : SHQ a = a^2 * (b / 2)) (hcge : 7 * b + 40000 ≤ o * G - b) :
    (∀ q ∈ ({bvQ a h, cvQ a K o, FvQ a K o, ARFQ a τ K o, ARUQ a τ K o, SLQ a K o, SMQ a K o,
        SHQ a, SRFQ a τ K o, SRUQ a τ K o} : Set ℚ), ((⌈q⌉₊ : ℕ) : ℚ) = q ∧ 0 < q) ∧
    1 < Lp a K ∧ Lp a K < Up a K ∧
    SLQ a K o + SMQ a K o < FvQ a K o ∧ SHQ a < cvQ a K o ∧
    SRFQ a τ K o < ARFQ a τ K o ∧ SRUQ a τ K o < ARUQ a τ K o ∧
    (1 + a) / (2 * a) ≤ a * Lp a K ∧ a * (Up a K + eta a τ K) < 1 / a ∧
    Lp a K + eta a τ K < Up a K ∧
    a * (Lp a K + eta a τ K) < 1 / a ∧ a ^ 2 * (Up a K + eta a τ K) < 1 ∧
    6 * a ^ 2 * wp a K * (1 + τ) / (Lp a K - 1) + 2 * τ < 1 / 200 / 10 ∧
    eta a τ K / wp a K = τ ∧ τ < 1 / 200 / 4 := by
  have hhq : (h:ℚ) ≤ 2 := by exact_mod_cast hh
  have hh0 : (0:ℚ) ≤ h := by positivity
  have ha2 : a^2 ≤ 1 := by nlinarith
  have hcpos : 0 < (o:ℚ) * G - b := by linarith
  have hSLpos : 0 < SLQ a K o := by
    rw [hSLq]
    have : (0:ℚ) ≤ o * K := by positivity
    linarith
  have hSMpos : 0 < SMQ a K o := by
    rw [hSMq]; exact mul_pos ha0 (by linarith)
  have htheta0 : 0 < theta a := lt_min ha0 (by linarith)
  have hthetaa : theta a ≤ a := min_le_left _ _
  have hx0 : 0 < SLQ a K o + SMQ a K o := by linarith
  have hxθ : SLQ a K o + SMQ a K o ≤ (SLQ a K o + SMQ a K o) / theta a := by
    rw [le_div_iff₀ htheta0]
    have := mul_le_mul_of_nonneg_left (show theta a ≤ 1 by linarith) hx0.le
    linarith
  have hFdef : FvQ a K o = ((⌈(SLQ a K o + SMQ a K o) / theta a⌉ : ℤ) : ℚ) + 1 := rfl
  have hFgt : SLQ a K o + SMQ a K o < FvQ a K o := by
    rw [hFdef]
    have := Int.le_ceil ((SLQ a K o + SMQ a K o) / theta a)
    linarith
  have hFpos : 0 < FvQ a K o := by linarith
  have hηpos : 0 < eta a τ K := by rw [hηq]; positivity
  have hτ2 : τ ≤ 1 / 20000 := by linarith
  have hL1 : 1 < Lp a K := by
    rw [hLq]
    have : 0 < ((K:ℚ) - 3) * t := mul_pos (by linarith) ht0
    linarith
  have hLU : Lp a K < Up a K := by
    rw [hLq, hUq]; linarith
  have h8 : (1 + a) / (2 * a) ≤ a * Lp a K := by
    rw [div_le_iff₀ (by positivity)]
    have h : a * Lp a K * (2 * a) = 2 - 6 * a^2 * t := by
      rw [hLq]; linear_combination 2 * hKt
    have h1 := mul_le_mul_of_nonneg_right ha2 ht0.le
    have h2 := mul_le_mul_of_nonneg_right hE40 ht0.le
    linarith
  have haL1 : 1 < a * Lp a K := by
    have : 1 < (1 + a) / (2 * a) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  have haU1 : 1 < a * Up a K := by
    have := mul_lt_mul_of_pos_left hLU ha0
    linarith
  have hU9 : a * (Up a K + eta a τ K) * a = 1 - a^2 * t * (1 - 2 * τ) := by
    rw [hUq, hηq]; linear_combination hKt
  have hpos9 : 0 < a^2 * t * (1 - 2 * τ) :=
    mul_pos (by positivity) (by linarith)
  have hi9 : a * (Up a K + eta a τ K) < 1 / a := by
    rw [lt_div_iff₀ ha0]; linarith
  have hi12 : a^2 * (Up a K + eta a τ K) < 1 := by
    have : a^2 * (Up a K + eta a τ K) = a * (Up a K + eta a τ K) * a := by ring
    linarith
  have hi10 : Lp a K + eta a τ K < Up a K := by
    rw [hLq, hUq, hηq]
    have := mul_lt_mul_of_pos_right (show τ < 1 by linarith) ht0
    linarith
  have hi11 : a * (Lp a K + eta a τ K) < 1 / a := by
    rw [lt_div_iff₀ ha0]
    have h : a * (Lp a K + eta a τ K) * a = 1 - a^2 * t * (3 - 2 * τ) := by
      rw [hLq, hηq]; linear_combination hKt
    have : 0 < a^2 * t * (3 - 2 * τ) := mul_pos (by positivity) (by linarith)
    linarith
  have hi13 : 6 * a ^ 2 * wp a K * (1 + τ) / (Lp a K - 1) + 2 * τ < 1 / 200 / 10 := by
    have hK3 : (0:ℚ) < K - 3 := by linarith
    have e : 6 * a ^ 2 * wp a K * (1 + τ) / (Lp a K - 1) = 12 * a^2 * (1 + τ) / (K - 3) := by
      rw [hwq, hLq]
      have : (1 + ((K:ℚ) - 3) * t - 1) = (K - 3) * t := by ring
      rw [this]
      field_simp
      ring
    rw [e]
    have h : 12 * a^2 * (1 + τ) / (K - 3) < 1 / 200 / 10 - 2 * τ := by
      rw [div_lt_iff₀ hK3]
      have h1 : (1/2000 - 1/10000) * ((K:ℚ) - 3) ≤ (1/200/10 - 2 * τ) * ((K:ℚ) - 3) :=
        mul_le_mul_of_nonneg_right (by linarith) hK3.le
      have h2 := mul_le_mul_of_nonneg_right ha2 (show (0:ℚ) ≤ 1 + τ by linarith)
      linarith
    linarith
  have hi14 : eta a τ K / wp a K = τ := by
    rw [hηq, hwq]; field_simp
  have hi15 : τ < 1 / 200 / 4 := by linarith
  -- supplies
  have hSRFarg : 0 < (FvQ a K o + 1) / (a * eta a τ K) := by
    apply div_pos (by linarith) (mul_pos ha0 hηpos)
  have hSRUarg : 0 < (cvQ a K o + 1) / (a * eta a τ K) := by
    apply div_pos (by rw [hcq]; linarith) (mul_pos ha0 hηpos)
  have hSRFdef : SRFQ a τ K o = ((⌈(FvQ a K o + 1) / (a * eta a τ K)⌉ : ℤ) : ℚ) := rfl
  have hSRUdef : SRUQ a τ K o = ((⌈(cvQ a K o + 1) / (a * eta a τ K)⌉ : ℤ) : ℚ) := rfl
  have hSRFpos : 0 < SRFQ a τ K o := by
    rw [hSRFdef]
    have : 0 < ⌈(FvQ a K o + 1) / (a * eta a τ K)⌉ := Int.ceil_pos.mpr hSRFarg
    exact_mod_cast this
  have hSRUpos : 0 < SRUQ a τ K o := by
    rw [hSRUdef]
    have : 0 < ⌈(cvQ a K o + 1) / (a * eta a τ K)⌉ := Int.ceil_pos.mpr hSRUarg
    exact_mod_cast this
  have hARFdef : ARFQ a τ K o = ((⌈a * Lp a K * SRFQ a τ K o⌉ : ℤ) : ℚ) := rfl
  have hARUdef : ARUQ a τ K o = ((⌈a * Up a K * SRUQ a τ K o⌉ : ℤ) : ℚ) := rfl
  have hRF : SRFQ a τ K o < ARFQ a τ K o := by
    rw [hARFdef]
    have := Int.le_ceil (a * Lp a K * SRFQ a τ K o)
    have h2 := mul_lt_mul_of_pos_right haL1 hSRFpos
    linarith
  have hRU : SRUQ a τ K o < ARUQ a τ K o := by
    rw [hARUdef]
    have := Int.le_ceil (a * Up a K * SRUQ a τ K o)
    have h2 := mul_lt_mul_of_pos_right haU1 hSRUpos
    linarith
  have hARFpos : 0 < ARFQ a τ K o := by linarith
  have hARUpos : 0 < ARUQ a τ K o := by linarith
  have hSHc : SHQ a < cvQ a K o := by
    rw [hSHq, hcq]
    have := mul_le_mul_of_nonneg_right ha2 (show (0:ℚ) ≤ b / 2 by linarith)
    linarith
  have hSHpos : 0 < SHQ a := by
    rw [hSHq]; exact mul_pos (by positivity) (by linarith)
  -- integrality
  have p1 := pack (bvQ a h) (64 * (D:ℤ)^2 + 1 - 3 * h)
    (by unfold bvQ; rw [hbb, hbdef]; push_cast; ring)
    (by unfold bvQ; rw [hbb]; linarith)
  have p2 := pack (cvQ a K o) ((o:ℤ) * A^2 * D^2 * m - 64 * D^2)
    (by rw [hcq, hGval, hbdef]; push_cast; rw [hAD]; ring)
    (by rw [hcq]; exact hcpos)
  have p3 : ((⌈FvQ a K o⌉₊ : ℕ) : ℚ) = FvQ a K o ∧ 0 < FvQ a K o := by
    rw [hFdef]; exact pack_ceil1 _ (by positivity)
  have p4 : ((⌈ARFQ a τ K o⌉₊ : ℕ) : ℚ) = ARFQ a τ K o ∧ 0 < ARFQ a τ K o := by
    rw [hARFdef]
    have h0 : 0 < a * Lp a K * SRFQ a τ K o := by
      have := mul_pos (show 0 < a * Lp a K by linarith) hSRFpos
      exact this
    exact pack_ceil _ h0
  have p5 : ((⌈ARUQ a τ K o⌉₊ : ℕ) : ℚ) = ARUQ a τ K o ∧ 0 < ARUQ a τ K o := by
    rw [hARUdef]
    have h0 : 0 < a * Up a K * SRUQ a τ K o :=
      mul_pos (show 0 < a * Up a K by linarith) hSRUpos
    exact pack_ceil _ h0
  have p6 := pack (SLQ a K o) ((o:ℤ) * K + 16 * D^2)
    (by rw [hSLq, hbdef]; push_cast; ring) hSLpos
  have p7 := pack (SMQ a K o) ((A:ℤ) * D * (o * A^2 * m - 48))
    (by rw [hSMq, hGval, hbdef]; push_cast; rw [hAD]; ring) hSMpos
  have p8 := pack (SHQ a) (32 * (A:ℤ)^2)
    (by rw [hSHq, hbdef]; push_cast; rw [hAD]; ring) hSHpos
  have p9 : ((⌈SRFQ a τ K o⌉₊ : ℕ) : ℚ) = SRFQ a τ K o ∧ 0 < SRFQ a τ K o := by
    rw [hSRFdef]; exact pack_ceil _ hSRFarg
  have p10 : ((⌈SRUQ a τ K o⌉₊ : ℕ) : ℚ) = SRUQ a τ K o ∧ 0 < SRUQ a τ K o := by
    rw [hSRUdef]; exact pack_ceil _ hSRUarg
  refine ⟨?_, hL1, hLU, hFgt, hSHc, hRF, hRU, h8, hi9, hi10, hi11, hi12, hi13, hi14, hi15⟩
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end Dev.A1

theorem chk_lemma_A_1 (a : ℚ) (ha0 : 0 < a) (ha1 : a < 1) (τ : ℚ) (hτ0 : 0 < τ)
    (hτ1 : τ ≤ kappa / 100) (K : ℕ) (hK : admissible a K) (h o : ℕ) (hh : h ≤ 2)
    (ho1 : 1 ≤ o) (ho2 : o ≤ 2) :
    (∀ q ∈ ({bvQ a h, cvQ a K o, FvQ a K o, ARFQ a τ K o, ARUQ a τ K o, SLQ a K o, SMQ a K o,
        SHQ a, SRFQ a τ K o, SRUQ a τ K o} : Set ℚ), ((⌈q⌉₊ : ℕ) : ℚ) = q ∧ 0 < q) ∧
    1 < Lp a K ∧ Lp a K < Up a K ∧
    SLQ a K o + SMQ a K o < FvQ a K o ∧ SHQ a < cvQ a K o ∧
    SRFQ a τ K o < ARFQ a τ K o ∧ SRUQ a τ K o < ARUQ a τ K o ∧
    (1 + a) / (2 * a) ≤ a * Lp a K ∧ a * (Up a K + eta a τ K) < 1 / a ∧
    Lp a K + eta a τ K < Up a K ∧
    a * (Lp a K + eta a τ K) < 1 / a ∧ a ^ 2 * (Up a K + eta a τ K) < 1 ∧
    6 * a ^ 2 * wp a K * (1 + τ) / (Lp a K - 1) + 2 * τ < kappa / 10 ∧
    eta a τ K / wp a K = τ ∧ τ < kappa / 4 := by
  obtain ⟨hKpos, ⟨m, hm⟩, hadm⟩ := hK
  have hk : kappa = 1/200 := rfl
  rw [hk] at hτ1 hadm ⊢
  have hnum : (0:ℤ) < a.num := Rat.num_pos.mpr ha0
  have hAD : (Aa a : ℚ) = a * (Da a : ℚ) := by
    have h1 : (a.num : ℚ) / a.den = a := Rat.num_div_den a
    have h2 : ((a.num.natAbs : ℕ) : ℚ) = (a.num : ℚ) := by
      have : ((a.num.natAbs : ℕ) : ℤ) = a.num := Int.natAbs_of_nonneg hnum.le
      rw [← Int.cast_natCast, this]
    have hd : (a.den : ℚ) ≠ 0 := by positivity
    unfold Aa Da
    rw [h2]
    rw [div_eq_iff hd] at h1
    linarith
  have hDpos : 0 < Da a := a.den_pos
  have hbq : (bb a : ℚ) = 64 * (Da a : ℚ)^2 := by simp [bb, Cc]; ring
  have hCq : (Cc a : ℚ) = 16 * (Da a : ℚ)^2 := by simp [Cc]
  have hApos : 0 < Aa a := by
    unfold Aa; exact Int.natAbs_pos.mpr hnum.ne'
  generalize Aa a = A at *
  generalize Da a = D at *

  have hDq : (1:ℚ) ≤ D := by exact_mod_cast hDpos
  have hDq0 : (0:ℚ) < D := by linarith
  have hAq0 : (0:ℚ) < A := by exact_mod_cast hApos
  have hAltD : A < D := by
    have : (A:ℚ) < D := by rw [hAD]; nlinarith
    exact_mod_cast this
  have hKq : (K:ℚ) = D^4 * (1 - a^2) * m := by
    have h1 : A^2 ≤ D^2 := Nat.pow_le_pow_left hAltD.le 2
    have h2 : (K:ℚ) = (D:ℚ)^2 * ((D:ℚ)^2 - (A:ℚ)^2) * m := by
      rw [hm]; push_cast [Nat.cast_sub h1]; ring
    rw [h2, hAD]; ring
  have hmpos : (0:ℚ) < m := by
    have : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0] at hm; simp at hm; omega
      · exact h0
    exact_mod_cast this
  have hK0 : (0:ℚ) < K := by exact_mod_cast hKpos
  have hgam : gam a * K = a^2 * D^4 * m := by
    have : (1 - a^2) ≠ 0 := by nlinarith
    unfold gam
    rw [hKq]; field_simp
  obtain ⟨G, hGdef⟩ : ∃ G, G = gam a * K := ⟨_, rfl⟩
  have hGval : G = a^2 * D^4 * m := by rw [hGdef, hgam]
  have hG0 : 0 < G := by rw [hGval]; positivity
  obtain ⟨t, htdef⟩ : ∃ t : ℚ, t = 1 / G := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; positivity
  have hGt : G * t = 1 := by rw [htdef]; field_simp
  have hKt : a^2 * K * t = 1 - a^2 := by
    calc a^2 * K * t = (a^2 * D^4 * m) * t * (1 - a^2) := by rw [hKq]; ring
      _ = 1 - a^2 := by rw [← hGval, hGt]; ring
  have hs : 1 / a^2 = 1 + K * t := by
    rw [div_eq_iff (by positivity)]
    linear_combination (-1:ℚ) * hKt
  obtain ⟨b, hbdef⟩ : ∃ b : ℚ, b = 64 * (D:ℚ)^2 := ⟨_, rfl⟩
  have hbpos : 64 ≤ b := by rw [hbdef]; nlinarith
  have hCb : (Cc a : ℚ) = b / 4 := by rw [hCq, hbdef]; ring
  have hbb : (bb a : ℚ) = b := by rw [hbq, hbdef]
  obtain ⟨E, hEdef⟩ : ∃ E : ℚ, E = 8 * b + 40000 := ⟨_, rfl⟩
  have hE40 : 40000 ≤ E := by rw [hEdef]; linarith
  have hE : E ≤ K * (a^2 * (1 - a)) := by
    have hp : 0 < a^2 * (1 - a) := by
      have : 0 < 1 - a := by linarith
      positivity
    have := (div_le_iff₀ hp).mp hadm
    rw [hbb] at this
    have e : (200 : ℚ) / (1/200) = 40000 := by norm_num
    rw [e] at this
    rw [hEdef]; exact this
  have hEt : E * t ≤ 1 - a := by
    have h1 := mul_le_mul_of_nonneg_right hE ht0.le
    have h2 : K * (a^2 * (1 - a)) * t = (1 - a) * (1 - a^2) := by
      linear_combination (1 - a) * hKt
    have h3 : 0 < (1 - a) * a^2 := mul_pos (by linarith) (by positivity)
    nlinarith
  have hK40 : 40000 ≤ (K:ℚ) := by
    have h1 : a^2 * (1 - a) ≤ 1 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hK0.le
    linarith
  have hGE : E ≤ G := by
    have h1 := mul_le_mul_of_nonneg_right hEt hG0.le
    have h2 : E * t * G = E := by rw [mul_assoc, mul_comm t G, hGt, mul_one]
    have h3 := mul_pos ha0 hG0
    rw [h2] at h1
    linarith
  have hLq : Lp a K = 1 + (K - 3) * t := by
    unfold Lp
    rw [← hGdef, hs, htdef]; ring
  have hUq : Up a K = 1 + (K - 1) * t := by
    unfold Up
    rw [← hGdef, hs, htdef]; ring
  have hwq : wp a K = 2 * t := by
    unfold wp; rw [← hGdef, htdef]; ring
  have hηq : eta a τ K = 2 * τ * t := by
    unfold eta; rw [hwq]; ring
  have hcq : cvQ a K o = o * G - b := by
    unfold cvQ; rw [mul_assoc, ← hGdef, hbb]
  have hSLq : SLQ a K o = o * K + b / 4 := by
    unfold SLQ; rw [hCb]
  have hSMq : SMQ a K o = a * (o * G - b + b / 4) := by
    unfold SMQ; rw [hcq, hCb]
  have hSHq : SHQ a = a^2 * (b / 2) := by
    unfold SHQ; rw [hbb, hCb]; ring
  have ho1q : (1:ℚ) ≤ o := by exact_mod_cast ho1
  have ho2q : (o:ℚ) ≤ 2 := by exact_mod_cast ho2
  have hcge : 7 * b + 40000 ≤ o * G - b := by
    have := mul_le_mul_of_nonneg_right ho1q hG0.le
    linarith

  exact Dev.A1.stage2 a ha0 ha1 τ hτ0 hτ1 K h o D A m hh ho1 ho2 hAD hDq hAq0 hK0 G hGdef hGval hG0 t htdef ht0 hGt hKt hs b hbdef hbpos hCb hbb E hE40 hEt hK40 hGE hLq hUq hwq hηq hcq hSLq hSMq hSHq hcge

end HZTractability
end

theorem solution : type_of% @HZTractability.chk_lemma_A_1 := @HZTractability.chk_lemma_A_1
