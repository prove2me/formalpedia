-- Prove2me | solution 1 for Normal.isNormalReal_of_simpleNormal_pow
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-02T22:36:44.489351+00:00
-- url     : https://prove2.me/submissions/c5c561c3-2ec1-4ea6-ab7d-213c89aa0965

import Mathlib
import Definitions.hex_ef.hex_41.Def_Normal_Core

namespace PillaiDigits

theorem digit_in_power_block (x : ℝ) (hx : 0 ≤ x) (b m i a : ℕ)
    (hb : 2 ≤ b) (ha : a < m) :
    (⌊x * (b : ℝ) ^ (m * i + a + 1)⌋ % (b : ℤ)).toNat =
      ((⌊x * ((b ^ m : ℕ) : ℝ) ^ (i + 1)⌋₊ % b ^ m) / b ^ (m - 1 - a)) % b := by
  let t := m - 1 - a
  let y := x * (b : ℝ) ^ (m * i + a + 1)
  have hy : 0 ≤ y := mul_nonneg hx (by positivity)
  have ht : t + (a + 1) = m := by dsimp [t]; omega
  have hbpow : (b ^ t : ℕ) ≠ 0 := pow_ne_zero _ (by omega)
  have hreal : x * ((b ^ m : ℕ) : ℝ) ^ (i + 1) = y * ((b ^ t : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, ← pow_mul, y, mul_assoc, ← pow_add]
    congr 2
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hsplit : b ^ m = b ^ t * b ^ (a + 1) := by rw [← pow_add, ht]
  have hdvd : b ∣ b ^ (a + 1) := by simp [pow_succ]
  change (⌊y⌋ % (b : ℤ)).toNat = (⌊x * ((b ^ m : ℕ) : ℝ) ^ (i + 1)⌋₊ % b ^ m / b ^ t) % b
  rw [← Int.natCast_floor_eq_floor hy, ← Int.natCast_mod, Int.toNat_natCast]
  rw [hreal, hsplit, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdvd,
      Nat.mul_cast_floor_div_cancel hbpow]

end PillaiDigits


namespace PillaiDigits

/-- Among all packed triples of radices H, B, L, fixing the middle
digit leaves exactly H * L choices. -/
theorem packed_window_card (H B L v : ℕ) (hv : v < B) (hL : 0 < L) :
    ((Finset.range (H * B * L)).filter (fun z => z / L % B = v)).card = H * L := by
  have hB : 0 < B := Nat.zero_lt_of_lt hv
  let pack := fun p : ℕ × ℕ => p.2 + L * (v + B * p.1)
  let unpack := fun z : ℕ => (z / L / B, z % L)
  have split (p : ℕ × ℕ) (hlow : p.2 < L) :
      pack p / L = v + B * p.1 := by
    simp [pack, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hlow]
  have lift (z : ℕ) (hz : z / L % B = v) : pack (unpack z) = z := by
    dsimp [pack, unpack]
    rw [← hz, Nat.mod_add_div, Nat.mod_add_div]
  have recover (p : ℕ × ℕ) (hlow : p.2 < L) : unpack (pack p) = p := by
    apply Prod.ext
    · change (pack p / L) / B = p.1
      rw [split p hlow, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hv, Nat.zero_add]
    · change (p.2 + L * (v + B * p.1)) % L = p.2
      simp [Nat.mod_eq_of_lt hlow]
  have hcard : ((Finset.range H) ×ˢ (Finset.range L)).card =
      ((Finset.range (H * B * L)).filter (fun z => z / L % B = v)).card := by
    apply Finset.card_bij (fun p _ => pack p)
    · intro p hp
      obtain ⟨hhi, hlo⟩ := Finset.mem_product.mp hp
      have hu := Finset.mem_range.mp hhi
      have hl := Finset.mem_range.mp hlo
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, ?_⟩
      · apply (Nat.div_lt_iff_lt_mul hL).mp
        rw [split p hl]
        apply (Nat.div_lt_iff_lt_mul hB).mp
        simpa [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hv] using hu
      · rw [split p hl]
        simp [Nat.mod_eq_of_lt hv]
    · intro p hp q hq heq
      have hp' := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      have hq' := Finset.mem_range.mp (Finset.mem_product.mp hq).2
      simpa [recover p hp', recover q hq'] using congrArg unpack heq
    · intro z hz
      obtain ⟨hr, hd⟩ := Finset.mem_filter.mp hz
      have hr' := (Nat.div_lt_iff_lt_mul hL).mpr (Finset.mem_range.mp hr)
      have hi := (Nat.div_lt_iff_lt_mul hB).mpr hr'
      exact ⟨unpack z, Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,
        Finset.mem_range.mpr (Nat.mod_lt _ hL)⟩, lift z hd⟩
  simpa using hcard.symm

end PillaiDigits

namespace PillaiDigits

def wordValue (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: w => wordValue b w + b ^ w.length * d

theorem wordValue_lt (b : ℕ) (hb : 0 < b) (w : List ℕ) (hw : ∀ d ∈ w, d < b) :
    wordValue b w < b ^ w.length := by
  induction w with
  | nil => simp [wordValue]
  | cons d w ih =>
    have hp : 0 < b ^ w.length := Nat.pow_pos hb
    have hl := ih (fun k hk => hw k (List.mem_cons_of_mem _ hk))
    have hd := hw d (List.mem_cons_self)
    simp only [wordValue, List.length_cons, pow_succ]
    rw [Nat.mul_comm (b ^ w.length) b]
    apply (Nat.div_lt_iff_lt_mul hp).mp
    simpa [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hl] using hd

/-- The window of r digits immediately to the left of t trailing digits equals
the big-endian code of w exactly when every digit of the window matches. -/
theorem window_eq_wordValue_iff (b : ℕ) (hb : 0 < b) (z t : ℕ) (w : List ℕ)
    (hw : ∀ d ∈ w, d < b) :
    z / b ^ t % b ^ w.length = wordValue b w ↔
      ∀ (j : ℕ) (hj : j < w.length), z / b ^ (t + (w.length - 1 - j)) % b = w[j] := by
  induction w with
  | nil => simp [wordValue, Nat.mod_one]
  | cons d w ih =>
    have htail : ∀ e ∈ w, e < b := fun e he => hw e (List.mem_cons_of_mem _ he)
    have hval := wordValue_lt b hb w htail
    have hp : 0 < b ^ w.length := Nat.pow_pos hb
    have hhead : z / b ^ t / b ^ w.length % b = z / b ^ (t + w.length) % b := by
      rw [pow_add, Nat.div_div_eq_div_mul]
    constructor
    · intro h j hj
      simp only [List.length_cons, wordValue, pow_succ] at h
      cases j with
      | zero =>
        have hh := congrArg (fun n : ℕ => n / b ^ w.length) h
        simp only [Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ hp,
          Nat.div_eq_of_lt hval, Nat.zero_add, hhead] at hh
        simpa using hh
      | succ j =>
        have hh := congrArg (fun n : ℕ => n % b ^ w.length) h
        simp only [Nat.mod_mul_right_mod, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hval] at hh
        have hj' : j < w.length := by simpa using hj
        have eqn := (ih htail).mp hh j hj'
        simpa [Nat.sub_sub, Nat.add_comm 1 j] using eqn
    · intro h
      have hd := h 0 (by simp)
      have hfirst : z / b ^ t / b ^ w.length % b = d := by simpa [hhead] using hd
      have hlast : z / b ^ t % b ^ w.length = wordValue b w := by
        apply (ih htail).mpr
        intro j hj
        have hz := h (j + 1) (by simpa using hj)
        simpa [Nat.sub_sub, Nat.add_comm 1 j] using hz
      simp only [List.length_cons, wordValue, pow_succ, Nat.mod_mul, hfirst, hlast]

end PillaiDigits

namespace PillaiDigits

/-- The number of m-digit blocks containing w at a specified internal offset,
with leading zeros allowed. -/
theorem word_at_offset_card (b m a : ℕ) (hb : 0 < b) (w : List ℕ)
    (hw : ∀ d ∈ w, d < b) (hfit : a + w.length ≤ m) :
    ((Finset.range (b ^ m)).filter (fun z => ∀ j : Fin w.length,
      z / b ^ (m - 1 - (a + j.val)) % b = w[j.val])).card = b ^ (m - w.length) := by
  let t := m - (a + w.length)
  have hparts : a + w.length + t = m := by dsimp [t]; omega
  have htotal : b ^ a * b ^ w.length * b ^ t = b ^ m := by rw [← pow_add, ← pow_add, hparts]
  have hrest : b ^ a * b ^ t = b ^ (m - w.length) := by
    rw [← pow_add]; congr 1; omega
  have hsets :
      ((Finset.range (b ^ m)).filter (fun z => ∀ j : Fin w.length,
        z / b ^ (m - 1 - (a + j.val)) % b = w[j.val])) =
      ((Finset.range (b ^ m)).filter (fun z => z / b ^ t % b ^ w.length = wordValue b w)) := by
    apply Finset.filter_congr
    intro z hz
    rw [window_eq_wordValue_iff b hb z t w hw]
    constructor
    · intro h j hj
      have e : t + (w.length - 1 - j) = m - 1 - (a + j) := by omega
      rw [e]
      exact h ⟨j, hj⟩
    · intro h j
      have hj := j.isLt
      have e : m - 1 - (a + j.val) = t + (w.length - 1 - j.val) := by omega
      rw [e]; exact h j.val hj
  rw [hsets, ← htotal, packed_window_card _ _ _ _ (wordValue_lt b hb w hw) (Nat.pow_pos hb),
    hrest]

end PillaiDigits


open Filter Finset
open scoped Topology BigOperators

namespace PillaiDigits

theorem indicator_sum_eq_card (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (∑ i ∈ range n, if P i then (1 : ℝ) else 0) = ((range n).filter P).card := by
  rw [← sum_filter]
  simp

/-- Deleting the initial sample preserves the Cesàro frequency of a bounded indicator. -/
theorem indicator_shift (P : ℕ → Prop) [DecidablePred P] (c : ℝ)
    (h : Tendsto (fun n : ℕ => (∑ i ∈ range n, if P i then (1 : ℝ) else 0) / n)
      atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, if P (i + 1) then (1 : ℝ) else 0) / n)
      atTop (𝓝 c) := by
  let f := fun n : ℕ => if P n then (1 : ℝ) else 0
  have hi : Tendsto (fun n : ℕ => f n / (n : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => div_nonneg (by dsimp [f]; split <;> norm_num) (Nat.cast_nonneg _))
      (fun n => div_le_div_of_nonneg_right (by dsimp [f]; split <;> norm_num) (Nat.cast_nonneg _))
      tendsto_one_div_atTop_nhds_zero_nat
  have h0 : Tendsto (fun n : ℕ => f 0 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := f 0)).mul
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hsum (n : ℕ) :
      (∑ i ∈ range n, f (i+1)) / n =
      (∑ i ∈ range n, f i) / n + f n / n - f 0 / n := by
    rw [← add_div, ← sub_div]
    congr 1
    apply eq_sub_of_add_eq
    rw [← sum_range_succ', sum_range_succ]
  simpa only [show c + 0 - 0 = c by simp] using
    ((h.add hi).sub h0).congr (fun n => (hsum n).symm)

/-- Add the single-value limits over S, retaining the type of the platform
hypothesis and returning a sum of real indicators. -/
theorem finite_frequency (f : ℕ → ℕ) (S : Finset ℕ) (c : ℝ)
    (h : ∀ d ∈ S, Tendsto
      (fun n : ℕ => (((range n).filter (fun i => f i = d)).card : ℝ) / n)
      atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, if f i ∈ S then (1 : ℝ) else 0) / n)
      atTop (𝓝 (S.card * c)) := by
  have hsum := tendsto_finsetSum S h
  have heq (n : ℕ) :
      (∑ d ∈ S, (((range n).filter (fun i => f i = d)).card : ℝ) / n) =
      (∑ i ∈ range n, if f i ∈ S then (1 : ℝ) else 0) / n := by
    rw [← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, indicator_sum_eq_card]
  simpa using hsum.congr heq

/-- Combine finite-fiber summation with the exponent-zero to fractional-digit shift. -/
theorem shifted_finite_frequency (f : ℕ → ℕ) (S : Finset ℕ) (c : ℝ)
    (h : ∀ d ∈ S, Tendsto
      (fun n : ℕ => (((range n).filter (fun i => f i = d)).card : ℝ) / n)
      atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, if f (i + 1) ∈ S then (1 : ℝ) else 0) / n)
      atTop (𝓝 (S.card * c)) :=
  indicator_shift (fun i => f i ∈ S) _ (finite_frequency f S c h)

end PillaiDigits


/- Three basic subsequence and summation lemmas adapted from Prove2Me submission ac39e181-fb51-4a1f-9a94-83c22fc6799e (Normal.ae_isNormalReal), under Apache-2.0. -/
open Filter Topology
namespace PillaiBounds
private lemma abs_sub_le_of_step (f : ℕ → ℝ) (hstep : ∀ N, |f (N + 1) - f N| ≤ 1) (a : ℕ) :
    ∀ t : ℕ, |f (a + t) - f a| ≤ t := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    calc |f (a + (t + 1)) - f a| = |(f (a + t + 1) - f (a + t)) + (f (a + t) - f a)| := by
          rw [← add_assoc]; congr 1; ring
      _ ≤ |f (a + t + 1) - f (a + t)| + |f (a + t) - f a| := abs_add_le _ _
      _ ≤ 1 + t := add_le_add (hstep _) ih
      _ = ((t + 1 : ℕ) : ℝ) := by push_cast; ring

private lemma tendsto_of_subseq (k : ℕ) (hk : 0 < k) (f : ℕ → ℝ) (c : ℝ)
    (hstep : ∀ N, |f (N + 1) - f N| ≤ 1)
    (h : Tendsto (fun M : ℕ => f (k * M) / ((k * M : ℕ) : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => f N / N) atTop (𝓝 c) := by
  have hdiv : Tendsto (fun N : ℕ => N / k) atTop atTop := Nat.tendsto_div_const_atTop hk.ne'
  have h1 : Tendsto (fun N : ℕ => f (k * (N / k)) / ((k * (N / k) : ℕ) : ℝ)) atTop (𝓝 c) :=
    h.comp hdiv
  have hzero : Tendsto (fun N : ℕ => (k : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (k:ℝ)
  have h2 : Tendsto (fun N : ℕ => ((k * (N / k) : ℕ) : ℝ) / N) atTop (𝓝 1) := by
    have hz : Tendsto (fun N : ℕ => ((N % k : ℕ) : ℝ) / N) atTop (𝓝 0) := by
      refine squeeze_zero (fun N => by positivity) (fun N => ?_) hzero
      exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.mod_lt N hk).le) (Nat.cast_nonneg _)
    have h1' : Tendsto (fun N : ℕ => 1 - ((N % k : ℕ) : ℝ) / N) atTop (𝓝 1) := by
      simpa using hz.const_sub 1
    refine h1'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hdm : ((k * (N / k) : ℕ) : ℝ) + ((N % k : ℕ) : ℝ) = N := by
      exact_mod_cast Nat.div_add_mod N k
    field_simp
    linarith
  have h3 : Tendsto (fun N : ℕ => (f N - f (k * (N / k))) / N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) hzero
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have := abs_sub_le_of_step f hstep (k * (N / k)) (N % k)
    rw [Nat.div_add_mod] at this
    exact this.trans (by exact_mod_cast (Nat.mod_lt N hk).le)
  have := (h1.mul h2).add h3
  rw [mul_one, add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop k] with N hN
  have hq : 0 < k * (N / k) := Nat.mul_pos hk (Nat.div_pos hN hk)
  have hq' : ((k * (N / k) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  field_simp
  ring

private lemma sum_range_mul_eq (g : ℕ → ℝ) (k M : ℕ) :
    ∑ i ∈ Finset.range (k * M), g i =
      ∑ r ∈ Finset.range k, ∑ j ∈ Finset.range M, g (k * j + r) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]

private noncomputable def avg (f : ℕ → ℝ) (N : ℕ) : ℝ := (∑ n ∈ Finset.range N, f n) / N

private theorem residue_means (m : ℕ) (hm : 0 < m) (f p : ℕ → ℝ)
    (hf : ∀ i, |f i| ≤ 1)
    (h : ∀ a < m, Tendsto (avg (fun i => f (m * i + a))) atTop (𝓝 (p a))) :
    Tendsto (avg f) atTop (𝓝 ((∑ a ∈ Finset.range m, p a) / m)) := by
  apply tendsto_of_subseq m hm
  · intro N
    simpa only [Finset.sum_range_succ, add_sub_cancel_left] using hf N
  · have ht := tendsto_finsetSum (Finset.range m)
        (fun a ha => h a (Finset.mem_range.mp ha))
    refine (ht.div_const (m : ℝ)).congr ?_
    intro N
    simp only [avg, sum_range_mul_eq, Nat.cast_mul, div_eq_mul_inv, ← Finset.sum_mul]
    ring

private def cut (L r : ℕ) (e : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n % (L + r) < L then f n else e

private theorem cut_limit (L r : ℕ) (hL : 0 < L) (e c : ℝ) (he : |e| ≤ 1)
    (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (h : ∀ a < L, Tendsto (avg (fun i => f ((L+r)*i+a))) atTop (𝓝 c)) :
    Tendsto (avg (cut L r e f)) atTop (𝓝 (((L : ℝ)*c + (r : ℝ)*e) / (L+r))) := by
  let p : ℕ → ℝ := fun a => if a < L then c else e
  have hm : 0 < L+r := by omega
  have hmod (i a : ℕ) (ha : a < L+r) : ((L+r)*i+a) % (L+r) = a := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt ha]
  have hcut : ∀ i, |cut L r e f i| ≤ 1 := by
    intro i
    unfold cut
    split <;> first | apply hf | exact he
  have hh (a : ℕ) (ha : a < L+r) :
      Tendsto (avg (fun i => cut L r e f ((L+r)*i+a))) atTop (𝓝 (p a)) := by
    by_cases hgood : a < L
    · simpa [p, cut, hmod _ a ha, hgood] using h a hgood
    · have hh' : Tendsto (avg (fun _ => e)) atTop (𝓝 e) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        simp [avg, hn', mul_comm]
      simpa [p, cut, hmod _ a ha, hgood] using hh'
  have hsum : ∑ a ∈ Finset.range (L+r), p a = (L : ℝ)*c + (r : ℝ)*e := by
    rw [Finset.sum_range_add]
    have h₁ : ∑ a ∈ Finset.range L, p a = ∑ _a ∈ Finset.range L, c :=
      Finset.sum_congr rfl (fun a ha => if_pos (Finset.mem_range.mp ha))
    have h₂ : ∑ a ∈ Finset.range r, p (L+a) = ∑ _a ∈ Finset.range r, e :=
      Finset.sum_congr rfl (fun a _ => if_neg (by omega))
    simp [h₁, h₂]
  simpa only [hsum, Nat.cast_add] using residue_means (L+r) hm _ p hcut hh

theorem mean_from_interiors (r : ℕ) (f : ℕ → ℝ) (c : ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (h : ∀ L > 0, ∀ a < L, Tendsto
      (fun N : ℕ => (∑ i ∈ Finset.range N, f ((L+r)*i+a)) / N) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, f i) / N) atTop (𝓝 c) := by
  have habs (i : ℕ) : |f i| ≤ 1 := by rw [abs_of_nonneg (hf i).1]; exact (hf i).2
  have bounds (L N : ℕ) : avg (cut L r 0 f) N ≤ avg f N ∧ avg f N ≤ avg (cut L r 1 f) N := by
    constructor <;> apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N) <;>
      apply Finset.sum_le_sum <;> intro i hi <;> unfold cut <;> split <;>
      first | exact le_rfl | exact (hf i).1 | exact (hf i).2
  apply tendsto_order.2
  constructor
  · intro t ht
    obtain ⟨L, hL⟩ := exists_nat_gt ((r : ℝ) / (c-t) + 1)
    have hd : 0 < c-t := by linarith
    have hL' : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith [div_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) hd.le])
    have hLt : (r : ℝ) / (c-t) < L := by linarith
    have hh := (div_lt_iff₀ hd).mp hLt
    have hp : 0 < (L : ℝ) + r := by positivity
    have hlim : t < ((L : ℝ)*c + (r : ℝ)*0)/(L+r) := by
      apply (lt_div_iff₀ hp).2
      nlinarith [mul_nonneg (Nat.cast_nonneg r : 0 ≤ (r : ℝ)) (show 0 ≤ 1-t by linarith [hc.2])]
    filter_upwards [(cut_limit L r hL' 0 c (by norm_num) f habs (h L hL')).eventually_const_lt hlim] with N hN
    exact hN.trans_le (bounds L N).1
  · intro t ht
    obtain ⟨L, hL⟩ := exists_nat_gt ((r : ℝ) / (t-c) + 1)
    have hd : 0 < t-c := by linarith
    have hL' : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith [div_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) hd.le])
    have hLt : (r : ℝ) / (t-c) < L := by linarith
    have hh := (div_lt_iff₀ hd).mp hLt
    have hp : 0 < (L : ℝ) + r := by positivity
    have hlim : ((L : ℝ)*c + (r : ℝ)*1)/(L+r) < t := by
      apply (div_lt_iff₀ hp).2
      nlinarith [mul_nonneg (Nat.cast_nonneg r : 0 ≤ (r : ℝ)) (show 0 ≤ t by linarith [hc.1])]
    filter_upwards [(cut_limit L r hL' 1 c (by norm_num) f habs (h L hL')).eventually_lt_const hlim] with N hN
    exact (bounds L N).2.trans_lt hN

end PillaiBounds

open Normal Filter Topology

theorem solution (x : ℝ) (hx : 0 ≤ x) (b : ℕ) (hb : 2 ≤ b)
    (h : ∀ (k d : ℕ), d < b ^ (k + 1) →
      Filter.Tendsto (fun n : ℕ =>
        ((Finset.range n).filter (fun j =>
          Nat.floor (x * ((b ^ (k + 1) : ℕ) : ℝ) ^ j) % (b ^ (k + 1)) = d)).card / (n : ℝ))
        Filter.atTop (nhds (1 / ((b ^ (k + 1) : ℕ) : ℝ)))) :
    IsNormalReal b x := by
  classical
  intro w hw
  let P (i : ℕ) := ∀ j : Fin w.length, digit b x (i + j) = w.get j
  let f (i : ℕ) : ℝ := if P i then 1 else 0
  have hcount (N : ℕ) : (count (digit b x) w N : ℝ) = ∑ i ∈ Finset.range N, f i := by
    simp [count, f, P, Finset.sum_boole]
  simp_rw [hcount]
  have hb0 : 0 < b := by omega
  have hbr : 1 ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  apply PillaiBounds.mean_from_interiors w.length f
  · intro i
    dsimp [f]
    split <;> norm_num
  · exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hbr)⟩
  intro L hL a ha
  let m := L + w.length
  have hm : 0 < m := by dsimp [m]; omega
  have hpred : m - 1 + 1 = m := by omega
  have hfit : a + w.length ≤ m := by dsimp [m]; omega
  let D (i : ℕ) := ⌊x * ((b ^ m : ℕ) : ℝ) ^ i⌋₊ % b ^ m
  let U := (Finset.range (b ^ m)).filter (fun z => ∀ j : Fin w.length,
    z / b ^ (m - 1 - (a + j.val)) % b = w[j.val])
  have hU : U.card = b ^ (m - w.length) :=
    PillaiDigits.word_at_offset_card b m a hb0 w hw hfit
  have h3 (d : ℕ) (hd : d ∈ U) : Tendsto (fun n : ℕ =>
       (((Finset.range n).filter (fun i => D i = d)).card : ℝ) / n) atTop
       (𝓝 (1 / ((b ^ m : ℕ) : ℝ))) := by
    have hdb := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
    simpa only [hpred, D] using h (m-1) d (by simpa only [hpred] using hdb)
  have hmean := PillaiDigits.shifted_finite_frequency D U _ h3
  have hval : (U.card : ℝ) * (1 / ((b ^ m : ℕ) : ℝ)) = ((b : ℝ) ^ w.length)⁻¹ := by
    rw [hU]
    simp only [m, Nat.add_sub_cancel, Nat.cast_pow, pow_add]
    field_simp
    push_cast
    rfl
  rw [hval] at hmean
  have hmatch (i : ℕ) : P (m*i+a) ↔ D (i+1) ∈ U := by
    have hlt : D (i+1) < b^m := Nat.mod_lt _ (Nat.pow_pos hb0)
    simp only [U, Finset.mem_filter, Finset.mem_range, hlt, true_and]
    change (∀ j : Fin w.length, digit b x (m*i+a+j.val) = w.get j) ↔ _
    apply forall_congr'
    intro j
    have hj : a+j.val < m := by have := j.isLt; omega
    rw [Nat.add_assoc]
    simpa only [digit, D, PillaiDigits.digit_in_power_block x hx b m i (a+j.val) hb hj,
      List.get_eq_getElem]
  refine hmean.congr ?_
  intro N
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (if D (i+1) ∈ U then (1:ℝ) else 0) = (if P (m*i+a) then 1 else 0)
  simp only [hmatch i]
