-- Prove2me | solution 1 for OnlineRealSampling.Exact.proposition_5_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:22:49.4686+00:00
-- url     : https://prove2.me/submissions/9937c927-9b35-44da-9d33-9ce726e490b3

import Mathlib
import Definitions.hex_d5.hex_23.Def_OnlineRealSampling_Exact_Algorithms
import Theorems.hex_61.hex_ec.Thm_OnlineRealSampling_Exact_proposition_3_2
import Theorems.hex_d4.hex_f5.Thm_OnlineRealSampling_Exact_proposition_5_2
import Theorems.hex_fa.hex_eb.Thm_OnlineRealSampling_Exact_proposition_5_3
import Theorems.hex_e7.hex_b2.Thm_OnlineRealSampling_Exact_proposition_5_5
import Theorems.hex_89.hex_e5.Thm_OnlineRealSampling_Exact_Aux_sample_law
import Theorems.hex_df.hex_a5.Thm_OnlineRealSampling_Exact_Aux_sample_local
import Theorems.hex_3e.hex_5e.Thm_OnlineRealSampling_Exact_Aux_coin_stopping_indep
open MeasureTheory
open scoped ENNReal
namespace OnlineRealSampling.Exact
namespace F16
section MachineGen
variable {σ : Type} (A : Machine σ) (O : OracleAccess) (w : ℕ) (ω : ℕ → Bool) (s : σ)
lemma iter_succ (n : ℕ) : A.iter O w ω s (n + 1) = A.advance O w ω (A.iter O w ω s n) :=
  Function.iterate_succ_apply' _ _ _
lemma iter_zero : A.iter O w ω s 0 = Config.init A s := rfl
open Classical in
lemma run_some {c : Config σ} (h : A.run O w ω s = some c) :
    ∃ N, A.iter O w ω s N = c ∧ A.HaltsBy O w ω s N ∧ ∀ n < N, ¬ A.HaltsBy O w ω s n := by
  unfold Machine.run at h
  split_ifs at h with h0
  · cases h
    exact ⟨Nat.find h0, rfl, Nat.find_spec h0, fun n hn => Nat.find_min h0 hn⟩
open Classical in
lemma run_of {N : ℕ} (hN : A.HaltsBy O w ω s N) (hlt : ∀ n < N, ¬ A.HaltsBy O w ω s n) :
    A.run O w ω s = some (A.iter O w ω s N) := by
  have h0 : A.Halts O w ω s := ⟨N, hN⟩
  unfold Machine.run
  rw [dif_pos h0]
  have key : Nat.find h0 = N := (Nat.find_eq_iff h0).2 ⟨hN, hlt⟩
  simp only [key]
lemma halts_of_run {c : Config σ} (h : A.run O w ω s = some c) :
    (A.step c.st).isHalt = true := by
  obtain ⟨N, rfl, hN, -⟩ := run_some A O w ω s h
  exact hN
variable {A O w ω}
lemma advance_halt {c : Config σ} (h : A.step c.st = .halt) : A.advance O w ω c = c := by
  unfold Machine.advance; rw [h]
lemma advance_compute {c : Config σ} {nx : Charged σ} (h : A.step c.st = .compute nx) :
    A.advance O w ω c = c.apply A nx 0 0 0 := by
  unfold Machine.advance; rw [h]
lemma advance_coin {c : Config σ} {nx : Bool → Charged σ} (h : A.step c.st = .coin nx) :
    A.advance O w ω c = c.apply A (nx (ω c.pos)) 1 1 0 := by
  unfold Machine.advance; rw [h]
lemma advance_coins {c : Config σ} {m : ℕ} {nx : ℕ → Charged σ} (h : A.step c.st = .coins m nx) :
    A.advance O w ω c = c.apply A (nx (bitsValue ω c.pos m)) m (m / w + 1) 0 := by
  unfold Machine.advance; rw [h]
lemma advance_query {c : Config σ} {x k : ℕ} {nx : ℤ → Charged σ}
    (h : A.step c.st = .query x k nx) :
    A.advance O w ω c = c.apply A (nx (O.φ x k)) 0 (O.cost x k + 1) 1 := by
  unfold Machine.advance; rw [h]
end MachineGen
lemma ch_bind_val {α β : Type} (x : Charged α) (f : α → Charged β) :
    (x >>= f).val = (f x.val).val := rfl
lemma ch_bind_led {α β : Type} (x : Charged α) (f : α → Charged β) :
    (x >>= f).led = x.led.add (f x.val).led := rfl
lemma ch_pure_val {α : Type} (a : α) : (pure a : Charged α).val = a := rfl
lemma ch_pure_led {α : Type} (a : α) : (pure a : Charged α).led = Ledger.zero := rfl
def gB (w B : ℕ) : ℕ := (B / w + 2) ^ 2
lemma gB_mono (w : ℕ) {B B' : ℕ} (h : B ≤ B') : gB w B ≤ gB w B' := by
  unfold gB
  have : B / w ≤ B' / w := Nat.div_le_div_right h
  exact Nat.pow_le_pow_left (by omega) 2
structure GC (w k B : ℕ) {α : Type} (x : Charged α) : Prop where
  ops : x.led.ops ≤ k
  time : x.led.time ≤ k * gB w B
variable {w : ℕ}
lemma gc_bind {α β : Type} {k1 k2 B : ℕ} {x : Charged α} {f : α → Charged β}
    (hx : GC w k1 B x) (hf : GC w k2 B (f x.val)) : GC w (k1 + k2) B (x >>= f) := by
  constructor
  · show x.led.ops + (f x.val).led.ops ≤ _
    have := hx.ops; have := hf.ops; omega
  · show x.led.time + (f x.val).led.time ≤ _
    have := hx.time; have := hf.time; rw [Nat.add_mul]; omega
lemma gc_bind1 {α β : Type} {k B : ℕ} {x : Charged α} {f : α → Charged β}
    (hx : GC w 1 B x) (hf : GC w k B (f x.val)) : GC w (k + 1) B (x >>= f) := by
  have := gc_bind hx hf; rwa [Nat.add_comm] at this
lemma gc_pure {α : Type} {k B : ℕ} (a : α) : GC w k B (pure a : Charged α) :=
  ⟨Nat.zero_le _, Nat.zero_le _⟩
lemma gc_ite {α : Type} {k B : ℕ} {c : Prop} [Decidable c] {x y : Charged α}
    (hx : GC w k B x) (hy : GC w k B y) : GC w k B (if c then x else y) := by
  split_ifs; exacts [hx, hy]
lemma gc_mono {α : Type} {k k' B B' : ℕ} {x : Charged α} (hk : k ≤ k') (hB : B ≤ B')
    (h : GC w k B x) : GC w k' B' x := by
  constructor
  · exact le_trans h.ops hk
  · exact le_trans h.time (Nat.mul_le_mul hk (gB_mono w hB))
lemma limbs_le {z : ℤ} {B : ℕ} (h : bitLen z ≤ B) : limbs w z ≤ B / w + 1 := by
  unfold limbs; have := Nat.div_le_div_right (c := w) h; omega
lemma gc_bigOp {α : Type} {B : ℕ} (v : α) (bits : List ℕ) (cost : ℕ) (h : cost ≤ gB w B) :
    GC w 1 B (bigOp v bits cost) := ⟨le_rfl, by simpa [bigOp] using h⟩
lemma lin_le_gB {a b B : ℕ} (ha : a ≤ B / w + 1) (hb : b ≤ B / w + 1) : a + b ≤ gB w B := by
  unfold gB; nlinarith
lemma mul_le_gB {a b B : ℕ} (ha : a ≤ B / w + 1) (hb : b ≤ B / w + 1) :
    a * b + a + b ≤ gB w B := by
  unfold gB; nlinarith
lemma one_le_gB {a B : ℕ} (ha : a ≤ B / w + 1) : a + 1 ≤ gB w B := by
  unfold gB; nlinarith
lemma gc_addZ {B : ℕ} {a b : ℤ} (ha : bitLen a ≤ B) (hb : bitLen b ≤ B) :
    GC w 1 B (addZ w a b) := gc_bigOp _ _ _ (lin_le_gB (limbs_le ha) (limbs_le hb))
lemma gc_subZ {B : ℕ} {a b : ℤ} (ha : bitLen a ≤ B) (hb : bitLen b ≤ B) :
    GC w 1 B (subZ w a b) := gc_bigOp _ _ _ (lin_le_gB (limbs_le ha) (limbs_le hb))
lemma gc_leZ {B : ℕ} {a b : ℤ} (ha : bitLen a ≤ B) (hb : bitLen b ≤ B) :
    GC w 1 B (leZ w a b) := gc_bigOp _ _ _ (lin_le_gB (limbs_le ha) (limbs_le hb))
lemma gc_ltZ {B : ℕ} {a b : ℤ} (ha : bitLen a ≤ B) (hb : bitLen b ≤ B) :
    GC w 1 B (ltZ w a b) := gc_bigOp _ _ _ (lin_le_gB (limbs_le ha) (limbs_le hb))
lemma gc_mulZ {B : ℕ} {a b : ℤ} (ha : bitLen a ≤ B) (hb : bitLen b ≤ B) :
    GC w 1 B (mulZ w a b) := gc_bigOp _ _ _ (mul_le_gB (limbs_le ha) (limbs_le hb))
lemma gc_fdivZ {B : ℕ} {a b : ℤ} (ha : bitLen a ≤ B) (hb : bitLen b ≤ B) :
    GC w 1 B (fdivZ w a b) := gc_bigOp _ _ _ (mul_le_gB (limbs_le ha) (limbs_le hb))
lemma gc_cdivZ {B : ℕ} {a b : ℤ} (ha : bitLen a ≤ B) (hb : bitLen b ≤ B) :
    GC w 1 B (cdivZ w a b) := gc_bigOp _ _ _ (mul_le_gB (limbs_le ha) (limbs_le hb))
lemma gc_pow2 {B k : ℕ} (h : bitLen ((2 : ℤ) ^ k) ≤ B) : GC w 1 B (pow2 w k) :=
  gc_bigOp _ _ _ (one_le_gB (limbs_le h))
lemma gc_shlZ {B k : ℕ} {a : ℤ} (h : bitLen (a * 2 ^ k) ≤ B) : GC w 1 B (shlZ w a k) :=
  gc_bigOp _ _ _ (one_le_gB (limbs_le h))
lemma gc_shrZ {B k : ℕ} {a : ℤ} (h : bitLen (Int.fdiv a (2 ^ k)) ≤ B) :
    GC w 1 B (shrZ w a k) :=
  gc_bigOp _ _ _ (one_le_gB (limbs_le h))
lemma gc_bitLengthZ {B : ℕ} (a : ℤ) : GC w 1 B (bitLengthZ a) :=
  gc_bigOp _ _ _ (Nat.one_le_iff_ne_zero.2 (by unfold gB; positivity))
lemma bitLen_le_iff {z : ℤ} {k : ℕ} : bitLen z ≤ k ↔ z.natAbs < 2 ^ k := Nat.size_le
lemma natAbs_lt_bitLen (z : ℤ) : z.natAbs < 2 ^ bitLen z := Nat.lt_size_self _
lemma bitLen_natCast (n : ℕ) : bitLen (n : ℤ) = Nat.size n := by simp [bitLen]
lemma bitLen_mono {a b : ℤ} (h : a.natAbs ≤ b.natAbs) : bitLen a ≤ bitLen b :=
  Nat.size_le_size h
lemma bitLen_mul_le (a b : ℤ) : bitLen (a * b) ≤ bitLen a + bitLen b := by
  rw [bitLen_le_iff, Int.natAbs_mul, pow_add]
  have h1 := natAbs_lt_bitLen a; have h2 := natAbs_lt_bitLen b
  exact Nat.mul_lt_mul'' h1 h2
lemma bitLen_add_le (a b : ℤ) : bitLen (a + b) ≤ max (bitLen a) (bitLen b) + 1 := by
  rw [bitLen_le_iff, pow_succ]
  have h1 := natAbs_lt_bitLen a; have h2 := natAbs_lt_bitLen b
  have h3 := Int.natAbs_add_le a b
  have e1 : 2 ^ bitLen a ≤ 2 ^ max (bitLen a) (bitLen b) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have e2 : 2 ^ bitLen b ≤ 2 ^ max (bitLen a) (bitLen b) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  omega
lemma bitLen_sub_le (a b : ℤ) : bitLen (a - b) ≤ max (bitLen a) (bitLen b) + 1 := by
  have := bitLen_add_le a (-b)
  have hb : bitLen (-b) = bitLen b := by simp [bitLen]
  rw [sub_eq_add_neg]; rwa [hb] at this
lemma bitLen_pow2 (k : ℕ) : bitLen ((2 : ℤ) ^ k) = k + 1 := by
  simp [bitLen, Int.natAbs_pow, Nat.size_pow]
lemma bitLen_mul_pow2 (a : ℤ) (k : ℕ) : bitLen (a * 2 ^ k) ≤ bitLen a + k := by
  have := bitLen_mul_le a (2 ^ k); rw [bitLen_pow2] at this
  by_cases ha : a = 0
  · subst ha; simp [bitLen]
  · have h1 := natAbs_lt_bitLen a
    rw [bitLen_le_iff, Int.natAbs_mul, Int.natAbs_pow]
    norm_num
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)
lemma natAbs_fdiv_le (a b : ℤ) (hb : 0 < b) : (Int.fdiv a b).natAbs ≤ a.natAbs := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ hb.le]
  rcases le_or_gt 0 a with ha | ha
  · have h1 : 0 ≤ a / b := Int.ediv_nonneg ha hb.le
    have h2 : a / b ≤ a := Int.ediv_le_self b ha
    omega
  · have h1 : a / b < 0 := Int.ediv_neg_of_neg_of_pos ha hb
    have h2 : a ≤ a / b := by
      have := Int.ediv_mul_le a hb.ne'
      have h3 : (a / b) * b ≤ a / b := by nlinarith
      rcases lt_or_ge (a / b) a with h4 | h4
      · nlinarith [Int.lt_ediv_add_one_mul_self a hb]
      · exact h4
    omega
lemma bitLen_fdiv_le (a b : ℤ) (hb : 0 < b) : bitLen (Int.fdiv a b) ≤ bitLen a :=
  bitLen_mono (natAbs_fdiv_le a b hb)
lemma bitLen_cdiv_le (a b : ℤ) (hb : 0 < b) : bitLen (-(Int.fdiv (-a) b)) ≤ bitLen a := by
  have := bitLen_fdiv_le (-a) b hb
  simpa [bitLen] using this
lemma bitLen_lt_of_lt {z : ℤ} {k : ℕ} (h0 : 0 ≤ z) (h : z < 2 ^ k) : bitLen z ≤ k := by
  rw [bitLen_le_iff]
  have h' : z < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast h
  omega
lemma bitLen_le_size {z : ℤ} {N : ℕ} (h : z.natAbs ≤ N) : bitLen z ≤ Nat.size N := Nat.size_le_size h
lemma cdf_nonneg {F : ℕ → ℝ} (hF : IsCDF F) (x : ℕ) : 0 ≤ F x :=
  le_trans hF.nonneg_zero (hF.mono (Nat.zero_le x))
lemma cdf_le_one {F : ℕ → ℝ} (hF : IsCDF F) (x : ℕ) : F x ≤ 1 :=
  hF.mono.ge_of_tendsto hF.tendsto_one x
lemma phi_bounds {O : CDFOracle} (hO : O.Valid) (x k : ℕ) : 0 ≤ O.φ x k ∧ O.φ x k ≤ 2 ^ k := by
  have h := hO.approx_err x k
  have h0 := cdf_nonneg hO.cdf x; have h1 := cdf_le_one hO.cdf x
  unfold CDFOracle.approx at h
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  rw [abs_lt] at h
  obtain ⟨ha, hb⟩ := h
  have e1 : (-1 : ℝ) < (O.φ x k : ℝ) := by
    have h3 : (-1 : ℝ) / 2 ^ k < (O.φ x k : ℝ) / 2 ^ k := by rw [neg_div]; linarith
    exact (div_lt_div_iff_of_pos_right hk).1 h3
  have e2 : (O.φ x k : ℝ) < 2 ^ k + 1 := by
    have h3 : (O.φ x k : ℝ) / 2 ^ k < (2 ^ k + 1) / 2 ^ k := by
      rw [add_div, div_self hk.ne']; linarith
    exact (div_lt_div_iff_of_pos_right hk).1 h3
  constructor
  · have : (-1 : ℤ) < O.φ x k := by exact_mod_cast e1
    omega
  · have : O.φ x k < (2 : ℤ) ^ k + 1 := by exact_mod_cast e2
    omega
lemma pmf_le_one {F : ℕ → ℝ} (hF : IsCDF F) (x : ℕ) : pmf F x ≤ 1 := by
  unfold pmf cdfPrev
  have := cdf_le_one hF x
  split_ifs
  · linarith
  · have := cdf_nonneg hF (x - 1); linarith
end F16
end OnlineRealSampling.Exact
namespace OnlineRealSampling.Exact
namespace F16
variable {w : ℕ}
@[simp] lemma pow2_val (k : ℕ) : (pow2 w k).val = 2 ^ k := rfl
@[simp] lemma addZ_val (a b : ℤ) : (addZ w a b).val = a + b := rfl
@[simp] lemma subZ_val (a b : ℤ) : (subZ w a b).val = a - b := rfl
@[simp] lemma mulZ_val (a b : ℤ) : (mulZ w a b).val = a * b := rfl
@[simp] lemma fdivZ_val (a b : ℤ) : (fdivZ w a b).val = Int.fdiv a b := rfl
@[simp] lemma cdivZ_val (a b : ℤ) : (cdivZ w a b).val = -(Int.fdiv (-a) b) := rfl
@[simp] lemma leZ_val (a b : ℤ) : (leZ w a b).val = decide (a ≤ b) := rfl
@[simp] lemma ltZ_val (a b : ℤ) : (ltZ w a b).val = decide (a < b) := rfl
@[simp] lemma shlZ_val (a : ℤ) (k : ℕ) : (shlZ w a k).val = a * 2 ^ k := rfl
@[simp] lemma shrZ_val (a : ℤ) (k : ℕ) : (shrZ w a k).val = Int.fdiv a (2 ^ k) := rfl
@[simp] lemma bitLengthZ_val (a : ℤ) : (bitLengthZ a).val = bitLen a := rfl
lemma bl_mul {a b : ℤ} {A B : ℕ} (ha : bitLen a ≤ A) (hb : bitLen b ≤ B) :
    bitLen (a * b) ≤ A + B := le_trans (bitLen_mul_le a b) (by omega)
lemma bl_add {a b : ℤ} {A B : ℕ} (ha : bitLen a ≤ A) (hb : bitLen b ≤ B) :
    bitLen (a + b) ≤ A + B + 1 := le_trans (bitLen_add_le a b) (by omega)
lemma bl_sub {a b : ℤ} {A B : ℕ} (ha : bitLen a ≤ A) (hb : bitLen b ≤ B) :
    bitLen (a - b) ≤ A + B + 1 := le_trans (bitLen_sub_le a b) (by omega)
lemma bl_pow2 (k : ℕ) : bitLen ((2 : ℤ) ^ k) ≤ k + 1 := (bitLen_pow2 k).le
lemma bl_one : bitLen (1 : ℤ) ≤ 1 := by decide
lemma bl_two : bitLen (2 : ℤ) ≤ 2 := by decide
lemma bl_four : bitLen (4 : ℤ) ≤ 3 := by decide
lemma bl_zero : bitLen (0 : ℤ) ≤ 0 := by decide
lemma bl_fdiv {a : ℤ} {k A : ℕ} (ha : bitLen a ≤ A) : bitLen (Int.fdiv a (2 ^ k)) ≤ A :=
  le_trans (bitLen_fdiv_le a _ (by positivity)) ha
lemma bl_cdiv {a b : ℤ} {A : ℕ} (hb : 0 < b) (ha : bitLen a ≤ A) :
    bitLen (-(Int.fdiv (-a) b)) ≤ A :=
  le_trans (bitLen_cdiv_le a b hb) ha
lemma bl_cdiv2 {a : ℤ} {k A : ℕ} (ha : bitLen a ≤ A) :
    bitLen (-(Int.fdiv (-a) (2 ^ k))) ≤ A := bl_cdiv (by positivity) ha
lemma blc_lemma {e : ℤ} {A B : ℕ} (h1 : bitLen e ≤ A) (h2 : A ≤ B) : bitLen e ≤ B :=
  le_trans h1 h2
lemma approxDiv_val (a b : ℤ) (k : ℕ) : (approxDivision w a b k).val =
    if bitLen b ≤ k + 1 then (a, b)
    else (Int.fdiv a (2 ^ (bitLen b - (k + 1))), Int.fdiv b (2 ^ (bitLen b - (k + 1)))) := by
  unfold approxDivision
  rw [ch_bind_val]
  by_cases h : bitLen b ≤ k + 1
  · have h' : (bitLengthZ b).val ≤ k + 1 := h
    simp only [h', h, ↓reduceIte]; rfl
  · have h' : ¬ (bitLengthZ b).val ≤ k + 1 := h
    simp only [h', h, ↓reduceIte]; rfl
lemma approxDiv_props (a b : ℕ) (k B : ℕ) (hab : a ≤ b) (hb : 0 < b) (hB : k + 1 ≤ B) :
    GC w 3 B (approxDivision w a b k) ∧ 0 ≤ (approxDivision w a b k).val.1 ∧
      (approxDivision w a b k).val.1 ≤ (approxDivision w a b k).val.2 ∧
      0 < (approxDivision w a b k).val.2 ∧ (approxDivision w a b k).val.2 < 2 ^ (k + 1) := by
  have hbl : (b : ℤ) < 2 ^ bitLen (b : ℤ) := by
    have := natAbs_lt_bitLen (b : ℤ); simp only [Int.natAbs_natCast] at this; exact_mod_cast this
  have hbl2 : 2 ^ (bitLen (b : ℤ) - 1) ≤ (b : ℤ) := by
    rw [bitLen_natCast]
    have := Nat.lt_size.1 (show Nat.size b - 1 < Nat.size b from
      Nat.sub_lt (Nat.size_pos.2 hb) one_pos)
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · unfold approxDivision
    refine gc_bind1 (k := 2) (gc_bitLengthZ _) ?_
    refine gc_ite (gc_pure _) ?_
    refine gc_bind1 (k := 1) (gc_shrZ ?_) (gc_bind1 (k := 0) (gc_shrZ ?_) (gc_pure _))
    · simp only [bitLengthZ_val]
      rw [bitLen_le_iff]
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]
      have h0 : (0 : ℤ) ≤ b / 2 ^ (bitLen (b:ℤ) - (k + 1)) := Int.ediv_nonneg (by omega) (by positivity)
      have h1 : (b : ℤ) / 2 ^ (bitLen (b:ℤ) - (k + 1)) < 2 ^ B := by
        rw [Int.ediv_lt_iff_lt_mul (by positivity), ← pow_add]
        refine lt_of_lt_of_le hbl (pow_le_pow_right₀ (by norm_num) (by omega))
      have : ((b : ℤ) / 2 ^ (bitLen (b:ℤ) - (k + 1))).natAbs < 2 ^ B := by
        have h2 : ((2 : ℤ) ^ B) = ((2 ^ B : ℕ) : ℤ) := by push_cast; rfl
        omega
      exact this
    · simp only [bitLengthZ_val]
      rw [bitLen_le_iff]
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]
      have h0 : (0 : ℤ) ≤ a / 2 ^ (bitLen (b:ℤ) - (k + 1)) := Int.ediv_nonneg (by omega) (by positivity)
      have h1 : (a : ℤ) / 2 ^ (bitLen (b:ℤ) - (k + 1)) < 2 ^ B := by
        rw [Int.ediv_lt_iff_lt_mul (by positivity), ← pow_add]
        refine lt_of_le_of_lt (by exact_mod_cast hab) (lt_of_lt_of_le hbl (pow_le_pow_right₀ (by norm_num) (by omega)))
      have h2 : ((2 : ℤ) ^ B) = ((2 ^ B : ℕ) : ℤ) := by push_cast; rfl
      omega
  · rw [approxDiv_val]
    by_cases h : bitLen (b : ℤ) ≤ k + 1
    · rw [if_pos h]; dsimp only
      refine ⟨by positivity, by exact_mod_cast hab, by exact_mod_cast hb, ?_⟩
      exact lt_of_lt_of_le hbl (pow_le_pow_right₀ (by norm_num) h)
    · rw [if_neg h]; dsimp only
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity), Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]
      refine ⟨Int.ediv_nonneg (by omega) (by positivity),
        Int.ediv_le_ediv (by positivity) (by exact_mod_cast hab), ?_, ?_⟩
      · have h1 : (1:ℤ) ≤ (b : ℤ) / 2 ^ (bitLen (b:ℤ) - (k + 1)) :=
          (Int.le_ediv_iff_mul_le (by positivity)).2 (by
            rw [one_mul]; exact le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hbl2)
        omega
      · rw [Int.ediv_lt_iff_lt_mul (by positivity), ← pow_add]
        refine lt_of_lt_of_le hbl (le_of_eq (by congr 1; omega))
end F16
end OnlineRealSampling.Exact
namespace OnlineRealSampling.Exact
namespace F16
variable {w : ℕ}
lemma ch_ite_val {α : Type} {c : Prop} [Decidable c] (x y : Charged α) :
    (if c then x else y).val = if c then x.val else y.val := by split_ifs <;> rfl
lemma toNat_two_mul (n : ℕ) : ((2 : ℤ) * (n : ℤ)).toNat = 2 * n := by omega
lemma is_head_none (s : ISState) (hpc : s.pc = .head) (hhi : s.hi = none) (B : ℕ)
    (hB : 2 ≤ B) (hlo : bitLen (s.lo : ℤ) ≤ B) :
    ∃ nx, isStep w s = .compute nx ∧ GC w 1 B nx ∧
      nx.val = ⟨s.Z, s.M, s.r, s.t, s.lo, s.hi, s.qn, s.qd, s.bs, 2 * s.lo, s.ans, .ask⟩ := by
  unfold isStep; rw [hpc, hhi]; dsimp only
  refine ⟨_, rfl, ?_, ?_⟩
  · exact gc_bind1 (k := 0) (gc_mulZ (le_trans bl_two hB) hlo) (gc_pure _)
  · rw [ch_bind_val, mulZ_val, ch_pure_val, toNat_two_mul]
lemma is_head_some (s : ISState) (h : ℕ) (hpc : s.pc = .head) (hhi : s.hi = some h) (B : ℕ)
    (hlo : bitLen (s.lo : ℤ) ≤ B) (hh : bitLen (h : ℤ) ≤ B)
    (hsum : bitLen ((s.lo : ℤ) + h) ≤ B) :
    ∃ nx, isStep w s = .compute nx ∧ GC w 3 B nx ∧
      (s.lo < h → nx.val = ⟨s.Z, s.M, s.r, s.t, s.lo, s.hi, s.qn, s.qd, s.bs, (s.lo + h) / 2, s.ans, .ask⟩) ∧
      (¬ s.lo < h → nx.val = ⟨s.Z, s.M, s.r, s.t, s.lo, s.hi, s.qn, s.qd, s.bs, s.mid, s.ans, .done⟩) := by
  unfold isStep; rw [hpc, hhi]; dsimp only
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · refine gc_bind1 (k := 2) (gc_ltZ hlo hh) (gc_ite ?_ (gc_pure _))
    refine gc_bind1 (k := 1) (gc_addZ hlo hh) (gc_bind1 (k := 0) (gc_shrZ ?_) (gc_pure _))
    simp only [addZ_val]; exact le_trans (bl_fdiv le_rfl) hsum
  · intro hlt
    rw [ch_bind_val]
    have : (ltZ w (s.lo : ℤ) (h : ℤ)).val = true := by simp [hlt]
    simp only [this, ↓reduceIte, ch_bind_val, addZ_val, shrZ_val, ch_pure_val]
    congr 1
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
    omega
  · intro hlt
    rw [ch_bind_val]
    have : (ltZ w (s.lo : ℤ) (h : ℤ)).val = false := by simp [hlt]
    simp only [this, Bool.false_eq_true, ↓reduceIte, ch_pure_val]
lemma is_ask (s : ISState) (hpc : s.pc = .ask) :
    isStep w s = .query s.mid (s.t + 1) (fun a => pure ⟨s.Z, s.M, s.r, s.t, s.lo, s.hi, s.qn, s.qd, s.bs, s.mid, a, .decide⟩) := by
  unfold isStep; rw [hpc]
lemma is_bit (s : ISState) (hpc : s.pc = .bit) (B : ℕ)
    (hbs : bitLen ((s.bs : ℤ) * 2 ^ 1) ≤ B) (hbs2 : bitLen ((s.bs : ℤ) * 2 ^ 1 + 1) ≤ B)
    (hZ : bitLen ((s.Z : ℤ) * 2 ^ (s.r + 1)) ≤ B) (hM : bitLen ((s.M : ℤ) * 2 ^ (s.r + 1)) ≤ B) :
    ∃ nx, isStep w s = .coin nx ∧ ∀ b, GC w 5 B (nx b) ∧
      (nx b).val = ⟨s.Z, s.M, s.r + 1, s.t, s.lo, s.hi,
        (s.Z : ℤ) * 2 ^ (s.r + 1) + ((s.bs : ℤ) * 2 ^ 1 + (b.toNat : ℤ)),
        (s.M : ℤ) * 2 ^ (s.r + 1), 2 * s.bs + b.toNat, s.mid, s.ans, .head⟩ := by
  unfold isStep; rw [hpc]; dsimp only
  refine ⟨_, rfl, fun b => ⟨?_, ?_⟩⟩
  · have he : bitLen (if b then (1 : ℤ) else 0) ≤ B := by
      split_ifs
      · refine le_trans ?_ hbs2
        have e1 : ((s.bs : ℤ) * 2 ^ 1 + 1) = ((2 * s.bs + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [e1, bitLen_natCast]
        exact le_trans bl_one (Nat.size_pos.2 (by omega))
      · exact le_trans bl_zero (Nat.zero_le _)
    refine gc_bind1 (k := 4) (gc_shlZ hbs) ?_
    refine gc_bind1 (k := 3) (gc_addZ ?_ he) ?_
    · simpa using hbs
    refine gc_bind1 (k := 2) (gc_shlZ hZ) ?_
    refine gc_bind1 (k := 1) (gc_addZ ?_ ?_) ?_
    · simpa using hZ
    · simp only [shlZ_val, addZ_val]
      split_ifs
      · exact hbs2
      · simpa using hbs
    exact gc_bind1 (k := 0) (gc_shlZ hM) (gc_pure _)
  · simp only [ch_bind_val, shlZ_val, addZ_val, ch_pure_val]
    cases b <;> simp <;> omega
lemma is_decide (s : ISState) (hpc : s.pc = .decide) (B : ℕ) (hZM : s.Z < s.M)
    (hB : 8 * s.t + 24 ≤ B)
    (hans : bitLen s.ans ≤ s.t + 2) (hqd : bitLen s.qd ≤ 2 * s.t + 6)
    (hqn : bitLen s.qn ≤ 3 * s.t + 10) (hmid : bitLen ((s.mid : ℤ) + 1) ≤ B)
    (hmid' : bitLen (s.mid : ℤ) ≤ B) :
    ∃ nx, isStep w s = .compute nx ∧ GC w 17 B nx ∧
      (nx.val = ⟨s.Z, s.M, s.r, s.t, s.mid + 1, s.hi, s.qn, s.qd, s.bs, s.mid, s.ans, .head⟩ ∨
       nx.val = ⟨s.Z, s.M, s.r, s.t, s.lo, some s.mid, s.qn, s.qd, s.bs, s.mid, s.ans, .head⟩ ∨
       (nx.val = ⟨s.Z, s.M, s.r, s.t + 1, s.lo, s.hi, s.qn, s.qd, s.bs, s.mid, s.ans, .bit⟩ ∧ bitLen (s.M : ℤ) ≤ s.t + 1) ∨
       (∃ q d : ℤ, nx.val = ⟨s.Z, s.M, s.r, s.t + 1, s.lo, s.hi, q, d, s.bs, s.mid, s.ans, .head⟩ ∧
         0 < d ∧ bitLen q ≤ 3 * (s.t + 1) + 10 ∧ bitLen d ≤ 2 * (s.t + 1) + 6)) := by
  have hM0 : 0 < s.M := by omega
  obtain ⟨hAgc, hA1, hA12, hA2, hA2'⟩ := approxDiv_props (w := w) s.Z s.M (s.t + 2) B hZM.le hM0
    (by omega)
  set ab := (approxDivision w (s.Z : ℤ) (s.M : ℤ) (s.t + 2)).val with hab
  have hb1 : bitLen ab.1 ≤ s.t + 3 := bitLen_lt_of_lt hA1 (lt_of_le_of_lt hA12 hA2')
  have hb2 : bitLen ab.2 ≤ s.t + 3 := bitLen_lt_of_lt hA2.le hA2'
  unfold isStep; rw [hpc]; dsimp only
  refine ⟨_, rfl, ?_, ?_⟩
  · refine gc_bind1 (k := 16) (gc_pow2 (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_pow2 _) (by omega))) ?_
    refine gc_bind1 (k := 15) (gc_addZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hans (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma bl_one (by omega))) ?_
    refine gc_bind1 (k := 14) (gc_mulZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_add hans bl_one) (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hqd (by omega))) ?_
    refine gc_bind1 (k := 13) (gc_mulZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hqn (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_pow2 _) (by omega))) ?_
    refine gc_bind1 (k := 12) (gc_leZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_mul (bl_add hans bl_one) hqd) (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_mul hqn (bl_pow2 _)) (by omega))) ?_
    refine gc_ite ?_ ?_
    · exact gc_mono (k := 1) (by norm_num) le_rfl
        (gc_bind1 (k := 0) (gc_addZ hmid' (le_trans bl_one (by omega))) (gc_pure _))
    refine gc_bind1 (k := 11) (gc_mulZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma bl_four (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hqd (by omega))) ?_
    refine gc_bind1 (k := 10) (gc_addZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_mul hqn (bl_pow2 _)) (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_mul bl_four hqd) (by omega))) ?_
    refine gc_bind1 (k := 9) (gc_subZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hans (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma bl_one (by omega))) ?_
    refine gc_bind1 (k := 8) (gc_mulZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_sub hans bl_one) (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hqd (by omega))) ?_
    refine gc_bind1 (k := 7) (gc_leZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_add (bl_mul hqn (bl_pow2 _)) (bl_mul bl_four hqd)) (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_mul (bl_sub hans bl_one) hqd) (by omega))) ?_
    refine gc_ite (gc_pure _) ?_
    refine gc_bind1 (k := 6) (gc_bitLengthZ _) ?_
    refine gc_ite (gc_pure _) ?_
    refine gc_mono (k := 3 + 3) (by norm_num) le_rfl (gc_bind hAgc ?_)
    try simp only [← hab]
    refine gc_bind1 (k := 2) (gc_shlZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_mul hb1 (bl_pow2 _)) (by omega))) ?_
    refine gc_bind1 (k := 1) (gc_subZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_mul hb1 (bl_pow2 _)) (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hb2 (by omega))) ?_
    exact gc_bind1 (k := 0) (gc_shlZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_mul hb2 (bl_pow2 _)) (by omega))) (gc_pure _)
  · simp only [ch_bind_val, ch_ite_val, pow2_val, addZ_val, mulZ_val, leZ_val, subZ_val,
      bitLengthZ_val, shlZ_val, ch_pure_val, decide_eq_true_eq]
    try simp only [← hab]
    split_ifs with h1 h2
    · left; congr 1 <;> omega
    · right; left; rfl
    · rename_i h3
      right; right; left; refine ⟨?_, h3⟩
      simp only [h3, ↓reduceIte]; rfl
    · rename_i h3
      right; right; right
      refine ⟨ab.1 * 2 ^ (s.t + 2) - ab.2, ab.2 * 2 ^ (s.t + 2), ?_,
        mul_pos hA2 (pow_pos (by norm_num) _), by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_sub (bl_mul hb1 (bl_pow2 _)) hb2) (by omega), by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_mul hb2 (bl_pow2 _)) (by omega)⟩
      simp only [h3, ↓reduceIte]; rfl
end F16
end OnlineRealSampling.Exact
namespace OnlineRealSampling.Exact
namespace F16
lemma size_le_add_of_le_mul {n m k : ℕ} (h : n ≤ 2 ^ k * m) : Nat.size n ≤ Nat.size m + k := by
  rw [Nat.size_le]
  calc n ≤ 2 ^ k * m := h
    _ < 2 ^ k * 2 ^ Nat.size m := by
        have := Nat.lt_size_self m
        exact Nat.mul_lt_mul_of_pos_left this (by positivity)
    _ = 2 ^ (Nat.size m + k) := by rw [← pow_add, Nat.add_comm]
lemma size_half {d e : ℕ} (hd : 1 ≤ d) (he : 2 * e ≤ d) : Nat.size e + 1 ≤ Nat.size d := by
  rw [Nat.add_one_le_iff, Nat.lt_size]
  rcases Nat.eq_zero_or_pos e with h0 | h0
  · subst h0; simpa using hd
  · have h1 : 2 ^ (Nat.size e - 1) ≤ e :=
      Nat.lt_size.1 (Nat.sub_lt (Nat.size_pos.2 h0) one_pos)
    have h2 : 2 ^ Nat.size e = 2 * 2 ^ (Nat.size e - 1) := by
      rw [← pow_succ']; congr 1; have := Nat.size_pos.2 h0; omega
    omega
lemma size_two_mul_add_one (a : ℕ) : Nat.size (2 * a + 1) = Nat.size a + 1 := by
  apply le_antisymm
  · rw [Nat.size_le]
    have := Nat.lt_size_self a
    rw [pow_succ]; omega
  · exact size_half (by omega) (by omega)
lemma bitLen_nat_le {n m k : ℕ} (h : n ≤ 2 ^ k * m) : bitLen (n : ℤ) ≤ Nat.size m + k := by
  rw [bitLen_natCast]; exact size_le_add_of_le_mul h
lemma is_step_eq (w : ℕ) (s : ISState) : (intervalSample w).step s = isStep w s := rfl
structure SInv (z M : ℕ) (s : ISState) : Prop where
  hZ : s.Z = z
  hM : s.M = M
  hrt : s.r ≤ s.t
  hbs : s.bs < 2 ^ s.r
  hqd0 : 0 < s.qd
  hqd : bitLen s.qd ≤ 2 * s.t + 6
  hqn : bitLen s.qn ≤ 3 * s.t + 10
  hhi : ∀ h, s.hi = some h → h ≤ 2 * s.lo
  hmid : s.pc = .ask ∨ s.pc = .decide →
    (s.hi = none ∧ s.mid = 2 * s.lo) ∨ (∃ h, s.hi = some h ∧ s.lo < h ∧ s.mid = (s.lo + h) / 2)
  hans : s.pc = .decide → 0 ≤ s.ans ∧ s.ans ≤ 2 ^ (s.t + 1)
  hbit : s.pc = .bit → s.r < s.t ∧ bitLen (s.M : ℤ) ≤ s.t
lemma sinv_init (z M : ℕ) : SInv z M (ISState.init z M) where
  hZ := rfl
  hM := rfl
  hrt := le_rfl
  hbs := by simp [ISState.init]
  hqd0 := by simp [ISState.init]
  hqd := by simp only [ISState.init]; exact le_trans bl_one (by omega)
  hqn := by simp only [ISState.init]; exact le_trans bl_zero (by omega)
  hhi := by simp [ISState.init]
  hmid := by simp [ISState.init]
  hans := by simp [ISState.init]
  hbit := by simp [ISState.init]
lemma SInv.mid_le {z M : ℕ} {s : ISState} (h : SInv z M s) (hpc : s.pc = .ask ∨ s.pc = .decide) :
    s.lo ≤ s.mid ∧ s.mid ≤ 2 * s.lo := by
  rcases h.hmid hpc with ⟨_, h2⟩ | ⟨hh, hhs, hlt, h2⟩
  · omega
  · have := h.hhi hh hhs; constructor <;> omega
def Psi (s : ISState) : ℕ :=
  match s.hi with
  | none => Nat.size s.lo
  | some h => 2 * Nat.size s.lo + 2 - Nat.size (h - s.lo)
def pcW : ISPC → ℕ
  | .head => 1
  | .ask => 2
  | .decide => 3
  | .bit => 0
  | .done => 2
def Prog (s s' : ISState) : Prop :=
  (s'.t = s.t ∧ 4 * Psi s + pcW s.pc + 1 ≤ 4 * Psi s' + pcW s'.pc) ∨
  (s'.t = s.t + 1 ∧ Psi s ≤ Psi s' ∧ pcW s.pc ≤ 3)
lemma Psi_le {z M : ℕ} {s : ISState} (_h : SInv z M s) : Psi s ≤ 2 * Nat.size s.lo + 2 := by
  unfold Psi; split <;> omega
lemma size_sub_le {lo h : ℕ} (hh : h ≤ 2 * lo) : Nat.size (h - lo) ≤ Nat.size lo :=
  Nat.size_le_size (by omega)
lemma Psi_move_lo {s : ISState} (hhi : ∀ h, s.hi = some h → h ≤ 2 * s.lo)
    (hmid : (s.hi = none ∧ s.mid = 2 * s.lo) ∨ (∃ h, s.hi = some h ∧ s.lo < h ∧ s.mid = (s.lo + h) / 2))
    (s' : ISState) (hlo : s'.lo = s.mid + 1) (hhi' : s'.hi = s.hi) :
    Psi s + 1 ≤ Psi s' := by
  rcases hmid with ⟨h1, h2⟩ | ⟨h, hh, hlt, h2⟩
  · unfold Psi; rw [h1, hhi', h1]; dsimp only
    rw [hlo, h2, size_two_mul_add_one]
  · have h2lo := hhi h hh
    unfold Psi; rw [hh, hhi', hh]; dsimp only
    have a1 : Nat.size s.lo ≤ Nat.size s'.lo := Nat.size_le_size (by omega)
    have a2 : Nat.size (h - s'.lo) + 1 ≤ Nat.size (h - s.lo) := size_half (by omega) (by omega)
    have a3 := size_sub_le h2lo
    omega
lemma Psi_move_hi {s : ISState} (hhi : ∀ h, s.hi = some h → h ≤ 2 * s.lo)
    (hmid : (s.hi = none ∧ s.mid = 2 * s.lo) ∨ (∃ h, s.hi = some h ∧ s.lo < h ∧ s.mid = (s.lo + h) / 2))
    (s' : ISState) (hlo : s'.lo = s.lo) (hhi' : s'.hi = some s.mid) :
    Psi s + 1 ≤ Psi s' := by
  rcases hmid with ⟨h1, h2⟩ | ⟨h, hh, hlt, h2⟩
  · unfold Psi; rw [h1, hhi']; dsimp only
    rw [hlo, h2, show 2 * s.lo - s.lo = s.lo by omega]
    omega
  · have h2lo := hhi h hh
    unfold Psi; rw [hh, hhi']; dsimp only
    rw [hlo]
    have a2 : Nat.size (s.mid - s.lo) + 1 ≤ Nat.size (h - s.lo) := size_half (by omega) (by omega)
    have a3 := size_sub_le h2lo
    omega
end F16
end OnlineRealSampling.Exact
namespace OnlineRealSampling.Exact
namespace F16
section Apply
variable {σ : Type} (A : Machine σ) (c : Config σ) (r : Charged σ) (bits extra nc : ℕ)
lemma apply_st : (c.apply A r bits extra nc).st = r.val := rfl
lemma apply_time : (c.apply A r bits extra nc).time = c.time + 1 + extra + r.led.time := rfl
lemma apply_calls : (c.apply A r bits extra nc).calls = c.calls + nc := rfl
lemma apply_ops : (c.apply A r bits extra nc).ops = c.ops + r.led.ops := rfl
lemma apply_pos : (c.apply A r bits extra nc).pos = c.pos + bits := rfl
end Apply
def isB (X t : ℕ) : ℕ := 8 * t + 2 * Nat.size X + 24
def StepOK (w z M X : ℕ) (P : ℕ → ℝ) (c c' : Config ISState) : Prop :=
  SInv z M c'.st ∧ c.st.lo ≤ c'.st.lo ∧ Prog c.st c'.st ∧ c'.calls ≤ c.calls + 1 ∧
    c'.ops ≤ c.ops + 17 ∧ (c.st.lo ≤ X → (c'.time : ℝ) ≤ c.time + P c.st.t)
lemma time_le_of_gc {w k B : ℕ} {σ : Type} (A : Machine σ) (c : Config σ) (r : Charged σ)
    (bits extra nc : ℕ) (hr : GC w k B r) :
    ((c.apply A r bits extra nc).time : ℝ) ≤ c.time + 1 + extra + k * gB w B := by
  rw [apply_time]; push_cast
  have := hr.time
  have : (r.led.time : ℝ) ≤ k * gB w B := by exact_mod_cast this
  linarith
lemma size_le_of_le {a b : ℕ} (h : a ≤ b) : Nat.size a ≤ Nat.size b := Nat.size_le_size h
lemma one_le_gB' (w B : ℕ) : (1 : ℝ) ≤ gB w B := by
  have : 1 ≤ gB w B := Nat.one_le_iff_ne_zero.2 (by unfold gB; positivity)
  exact_mod_cast this
lemma is_adv (w : ℕ) (O : OracleAccess) (hφ : ∀ x k, 0 ≤ O.φ x k ∧ O.φ x k ≤ 2 ^ k)
    (ω : ℕ → Bool) {z M : ℕ} (hzM : z < M) (X : ℕ) (P : ℕ → ℝ)
    (hP1 : ∀ t, (17 * gB w (isB X t) : ℝ) + 2 ≤ P t)
    (hP2 : ∀ t m, m ≤ 2 * X → (O.cost m (t + 1) : ℝ) + 2 ≤ P t)
    (c : Config ISState) (hS : SInv z M c.st) (hpc : c.st.pc ≠ .done) :
    StepOK w z M X P c ((intervalSample w).advance O w ω c) := by
  set s := c.st with hs
  set Xm := max s.lo X with hXm
  have hloXm : s.lo ≤ Xm := le_max_left _ _
  have hXX : s.lo ≤ X → Xm = X := fun h => max_eq_right h
  have hZ := hS.hZ; have hM := hS.hM
  have hPs : Psi c.st = Psi s := rfl
  have hlo' : c.st.lo = s.lo := rfl
  have ht' : c.st.t = s.t := rfl
  have hg : ∀ t, s.lo ≤ X → (17 * gB w (isB Xm t) : ℝ) + 2 ≤ P t := by
    intro t h; rw [hXX h]; exact hP1 t
  have hg1 := one_le_gB' w (isB Xm s.t)
  have hbllo : bitLen (s.lo : ℤ) ≤ Nat.size Xm := by
    rw [bitLen_natCast]; exact size_le_of_le hloXm
  match hpc' : s.pc with
  | .done => exact absurd hpc' hpc
  | .head =>
    match hhi : s.hi with
    | none =>
      obtain ⟨nx, hstep, hgc, hval⟩ := is_head_none (w := w) s hpc' hhi (isB Xm s.t)
        (by unfold isB; omega) (le_trans hbllo (by unfold isB; omega))
      rw [advance_compute (by rw [is_step_eq]; exact hstep)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [apply_st, hval]
        exact ⟨hS.hZ, hS.hM, hS.hrt, hS.hbs, hS.hqd0, hS.hqd, hS.hqn, hS.hhi,
          fun _ => Or.inl ⟨hhi, rfl⟩, fun h => by simp at h, fun h => by simp at h⟩
      · rw [apply_st, hval]
      · rw [apply_st, hval]; left; refine ⟨rfl, ?_⟩
        rw [hpc']; simp only [pcW]
        have : Psi ⟨s.Z, s.M, s.r, s.t, s.lo, s.hi, s.qn, s.qd, s.bs, 2 * s.lo, s.ans, .ask⟩ =
          Psi s := rfl
        omega
      · rw [apply_calls]; try omega
      · rw [apply_ops]; have := hgc.ops; omega
      · intro hX
        have h1 := time_le_of_gc (intervalSample w) c nx 0 0 0 hgc
        have h2 := hg s.t hX
        push_cast at h1; nlinarith
    | some h =>
      have hh2 := hS.hhi h hhi
      have hblh : bitLen (h : ℤ) ≤ Nat.size Xm + 1 := bitLen_nat_le (by omega)
      have hbls : bitLen ((s.lo : ℤ) + h) ≤ Nat.size Xm + 2 := by
        rw [show ((s.lo : ℤ) + h) = ((s.lo + h : ℕ) : ℤ) by push_cast; rfl]
        exact bitLen_nat_le (by omega)
      obtain ⟨nx, hstep, hgc, hv1, hv2⟩ := is_head_some (w := w) s h hpc' hhi (isB Xm s.t)
        (le_trans hbllo (by unfold isB; omega)) (le_trans hblh (by unfold isB; omega))
        (le_trans hbls (by unfold isB; omega))
      rw [advance_compute (by rw [is_step_eq]; exact hstep)]
      have hcost : s.lo ≤ X → ((c.apply (intervalSample w) nx 0 0 0).time : ℝ) ≤
          c.time + P s.t := by
        intro hX
        have h1 := time_le_of_gc (intervalSample w) c nx 0 0 0 hgc
        have h2 := hg s.t hX
        push_cast at h1; nlinarith
      by_cases hlt : s.lo < h
      · have hv := hv1 hlt
        refine ⟨?_, ?_, ?_, ?_, ?_, hcost⟩
        · rw [apply_st, hv]
          exact ⟨hS.hZ, hS.hM, hS.hrt, hS.hbs, hS.hqd0, hS.hqd, hS.hqn, hS.hhi,
            fun _ => Or.inr ⟨h, hhi, hlt, rfl⟩, fun h => by simp at h, fun h => by simp at h⟩
        · rw [apply_st, hv]
        · rw [apply_st, hv]; left; refine ⟨rfl, ?_⟩
          rw [hpc']; simp only [pcW]
          have : Psi ⟨s.Z, s.M, s.r, s.t, s.lo, s.hi, s.qn, s.qd, s.bs, (s.lo + h) / 2, s.ans,
            .ask⟩ = Psi s := rfl
          omega
        · rw [apply_calls]; try omega
        · rw [apply_ops]; have := hgc.ops; omega
      · have hv := hv2 hlt
        refine ⟨?_, ?_, ?_, ?_, ?_, hcost⟩
        · rw [apply_st, hv]
          exact ⟨hS.hZ, hS.hM, hS.hrt, hS.hbs, hS.hqd0, hS.hqd, hS.hqn, hS.hhi,
            fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
        · rw [apply_st, hv]
        · rw [apply_st, hv]; left; refine ⟨rfl, ?_⟩
          rw [hpc']; simp only [pcW]
          have : Psi ⟨s.Z, s.M, s.r, s.t, s.lo, s.hi, s.qn, s.qd, s.bs, s.mid, s.ans,
            .done⟩ = Psi s := rfl
          omega
        · rw [apply_calls]; try omega
        · rw [apply_ops]; have := hgc.ops; omega
  | .ask =>
    have hml := hS.mid_le (Or.inl hpc')
    rw [advance_query (by rw [is_step_eq]; exact is_ask s hpc')]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [apply_st]
      exact ⟨hS.hZ, hS.hM, hS.hrt, hS.hbs, hS.hqd0, hS.hqd, hS.hqn, hS.hhi,
        fun _ => hS.hmid (Or.inl hpc'), fun _ => hφ _ _, fun h => by simp at h⟩
    · rw [apply_st]; exact le_rfl
    · rw [apply_st]; dsimp only [ch_pure_val]; left; refine ⟨rfl, ?_⟩
      rw [hpc']; simp only [pcW]
      have : Psi ⟨s.Z, s.M, s.r, s.t, s.lo, s.hi, s.qn, s.qd, s.bs, s.mid, O.φ s.mid (s.t + 1),
        .decide⟩ = Psi s := rfl
      omega
    · rw [apply_calls]; try omega
    · rw [apply_ops]; exact Nat.le_add_right _ _
    · intro hX
      rw [apply_time]
      have h2 := hP2 s.t s.mid (by omega)
      have h3 : (pure ⟨s.Z, s.M, s.r, s.t, s.lo, s.hi, s.qn, s.qd, s.bs, s.mid,
        O.φ s.mid (s.t + 1), .decide⟩ : Charged ISState).led.time = 0 := rfl
      rw [h3]; push_cast; linarith
  | .decide =>
    have hml := hS.mid_le (Or.inr hpc')
    have hmid := hS.hmid (Or.inr hpc')
    have ⟨ha0, ha1⟩ := hS.hans hpc'
    have hans : bitLen s.ans ≤ s.t + 2 := bitLen_lt_of_lt ha0 (by
      rw [pow_succ]; linarith [pow_pos (show (0:ℤ) < 2 by norm_num) (s.t + 1)])
    have hZM : s.Z < s.M := by omega
    have hbm1 : bitLen ((s.mid : ℤ) + 1) ≤ Nat.size Xm + 1 := by
      rw [show ((s.mid : ℤ) + 1) = ((s.mid + 1 : ℕ) : ℤ) by push_cast; rfl, bitLen_natCast]
      calc Nat.size (s.mid + 1) ≤ Nat.size (2 * s.lo + 1) := size_le_of_le (by omega)
        _ = Nat.size s.lo + 1 := size_two_mul_add_one _
        _ ≤ Nat.size Xm + 1 := by have := size_le_of_le hloXm; omega
    have hbm : bitLen (s.mid : ℤ) ≤ Nat.size Xm + 1 := bitLen_nat_le (by omega)
    obtain ⟨nx, hstep, hgc, hv⟩ := is_decide (w := w) s hpc' (isB Xm s.t) hZM
      (by unfold isB; omega) hans hS.hqd hS.hqn (le_trans hbm1 (by unfold isB; omega))
      (le_trans hbm (by unfold isB; omega))
    rw [advance_compute (by rw [is_step_eq]; exact hstep)]
    have hcost : s.lo ≤ X → ((c.apply (intervalSample w) nx 0 0 0).time : ℝ) ≤
        c.time + P s.t := by
      intro hX
      have h1 := time_le_of_gc (intervalSample w) c nx 0 0 0 hgc
      have h2 := hg s.t hX
      push_cast at h1; nlinarith
    have hcalls : (c.apply (intervalSample w) nx 0 0 0).calls ≤ c.calls + 1 := by
      rw [apply_calls]; omega
    have hops : (c.apply (intervalSample w) nx 0 0 0).ops ≤ c.ops + 17 := by
      rw [apply_ops]; have := hgc.ops; omega
    rcases hv with hv | hv | ⟨hv, hbl⟩ | ⟨q, d, hv, hd0, hq, hd⟩
    · unfold StepOK; rw [apply_st, hv]
      refine ⟨?_, ?_, ?_, hcalls, hops, hcost⟩
      · exact ⟨hS.hZ, hS.hM, hS.hrt, hS.hbs, hS.hqd0, hS.hqd, hS.hqn,
          fun h hh => by have := hS.hhi h hh; dsimp only; omega,
          fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
      · dsimp only; omega
      · left; refine ⟨rfl, ?_⟩
        have := Psi_move_lo hS.hhi hmid
          ⟨s.Z, s.M, s.r, s.t, s.mid + 1, s.hi, s.qn, s.qd, s.bs, s.mid, s.ans, .head⟩ rfl rfl
        rw [hpc']; simp only [pcW]; omega
    · unfold StepOK; rw [apply_st, hv]
      refine ⟨?_, le_rfl, ?_, hcalls, hops, hcost⟩
      · exact ⟨hS.hZ, hS.hM, hS.hrt, hS.hbs, hS.hqd0, hS.hqd, hS.hqn,
          fun h hh => by simp only [Option.some.injEq] at hh; dsimp only; omega,
          fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
      · left; refine ⟨rfl, ?_⟩
        have := Psi_move_hi hS.hhi hmid
          ⟨s.Z, s.M, s.r, s.t, s.lo, some s.mid, s.qn, s.qd, s.bs, s.mid, s.ans, .head⟩ rfl rfl
        rw [hpc']; simp only [pcW]; omega
    · unfold StepOK; rw [apply_st, hv]
      refine ⟨?_, le_rfl, ?_, hcalls, hops, hcost⟩
      · exact ⟨hS.hZ, hS.hM, by dsimp only; have := hS.hrt; omega, hS.hbs, hS.hqd0,
          by dsimp only; have := hS.hqd; omega, by dsimp only; have := hS.hqn; omega, hS.hhi,
          fun h => by simp at h, fun h => by simp at h,
          fun _ => ⟨by dsimp only; have := hS.hrt; omega, hbl⟩⟩
      · right; refine ⟨rfl, le_of_eq rfl, ?_⟩
        rw [hpc']; simp only [pcW]; omega
    · unfold StepOK; rw [apply_st, hv]
      refine ⟨?_, le_rfl, ?_, hcalls, hops, hcost⟩
      · exact ⟨hS.hZ, hS.hM, by dsimp only; have := hS.hrt; omega, hS.hbs, hd0, hd, hq, hS.hhi,
          fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
      · right; refine ⟨rfl, le_of_eq rfl, ?_⟩
        rw [hpc']; simp only [pcW]; omega
  | .bit =>
    obtain ⟨hrt, hblM⟩ := hS.hbit hpc'
    have hZM : s.Z < s.M := by omega
    have hblZ : bitLen (s.Z : ℤ) ≤ s.t := by
      rw [bitLen_natCast] at hblM ⊢; exact le_trans (size_le_of_le hZM.le) hblM
    have hbsb : bitLen (s.bs : ℤ) ≤ s.r := by
      rw [bitLen_natCast, Nat.size_le]; exact hS.hbs
    have e1 : bitLen ((s.bs : ℤ) * 2 ^ 1) ≤ s.r + 1 :=
      le_trans (bitLen_mul_pow2 _ _) (by omega)
    have e2 : bitLen ((s.bs : ℤ) * 2 ^ 1 + 1) ≤ s.r + 1 := by
      rw [show ((s.bs : ℤ) * 2 ^ 1 + 1) = ((2 * s.bs + 1 : ℕ) : ℤ) by push_cast; ring,
        bitLen_natCast, Nat.size_le]
      have := hS.hbs; rw [pow_succ]; omega
    have e3 : bitLen ((s.Z : ℤ) * 2 ^ (s.r + 1)) ≤ 2 * s.t :=
      le_trans (bitLen_mul_pow2 _ _) (by omega)
    have e4 : bitLen ((s.M : ℤ) * 2 ^ (s.r + 1)) ≤ 2 * s.t :=
      le_trans (bitLen_mul_pow2 _ _) (by omega)
    obtain ⟨nx, hstep, hnx⟩ := is_bit (w := w) s hpc' (isB Xm s.t)
      (le_trans e1 (by unfold isB; omega)) (le_trans e2 (by unfold isB; omega))
      (le_trans e3 (by unfold isB; omega)) (le_trans e4 (by unfold isB; omega))
    rw [advance_coin (by rw [is_step_eq]; exact hstep)]
    obtain ⟨hgc, hv⟩ := hnx (ω c.pos)
    set b := ω c.pos
    have hbt : b.toNat ≤ 1 := Bool.toNat_le b
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [apply_st, hv]
      refine ⟨hS.hZ, hS.hM, by dsimp only; omega, ?_, ?_, ?_, ?_, hS.hhi,
          fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
      · dsimp only; have := hS.hbs; rw [pow_succ]; omega
      · dsimp only; have : (0 : ℤ) < s.M := by omega
        positivity
      · dsimp only; omega
      · dsimp only
        have e5 : bitLen ((s.bs : ℤ) * 2 ^ 1 + (b.toNat : ℤ)) ≤ s.r + 1 := by
          rw [show ((s.bs : ℤ) * 2 ^ 1 + (b.toNat : ℤ)) = ((2 * s.bs + b.toNat : ℕ) : ℤ) by
            push_cast; ring, bitLen_natCast, Nat.size_le]
          have := hS.hbs; rw [pow_succ]; omega
        exact le_trans (bl_add e3 e5) (by omega)
    · rw [apply_st, hv]
    · rw [apply_st, hv]; left; refine ⟨rfl, ?_⟩
      rw [hpc']; simp only [pcW]
      have : Psi ⟨s.Z, s.M, s.r + 1, s.t, s.lo, s.hi,
          (s.Z : ℤ) * 2 ^ (s.r + 1) + ((s.bs : ℤ) * 2 ^ 1 + (b.toNat : ℤ)),
          (s.M : ℤ) * 2 ^ (s.r + 1), 2 * s.bs + b.toNat, s.mid, s.ans, .head⟩ = Psi s := rfl
      omega
    · rw [apply_calls]; try omega
    · rw [apply_ops]; have := hgc.ops; omega
    · intro hX
      have h1 := time_le_of_gc (intervalSample w) c _ 1 1 0 hgc
      have h2 := hg s.t hX
      push_cast at h1; nlinarith
end F16
end OnlineRealSampling.Exact
namespace OnlineRealSampling.Exact
namespace F16
lemma is_halt_iff (w : ℕ) (s : ISState) : ((intervalSample w).step s).isHalt = true ↔ s.pc = .done := by
  rw [is_step_eq]; unfold isStep
  cases hpc : s.pc
  · cases hhi : s.hi <;> simp [Action.isHalt]
  all_goals simp [Action.isHalt]
lemma is_adv_done (w : ℕ) (O : OracleAccess) (ω : ℕ → Bool) (c : Config ISState)
    (h : c.st.pc = .done) : (intervalSample w).advance O w ω c = c := by
  apply advance_halt; rw [is_step_eq]; unfold isStep; rw [h]
lemma is_sinv_all (w : ℕ) (O : OracleAccess) (hφ : ∀ x k, 0 ≤ O.φ x k ∧ O.φ x k ≤ 2 ^ k)
    (ω : ℕ → Bool) {z M : ℕ} (hzM : z < M) (n : ℕ) :
    SInv z M ((intervalSample w).iter O w ω (ISState.init z M) n).st ∧
      ((intervalSample w).iter O w ω (ISState.init z M) n).st.lo ≤
        ((intervalSample w).iter O w ω (ISState.init z M) (n + 1)).st.lo := by
  have key : ∀ n, SInv z M ((intervalSample w).iter O w ω (ISState.init z M) n).st := by
    intro n
    induction n with
    | zero => exact sinv_init z M
    | succ n ih =>
      rw [iter_succ]
      by_cases hd : ((intervalSample w).iter O w ω (ISState.init z M) n).st.pc = .done
      · rw [is_adv_done w O ω _ hd]; exact ih
      · exact (is_adv w O hφ ω hzM 0 (fun t => 17 * gB w (isB 0 t) + 2 + O.cost 0 (t + 1))
          (fun t => by linarith [(Nat.cast_nonneg (O.cost 0 (t + 1)) : (0:ℝ) ≤ _)])
          (fun t m hm => by
            have : m = 0 := by omega
            subst this; linarith [(Nat.cast_nonneg (gB w (isB 0 t)) : (0:ℝ) ≤ _)]) _ ih hd).1
  refine ⟨key n, ?_⟩
  rw [iter_succ]
  by_cases hd : ((intervalSample w).iter O w ω (ISState.init z M) n).st.pc = .done
  · rw [is_adv_done w O ω _ hd]
  · exact (is_adv w O hφ ω hzM 0 (fun t => 17 * gB w (isB 0 t) + 2 + O.cost 0 (t + 1))
          (fun t => by linarith [(Nat.cast_nonneg (O.cost 0 (t + 1)) : (0:ℝ) ≤ _)])
          (fun t m hm => by
            have : m = 0 := by omega
            subst this; linarith [(Nat.cast_nonneg (gB w (isB 0 t)) : (0:ℝ) ≤ _)]) _ (key n) hd).2.1
def Phi (P : ℕ → ℝ) (s : ISState) : ℝ :=
  (∑ i ∈ Finset.range s.t, 4 * P i) + ((4 * Psi s + pcW s.pc : ℕ) : ℝ) * P s.t
lemma Phi_prog (P : ℕ → ℝ) (hP0 : ∀ t, 0 ≤ P t) (hPm : Monotone P) {s s' : ISState}
    (h : Prog s s') : Phi P s + P s.t ≤ Phi P s' ∧
      4 * (s.t + Psi s) + pcW s.pc + 1 ≤ 4 * (s'.t + Psi s') + pcW s'.pc := by
  rcases h with ⟨ht, hp⟩ | ⟨ht, hp, hw⟩
  · refine ⟨?_, by omega⟩
    unfold Phi; rw [ht]
    have : ((4 * Psi s + pcW s.pc : ℕ) : ℝ) + 1 ≤ ((4 * Psi s' + pcW s'.pc : ℕ) : ℝ) := by
      exact_mod_cast hp
    nlinarith [hP0 s.t]
  · refine ⟨?_, by omega⟩
    unfold Phi; rw [ht, Finset.sum_range_succ]
    have h1 : P s.t ≤ P (s.t + 1) := hPm (Nat.le_succ _)
    have h2 : ((4 * Psi s + pcW s.pc : ℕ) : ℝ) ≤ 4 * ((Psi s' : ℕ) : ℝ) + 3 := by
      push_cast; have : (Psi s : ℝ) ≤ Psi s' := by exact_mod_cast hp
      have : (pcW s.pc : ℝ) ≤ 3 := by exact_mod_cast hw
      linarith
    have h3 : 4 * ((Psi s' : ℕ) : ℝ) ≤ ((4 * Psi s' + pcW s'.pc : ℕ) : ℝ) := by
      push_cast; linarith [(Nat.cast_nonneg (pcW s'.pc) : (0:ℝ) ≤ _)]
    have h4 : 0 ≤ ((Psi s' : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [hP0 s.t, hP0 (s.t + 1)]
theorem is_bound (w : ℕ) (O : OracleAccess) (hφ : ∀ x k, 0 ≤ O.φ x k ∧ O.φ x k ≤ 2 ^ k)
    (ω : ℕ → Bool) {z M : ℕ} (hzM : z < M) {c : Config ISState}
    (hrun : (intervalSample w).run O w ω (ISState.init z M) = some c) (P : ℕ → ℝ)
    (hP1 : ∀ t, (17 * gB w (isB c.st.lo t) : ℝ) + 2 ≤ P t)
    (hP2 : ∀ t m, m ≤ 2 * c.st.lo → (O.cost m (t + 1) : ℝ) + 2 ≤ P t)
    (hPm : Monotone P) :
    c.calls ≤ 4 * c.st.t + 8 * Nat.size c.st.lo + 10 ∧
      c.ops ≤ 17 * (4 * c.st.t + 8 * Nat.size c.st.lo + 10) ∧
      (c.time : ℝ) ≤ (∑ i ∈ Finset.range c.st.t, 4 * P i) +
        (8 * Nat.size c.st.lo + 10) * P c.st.t := by
  obtain ⟨N, hcN, hHN, hlt⟩ := run_some _ _ _ _ _ hrun
  have hP0 : ∀ t, 0 ≤ P t := fun t => by
    have := hP1 t; linarith [(Nat.cast_nonneg (gB w (isB c.st.lo t)) : (0:ℝ) ≤ _)]
  set it := (intervalSample w).iter O w ω (ISState.init z M) with hit
  have hS : ∀ n, SInv z M (it n).st := fun n => (is_sinv_all w O hφ ω hzM n).1
  have hmono : Monotone (fun n => (it n).st.lo) :=
    monotone_nat_of_le_succ (fun n => (is_sinv_all w O hφ ω hzM n).2)
  have hX : ∀ n ≤ N, (it n).st.lo ≤ c.st.lo := fun n hn => by
    rw [← hcN]; exact hmono hn
  have hRI : ∀ n ≤ N, (it n).calls ≤ n ∧ (it n).ops ≤ 17 * n ∧
      n + 1 ≤ 4 * ((it n).st.t + Psi (it n).st) + pcW (it n).st.pc ∧
      ((it n).time : ℝ) ≤ Phi P (it n).st := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨le_rfl, le_rfl, ?_, ?_⟩
      · show 1 ≤ 4 * (0 + Nat.size 0) + 1; simp
      · show ((0 : ℕ) : ℝ) ≤ Phi P (ISState.init z M)
        unfold Phi; simp only [ISState.init, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
          zero_add]
        exact mul_nonneg (Nat.cast_nonneg _) (hP0 0)
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      have hnd : (it n).st.pc ≠ .done := by
        intro hd; exact hlt n (by omega) ((is_halt_iff w _).2 hd)
      have hstep := is_adv w O hφ ω hzM c.st.lo P hP1 hP2 (it n) (hS n) hnd
      obtain ⟨-, -, hprog, hc, ho, ht⟩ := hstep
      have hit' : it (n + 1) = (intervalSample w).advance O w ω (it n) := iter_succ _ _ _ _ _ _
      rw [hit']
      obtain ⟨hph, hL⟩ := Phi_prog P hP0 hPm hprog
      refine ⟨by omega, by omega, by omega, ?_⟩
      have := ht (hX n (by omega))
      linarith
  obtain ⟨h1, h2, h3, h4⟩ := hRI N le_rfl
  rw [hcN] at h1 h2 h3 h4
  have hdone : c.st.pc = .done := (is_halt_iff w _).1 (by rw [← hcN]; exact hHN)
  have hPsi := Psi_le (hS N |> fun h => by rw [hcN] at h; exact h)
  rw [hdone] at h3
  simp only [pcW] at h3
  refine ⟨by omega, by omega, ?_⟩
  refine le_trans h4 ?_
  unfold Phi
  rw [hdone]; simp only [pcW]
  have : ((4 * Psi c.st + 2 : ℕ) : ℝ) ≤ 8 * Nat.size c.st.lo + 10 := by
    have : 4 * Psi c.st + 2 ≤ 8 * Nat.size c.st.lo + 10 := by omega
    exact_mod_cast this
  nlinarith [hP0 c.st.t]
end F16
end OnlineRealSampling.Exact
namespace OnlineRealSampling.Exact
namespace F16
lemma phi_gt {O : CDFOracle} (hO : O.Valid) (x k : ℕ) :
    (2 : ℝ) ^ k * O.F x - 1 < O.φ x k := by
  have h := hO.approx_err x k
  unfold CDFOracle.approx at h
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  rw [abs_lt] at h
  have := h.2
  have e : O.F x - (O.φ x k : ℝ) / 2 ^ k = (2 ^ k * O.F x - O.φ x k) / 2 ^ k := by
    field_simp
  rw [e, div_lt_div_iff_of_pos_right hk] at this
  linarith
lemma phi_lt {O : CDFOracle} (hO : O.Valid) (x k : ℕ) :
    (O.φ x k : ℝ) < 2 ^ k * O.F x + 1 := by
  have h := hO.approx_err x k
  unfold CDFOracle.approx at h
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  rw [abs_lt] at h
  have := h.1
  have e : O.F x - (O.φ x k : ℝ) / 2 ^ k = (2 ^ k * O.F x - O.φ x k) / 2 ^ k := by
    field_simp
  rw [e, show -(1 / (2:ℝ) ^ k) = (-1) / 2 ^ k by ring, div_lt_div_iff_of_pos_right hk] at this
  linarith
lemma est_step_eq (w : ℕ) (e : EstState) : (estimatePMF w).step e = estStep w e := rfl
structure InvE (O : CDFOracle) (x : ℕ) (e : EstState) : Prop where
  hx : e.x = x
  hν : e.ν = 1
  hj : e.j = 0 ∨ (2 : ℝ) ^ e.j * pmf O.F x < 8
  hqlo : e.pc = .qLo → e.aHi = O.φ x (e.j + 1)
  htest : e.pc = .test → e.aHi = O.φ x (e.j + 1) ∧
    e.aLo = (if x = 0 then 0 else O.φ (x - 1) (e.j + 1))
  hdone : e.pc = .done → 4 ≤ e.u
lemma est_test_fail {O : CDFOracle} (hO : O.Valid) (x j : ℕ) (aHi aLo : ℤ)
    (hHi : aHi = O.φ x (j + 1)) (hLo : aLo = (if x = 0 then 0 else O.φ (x - 1) (j + 1)))
    (hfail : ¬ (4 : ℤ) * 1 ≤ aHi - aLo - 2) : (2 : ℝ) ^ (j + 1) * pmf O.F x < 8 := by
  have hf : (aHi : ℝ) - aLo < 6 := by
    have : aHi - aLo < 6 := by omega
    exact_mod_cast this
  have h1 := phi_gt hO x (j + 1)
  rw [← hHi] at h1
  unfold pmf cdfPrev
  split_ifs at hLo ⊢ with hx0
  · rw [hLo] at hf; push_cast at hf; nlinarith
  · have h2 := phi_lt hO (x - 1) (j + 1)
    rw [← hLo] at h2
    nlinarith
lemma est_inv_init (O : CDFOracle) (x : ℕ) : InvE O x (EstState.init x 1) where
  hx := rfl
  hν := rfl
  hj := Or.inl rfl
  hqlo := fun h => by simp [EstState.init] at h
  htest := fun h => by simp [EstState.init] at h
  hdone := fun h => by simp [EstState.init] at h
lemma est_inv_step (w : ℕ) {O : CDFOracle} (hO : O.Valid) (ω : ℕ → Bool) (x : ℕ)
    (c : Config EstState) (h : InvE O x c.st) :
    InvE O x ((estimatePMF w).advance O.toOracleAccess w ω c).st := by
  obtain ⟨hx, hν, hj, hqlo, htest, hdone⟩ := h
  match hpc : c.st.pc with
  | .qHi =>
    have hs : (estimatePMF w).step c.st = .query c.st.x (c.st.j + 1)
        (fun a => pure ⟨c.st.x, c.st.ν, c.st.j, a, c.st.aLo, c.st.u, .qLo⟩) := by
      rw [est_step_eq]; unfold estStep; rw [hpc]
    rw [advance_query hs, apply_st]
    exact ⟨hx, hν, hj, fun _ => by dsimp only [ch_pure_val]; rw [hx],
      fun h => by simp [ch_pure_val] at h, fun h => by simp [ch_pure_val] at h⟩
  | .qLo =>
    by_cases hx0 : c.st.x = 0
    · have hs : (estimatePMF w).step c.st =
          .compute (pure ⟨c.st.x, c.st.ν, c.st.j, c.st.aHi, 0, c.st.u, .test⟩) := by
        rw [est_step_eq]; unfold estStep; rw [hpc]; simp only [hx0, ↓reduceIte]
      rw [advance_compute hs, apply_st]
      refine ⟨hx, hν, hj, fun h => by simp [ch_pure_val] at h,
        fun _ => ⟨hqlo hpc, ?_⟩, fun h => by simp [ch_pure_val] at h⟩
      dsimp only [ch_pure_val]; rw [← hx, if_pos hx0]
    · have hs : (estimatePMF w).step c.st = .query (c.st.x - 1) (c.st.j + 1)
          (fun a => pure ⟨c.st.x, c.st.ν, c.st.j, c.st.aHi, a, c.st.u, .test⟩) := by
        rw [est_step_eq]; unfold estStep; rw [hpc]; simp only [hx0, ↓reduceIte]
      rw [advance_query hs, apply_st]
      refine ⟨hx, hν, hj, fun h => by simp [ch_pure_val] at h,
        fun _ => ⟨hqlo hpc, ?_⟩, fun h => by simp [ch_pure_val] at h⟩
      dsimp only [ch_pure_val]; rw [← hx, if_neg hx0]
  | .test =>
    obtain ⟨hHi, hLo⟩ := htest hpc
    have hs : (estimatePMF w).step c.st = .compute (do
        let d ← subZ w c.st.aHi c.st.aLo
        let u ← subZ w d 2
        let lhs ← mulZ w 4 c.st.ν
        let ok ← leZ w lhs u
        pure (if ok then { c.st with u := u, pc := .done } else
          { c.st with j := c.st.j + 1, pc := .qHi })) := by
      rw [est_step_eq]; unfold estStep; rw [hpc]
    rw [advance_compute hs, apply_st]
    simp only [ch_bind_val, subZ_val, mulZ_val, ch_pure_val]
    split_ifs with hok
    · simp only [leZ_val, decide_eq_true_eq, hν] at hok
      refine ⟨hx, hν, hj, fun h => by simp at h, fun h => by simp at h, fun _ => ?_⟩
      dsimp only; push_cast at hok; omega
    · simp only [leZ_val, decide_eq_true_eq, hν] at hok
      refine ⟨hx, hν, Or.inr ?_, fun h => by simp at h, fun h => by simp at h,
        fun h => by simp at h⟩
      dsimp only
      exact est_test_fail hO x c.st.j c.st.aHi c.st.aLo hHi hLo (by push_cast at hok ⊢; exact hok)
  | .done =>
    have hs : (estimatePMF w).step c.st = .halt := by
      rw [est_step_eq]; unfold estStep; rw [hpc]
    rw [advance_halt hs]
    exact ⟨hx, hν, hj, hqlo, htest, hdone⟩
lemma est_inv_all (w : ℕ) {O : CDFOracle} (hO : O.Valid) (ω : ℕ → Bool) (x n : ℕ) :
    InvE O x ((estimatePMF w).iter O.toOracleAccess w ω (EstState.init x 1) n).st := by
  induction n with
  | zero => exact est_inv_init O x
  | succ n ih => rw [iter_succ]; exact est_inv_step w hO ω x _ ih
lemma est_halt_iff (w : ℕ) (e : EstState) : ((estimatePMF w).step e).isHalt = true ↔ e.pc = .done := by
  rw [est_step_eq]; unfold estStep
  cases hpc : e.pc
  · simp [Action.isHalt]
  · by_cases h : e.x = 0 <;> simp [h, Action.isHalt]
  · simp [Action.isHalt]
  · simp [Action.isHalt]
lemma est_final (w : ℕ) {O : CDFOracle} (hO : O.Valid) (ω : ℕ → Bool) (x : ℕ)
    (hx : 0 < pmf O.F x) {ce : Config EstState}
    (hrun : (estimatePMF w).run O.toOracleAccess w ω (EstState.init x 1) = some ce)
    (hest : ce.st.estimate ≤ pmf O.F x) :
    ce.st.pc = .done ∧ ce.st.x = x ∧ ce.st.ν = 1 ∧ 4 ≤ ce.st.u ∧ ce.st.u ≤ 16 ∧
      (2 : ℝ) ^ (ce.st.j + 1) * pmf O.F x ≤ 16 := by
  obtain ⟨N, hcN, hHN, -⟩ := run_some _ _ _ _ _ hrun
  have hinv := est_inv_all w hO ω x N
  rw [hcN] at hinv
  have hdone : ce.st.pc = .done := (est_halt_iff w _).1 (by rw [← hcN]; exact hHN)
  have hu := hinv.hdone hdone
  have hp1 := pmf_le_one hO.cdf x
  have hj : (2 : ℝ) ^ (ce.st.j + 1) * pmf O.F x ≤ 16 := by
    rcases hinv.hj with h0 | h0
    · rw [h0]; norm_num; linarith
    · rw [pow_succ]; nlinarith
  refine ⟨hdone, hinv.hx, hinv.hν, hu, ?_, hj⟩
  unfold EstState.estimate at hest
  have h2 : (0 : ℝ) < 2 ^ (ce.st.j + 1) := by positivity
  rw [div_le_iff₀ h2] at hest
  have : (ce.st.u : ℝ) ≤ 16 := by nlinarith
  exact_mod_cast this
end F16
end OnlineRealSampling.Exact
namespace OnlineRealSampling.Exact
namespace F16
variable {w : ℕ}
lemma gc_dite {α : Type} {k B : ℕ} {c : Prop} [Decidable c] {x y : Charged α}
    (hx : c → GC w k B x) (hy : ¬ c → GC w k B y) : GC w k B (if c then x else y) := by
  split_ifs with h
  · exact hx h
  · exact hy h
lemma gc_ceilLog2Ratio (A B : ℤ) (L : ℕ) (hA : bitLen A ≤ L) (hB : bitLen B ≤ L) :
    GC w 4 L (ceilLog2Ratio w A B) := by
  unfold ceilLog2Ratio
  refine gc_bind1 (k := 3) (gc_bitLengthZ _) ?_
  refine gc_bind1 (k := 2) (gc_bitLengthZ _) ?_
  dsimp only
  refine gc_dite (fun h => ?_) (fun h => ?_)
  · refine gc_bind1 (k := 1) (gc_shlZ ?_) (gc_bind1 (k := 0) (gc_leZ hA ?_) (gc_pure _))
    · simp only [bitLengthZ_val] at h ⊢
      refine le_trans (bitLen_mul_pow2 _ _) ?_
      omega
    · simp only [shlZ_val, bitLengthZ_val] at h ⊢
      refine le_trans (bitLen_mul_pow2 _ _) ?_
      omega
  · refine gc_bind1 (k := 1) (gc_shlZ ?_) (gc_bind1 (k := 0) (gc_leZ ?_ hB) (gc_pure _))
    · simp only [bitLengthZ_val] at h ⊢
      refine le_trans (bitLen_mul_pow2 _ _) ?_
      omega
    · simp only [shlZ_val, bitLengthZ_val] at h ⊢
      refine le_trans (bitLen_mul_pow2 _ _) ?_
      omega
lemma ceilLog2Ratio_M (M : ℕ) (hM : 1 ≤ M) :
    0 ≤ (ceilLog2Ratio w (M : ℤ) 1).val ∧
      2 ^ ((ceilLog2Ratio w (M : ℤ) 1).val.toNat) < 2 * M := by
  have hs : 1 ≤ Nat.size M := Nat.size_pos.2 hM
  have h1 : 2 ^ (Nat.size M - 1) ≤ M := Nat.lt_size.1 (by omega)
  have h2 : M < 2 ^ Nat.size M := Nat.lt_size_self M
  have hb1 : bitLen (1 : ℤ) = 1 := by decide
  have hbM : bitLen (M : ℤ) = Nat.size M := bitLen_natCast M
  unfold ceilLog2Ratio
  simp only [ch_bind_val, bitLengthZ_val, ch_pure_val, hb1, hbM, Nat.cast_one]
  have he : (0 : ℤ) ≤ (Nat.size M : ℤ) - 1 := by omega
  rw [if_pos he]
  simp only [ch_bind_val, shlZ_val]
  have ht : ((Nat.size M : ℤ) - 1).toNat = Nat.size M - 1 := by omega
  split_ifs with hok
  · simp only [ch_pure_val]; rw [ht]; constructor
    · omega
    · omega
  · simp only [leZ_val, decide_eq_true_eq, not_le, ht] at hok
    have : ((Nat.size M : ℤ) - 1 + 1).toNat = Nat.size M := by omega
    simp only [ch_pure_val]; rw [this]
    refine ⟨by omega, ?_⟩
    have h3 : (2 ^ (Nat.size M - 1) : ℤ) < M := by simpa using hok
    have h4 : 2 ^ Nat.size M = 2 * 2 ^ (Nat.size M - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h5 : 2 ^ (Nat.size M - 1) < M := by exact_mod_cast h3
    omega
def recE (Z M Δ X r bs : ℕ) (e : EstState) : RecState :=
  ⟨Z, M, Δ, X, r, bs, e, 0, 0, 0, 0, 0, 0, 0, 0, 1, .est⟩
lemma rec_step_eq (w : ℕ) (s : RecState) : (recycle w).step s = recStep w s := rfl
lemma rec_step_est (Z M Δ X r bs : ℕ) (e : EstState) (hne : estStep w e ≠ .halt) :
    (recycle w).step (recE Z M Δ X r bs e) = (estStep w e).lift (recE Z M Δ X r bs) := by
  rw [rec_step_eq]
  cases h : estStep w e with
  | halt => exact absurd h hne
  | _ => simp only [recStep, recE, h]; rfl
def CRel {σ τ : Type} (f : σ → τ) (c : Config σ) (d : Config τ) : Prop :=
  d.st = f c.st ∧ d.pos = c.pos ∧ d.time = c.time ∧ d.calls = c.calls ∧ d.ops = c.ops
lemma crel_adv {σ τ : Type} (A : Machine σ) (B : Machine τ) (f : σ → τ) (O : OracleAccess)
    (ω : ℕ → Bool) (c : Config σ) (d : Config τ) (h : CRel f c d)
    (hB : B.step d.st = (A.step c.st).lift f) :
    CRel f (A.advance O w ω c) (B.advance O w ω d) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold Machine.advance
  rw [hB]
  cases A.step c.st with
  | halt => simp only [Action.lift]; exact ⟨h1, h2, h3, h4, h5⟩
  | compute nx =>
    simp only [Action.lift]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp [Config.apply, Charged.mapVal, h2, h3, h4, h5]
  | coin nx =>
    simp only [Action.lift]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Config.apply, Charged.mapVal, h2, h3, h4, h5]
  | coins m nx =>
    simp only [Action.lift]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Config.apply, Charged.mapVal, h2, h3, h4, h5]
  | query x k nx =>
    simp only [Action.lift]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp [Config.apply, Charged.mapVal, h2, h3, h4, h5]
lemma isHalt_eq {σ : Type} {a : Action σ} (h : a.isHalt = true) : a = .halt := by
  cases a <;> simp [Action.isHalt] at h ⊢
lemma rec_sim (O : OracleAccess) (ω : ℕ → Bool) (Z M Δ X r bs : ℕ) (N : ℕ)
    (hlt : ∀ n < N, ¬ (estimatePMF w).HaltsBy O w ω (EstState.init X 1) n) :
    ∀ n ≤ N, CRel (recE Z M Δ X r bs) ((estimatePMF w).iter O w ω (EstState.init X 1) n)
      ((recycle w).iter O w ω (RecState.init Z M Δ X r bs) n) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro hn
    have h := ih (by omega)
    rw [iter_succ, iter_succ]
    refine crel_adv _ _ _ O ω _ _ h ?_
    rw [h.1]
    refine rec_step_est Z M Δ X r bs _ ?_
    intro hh
    apply hlt n (by omega)
    show ((estimatePMF w).step _).isHalt = true
    rw [est_step_eq, hh]; rfl
def RKeep (s s' : RecState) : Prop :=
  s'.Z = s.Z ∧ s'.M = s.M ∧ s'.Δ = s.Δ ∧ s'.X = s.X ∧ s'.r = s.r ∧ s'.est = s.est
lemma RKeep.trans {s1 s2 s3 : RecState} (h1 : RKeep s1 s2) (h2 : RKeep s2 s3) : RKeep s1 s3 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩
section Steps
variable (O : OracleAccess) (ω : ℕ → Bool) (d : Config RecState)
lemma rec_s1 (hpc : d.st.pc = .est) (hh : estStep w d.st.est = .halt) :
    let d' := (recycle w).advance O w ω d
    d'.st.pc = .setS ∧ RKeep d.st d'.st ∧ d'.st.bs = d.st.bs ∧ d'.time = d.time + 1 ∧
      d'.calls = d.calls ∧ d'.ops = d.ops ∧ d'.pos = d.pos := by
  have hs : (recycle w).step d.st = .compute (pure { d.st with pc := .setS }) := by
    rw [rec_step_eq]; unfold recStep; rw [hpc]; dsimp only; rw [hh]
  rw [advance_compute hs]
  exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
lemma rec_s2 (hpc : d.st.pc = .setS) (L : ℕ)
    (hA : bitLen ((d.st.Δ : ℤ) * 2 ^ (d.st.est.j + 1)) ≤ L)
    (hB : bitLen ((d.st.M : ℤ) * d.st.est.u) ≤ L) (hM : bitLen (d.st.M : ℤ) ≤ L)
    (hu : bitLen d.st.est.u ≤ L) (h1 : 1 ≤ L) :
    let d' := (recycle w).advance O w ω d
    d'.st.pc = .read ∧ RKeep d.st d'.st ∧ d'.st.bs = d.st.bs ∧
      d'.st.sv = ((ceilLog2Ratio w ((d.st.Δ : ℤ) * 2 ^ (d.st.est.j + 1))
        ((d.st.M : ℤ) * d.st.est.u)).val - 2).toNat ∧
      d'.st.κ = d'.st.sv + (ceilLog2Ratio w (d.st.M : ℤ) 1).val.toNat ∧
      (d'.time : ℝ) ≤ d.time + 1 + 10 * gB w L ∧
      d'.calls = d.calls ∧ d'.ops ≤ d.ops + 10 ∧ d'.pos = d.pos := by
  have hs : (recycle w).step d.st = .compute (do
      let A ← shlZ w d.st.Δ (d.st.est.j + 1)
      let B ← mulZ w d.st.M d.st.est.u
      let e ← ceilLog2Ratio w A B
      let cm ← ceilLog2Ratio w d.st.M 1
      pure { d.st with sv := (e - 2).toNat, κ := (e - 2).toNat + cm.toNat, pc := .read }) := by
    rw [rec_step_eq]; unfold recStep; rw [hpc]
  have hgc : GC w 10 L (do
      let A ← shlZ w d.st.Δ (d.st.est.j + 1)
      let B ← mulZ w d.st.M d.st.est.u
      let e ← ceilLog2Ratio w A B
      let cm ← ceilLog2Ratio w d.st.M 1
      pure ({ d.st with sv := (e - 2).toNat, κ := (e - 2).toNat + cm.toNat, pc := .read } :
        RecState)) := by
    refine gc_bind1 (k := 9) (gc_shlZ hA) ?_
    refine gc_bind1 (k := 8) (gc_mulZ hM hu) ?_
    refine gc_mono (k := 4 + 4) (by norm_num) le_rfl (gc_bind (gc_ceilLog2Ratio _ _ L hA hB) ?_)
    exact gc_mono (k := 4 + 0) le_rfl le_rfl
      (gc_bind (gc_ceilLog2Ratio _ _ L hM (le_trans bl_one h1)) (gc_pure _))
  rw [advance_compute hs]
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, ?_, rfl, ?_, rfl⟩
  · have := time_le_of_gc (recycle w) d _ 0 0 0 hgc
    push_cast at this; linarith
  · rw [apply_ops]; have := hgc.ops; omega
lemma bitsValue_lt (ω : ℕ → Bool) (s m : ℕ) : bitsValue ω s m < 2 ^ m := by
  have h1 : bitsValue ω s m ≤ ∑ j ∈ Finset.range m, 2 ^ (m - 1 - j) := by
    unfold bitsValue
    refine Finset.sum_le_sum (fun j _ => ?_)
    split_ifs <;> simp
  have h2 : ∀ m : ℕ, ∑ j ∈ Finset.range m, 2 ^ (m - 1 - j) < 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ']
      have : ∑ j ∈ Finset.range m, 2 ^ (m + 1 - 1 - (j + 1)) =
          ∑ j ∈ Finset.range m, 2 ^ (m - 1 - j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        congr 1; omega
      rw [this, pow_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_zero]
      omega
  exact lt_of_le_of_lt h1 (h2 m)
lemma rec_s3 (hpc : d.st.pc = .read) (L : ℕ) (hL : d.st.sv ≤ L)
    (hbs : d.st.bs < 2 ^ d.st.r) :
    let d' := (recycle w).advance O w ω d
    d'.st.pc = .qLo ∧ RKeep d.st d'.st ∧ d'.st.sv = d.st.sv ∧ d'.st.κ = d.st.κ ∧
      (d.st.r ≤ d.st.sv → d'.st.bs < 2 ^ d.st.sv) ∧ (d.st.sv < d.st.r → d'.st.bs = d.st.bs) ∧
      (d'.time : ℝ) ≤ d.time + 2 + ((d.st.sv / w : ℕ) : ℝ) + 2 * gB w L ∧
      d'.calls = d.calls ∧ d'.ops ≤ d.ops + 2 := by
  by_cases hr : d.st.r < d.st.sv
  · have hs : (recycle w).step d.st = .coins (d.st.sv - d.st.r) (fun v => do
        let b1 ← shlZ w d.st.bs (d.st.sv - d.st.r)
        let b2 ← addZ w b1 v
        pure { d.st with bs := b2.toNat, pc := .qLo }) := by
      rw [rec_step_eq]; unfold recStep; rw [hpc]; simp only [hr, ↓reduceIte]
    rw [advance_coins hs]
    set v := bitsValue ω d.pos (d.st.sv - d.st.r) with hv
    have hvlt : v < 2 ^ (d.st.sv - d.st.r) := bitsValue_lt _ _ _
    have hpw : 2 ^ d.st.sv = 2 ^ d.st.r * 2 ^ (d.st.sv - d.st.r) := by
      rw [← pow_add]; congr 1; omega
    have hb1 : d.st.bs * 2 ^ (d.st.sv - d.st.r) + v < 2 ^ d.st.sv := by
      rw [hpw]
      have : d.st.bs * 2 ^ (d.st.sv - d.st.r) + v < (d.st.bs + 1) * 2 ^ (d.st.sv - d.st.r) := by
        rw [add_mul, one_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hbs)
    have e1 : bitLen ((d.st.bs : ℤ) * 2 ^ (d.st.sv - d.st.r)) ≤ L := by
      rw [show ((d.st.bs : ℤ) * 2 ^ (d.st.sv - d.st.r)) = ((d.st.bs * 2 ^ (d.st.sv - d.st.r) : ℕ) : ℤ)
        by push_cast; ring, bitLen_natCast, Nat.size_le]
      exact lt_of_le_of_lt (by omega) (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by norm_num) hL))
    have e2 : bitLen (v : ℤ) ≤ L := by
      rw [bitLen_natCast, Nat.size_le]
      exact lt_of_lt_of_le hvlt (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hgc : GC w 2 L (do
        let b1 ← shlZ w d.st.bs (d.st.sv - d.st.r)
        let b2 ← addZ w b1 (v : ℤ)
        pure ({ d.st with bs := b2.toNat, pc := .qLo } : RecState)) :=
      gc_bind1 (k := 1) (gc_shlZ e1) (gc_bind1 (k := 0) (gc_addZ e1 e2) (gc_pure _))
    refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ => ?_, fun h => by omega, ?_,
      rfl, ?_⟩
    · show (((d.st.bs : ℤ) * 2 ^ (d.st.sv - d.st.r) + (v : ℤ)).toNat) < 2 ^ d.st.sv
      have : ((d.st.bs : ℤ) * 2 ^ (d.st.sv - d.st.r) + (v : ℤ)).toNat =
          d.st.bs * 2 ^ (d.st.sv - d.st.r) + v := by
        rw [show ((d.st.bs : ℤ) * 2 ^ (d.st.sv - d.st.r) + (v : ℤ)) =
          ((d.st.bs * 2 ^ (d.st.sv - d.st.r) + v : ℕ) : ℤ) by push_cast; ring]
        exact Int.toNat_natCast _
      rw [this]; exact hb1
    · have := time_le_of_gc (recycle w) d _ (d.st.sv - d.st.r) ((d.st.sv - d.st.r) / w + 1) 0 hgc
      have h2 : ((d.st.sv - d.st.r) / w : ℕ) ≤ d.st.sv / w :=
        Nat.div_le_div_right (by omega)
      have h3 : (((d.st.sv - d.st.r) / w : ℕ) : ℝ) ≤ ((d.st.sv / w : ℕ) : ℝ) := by
        exact_mod_cast h2
      push_cast at this h3 ⊢; linarith
    · rw [apply_ops]; have := hgc.ops; omega
  · have hs : (recycle w).step d.st = .compute (pure { d.st with pc := .qLo }) := by
      rw [rec_step_eq]; unfold recStep; rw [hpc]; simp only [hr, ↓reduceIte]
    rw [advance_compute hs]
    refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, fun h => ?_, fun _ => rfl, ?_,
      rfl, ?_⟩
    · show d.st.bs < 2 ^ d.st.sv
      have : d.st.r = d.st.sv := by omega
      rw [← this]; exact hbs
    · rw [apply_time]
      have : (0 : ℝ) ≤ 2 * gB w L := by positivity
      have : (0 : ℝ) ≤ ((d.st.sv / w : ℕ) : ℝ) := by positivity
      push_cast; simp only [ch_pure_led, Ledger.zero]; push_cast; linarith
    · rw [apply_ops]; simp only [ch_pure_led, Ledger.zero]; omega
lemma rec_s4 (hφ : ∀ x k, 0 ≤ O.φ x k ∧ O.φ x k ≤ 2 ^ k) (hpc : d.st.pc = .qLo) :
    let d' := (recycle w).advance O w ω d
    d'.st.pc = .qHi ∧ RKeep d.st d'.st ∧ d'.st.sv = d.st.sv ∧ d'.st.κ = d.st.κ ∧
      d'.st.bs = d.st.bs ∧ 0 ≤ d'.st.aLo ∧ d'.st.aLo ≤ 2 ^ (d.st.κ + 1) ∧
      (d'.time : ℝ) ≤ d.time + 2 + O.cost (d.st.X - 1) (d.st.κ + 1) ∧
      d'.calls ≤ d.calls + 1 ∧ d'.ops = d.ops := by
  by_cases hx : d.st.X = 0
  · have hs : (recycle w).step d.st = .compute (pure { d.st with aLo := 0, pc := .qHi }) := by
      rw [rec_step_eq]; unfold recStep; rw [hpc]; simp only [hx, ↓reduceIte]
    rw [advance_compute hs]
    refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, le_rfl, by positivity, ?_,
      by rw [apply_calls]; omega, by rw [apply_ops]; rfl⟩
    rw [apply_time]; simp only [ch_pure_led, Ledger.zero]; push_cast
    linarith [(Nat.cast_nonneg (O.cost (d.st.X - 1) (d.st.κ + 1)) : (0:ℝ) ≤ _)]
  · have hs : (recycle w).step d.st = .query (d.st.X - 1) (d.st.κ + 1)
        (fun a => pure { d.st with aLo := a, pc := .qHi }) := by
      rw [rec_step_eq]; unfold recStep; rw [hpc]; simp only [hx, ↓reduceIte]
    rw [advance_query hs]
    refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, (hφ _ _).1, (hφ _ _).2, ?_,
      by rw [apply_calls], by rw [apply_ops]; rfl⟩
    rw [apply_time]; simp only [ch_pure_led, Ledger.zero]; push_cast; linarith
lemma rec_s5 (hφ : ∀ x k, 0 ≤ O.φ x k ∧ O.φ x k ≤ 2 ^ k) (hpc : d.st.pc = .qHi) :
    let d' := (recycle w).advance O w ω d
    d'.st.pc = .final ∧ RKeep d.st d'.st ∧ d'.st.sv = d.st.sv ∧ d'.st.κ = d.st.κ ∧
      d'.st.bs = d.st.bs ∧ d'.st.aLo = d.st.aLo ∧ 0 ≤ d'.st.aHi ∧
      d'.st.aHi ≤ 2 ^ (d.st.κ + 1) ∧
      (d'.time : ℝ) ≤ d.time + 2 + O.cost d.st.X (d.st.κ + 1) ∧
      d'.calls ≤ d.calls + 1 ∧ d'.ops = d.ops := by
  have hs : (recycle w).step d.st = .query d.st.X (d.st.κ + 1)
      (fun a => pure { d.st with aHi := a, pc := .final }) := by
    rw [rec_step_eq]; unfold recStep; rw [hpc]
  rw [advance_query hs]
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, (hφ _ _).1, (hφ _ _).2, ?_,
    by rw [apply_calls], by rw [apply_ops]; rfl⟩
  rw [apply_time]; simp only [ch_pure_led, Ledger.zero]; push_cast; linarith
end Steps
end F16
end OnlineRealSampling.Exact
namespace OnlineRealSampling.Exact
namespace F16
variable {w : ℕ}
def recFinal (w : ℕ) (s : RecState) : Charged RecState := do
  let den ← pow2 w (s.κ + 1)
  let sm ← shlZ w s.M s.sv
  let lo1 ← addZ w s.aLo 1
  let nlo ← mulZ w sm lo1
  let um ← cdivZ w nlo den
  let hi1 ← subZ w s.aHi 1
  let nhi ← mulZ w sm hi1
  let up ← fdivZ w nhi den
  let zs ← shlZ w s.Z s.sv
  let low ← if s.r ≤ s.sv then pure (s.bs : ℤ) else shrZ w s.bs (s.r - s.sv)
  let v ← addZ w zs low
  let c1 ← leZ w um v
  let c2 ← ltZ w v up
  if c1 && c2 then do
    let z' ← subZ w v um
    let m' ← subZ w up um
    pure { s with Um := um, Up := up, V := v, Z' := z'.toNat, M' := m'.toNat, pc := .done }
  else pure { s with Um := um, Up := up, V := v, Z' := 0, M' := 1, pc := .done }
lemma bl_of_bounds {a : ℤ} {k : ℕ} (h0 : 0 ≤ a) (h1 : a ≤ 2 ^ k) : bitLen a ≤ k + 1 :=
  bitLen_lt_of_lt h0 (by rw [pow_succ]; linarith [pow_pos (show (0:ℤ) < 2 by norm_num) k])
lemma gc_recFinal (s : RecState) (S : ℕ) (hκ : s.κ + 1 ≤ S)
    (hsm : bitLen ((s.M : ℤ) * 2 ^ s.sv) ≤ S) (hzs : bitLen ((s.Z : ℤ) * 2 ^ s.sv) ≤ S)
    (haLo : bitLen s.aLo ≤ S + 1) (haHi : bitLen s.aHi ≤ S + 1)
    (hlow1 : s.r ≤ s.sv → bitLen (s.bs : ℤ) ≤ S)
    (hlow2 : s.sv < s.r → bitLen (Int.fdiv (s.bs : ℤ) (2 ^ (s.r - s.sv))) ≤ S) :
    GC w 15 (2 * S + 8) (recFinal w s) := by
  have hden : bitLen ((2 : ℤ) ^ (s.κ + 1)) ≤ S + 1 := le_trans (bl_pow2 _) (by omega)
  unfold recFinal
  refine gc_bind1 (k := 14) (gc_pow2 (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hden (by omega))) ?_
  refine gc_bind1 (k := 13) (gc_shlZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hsm (by omega))) ?_
  refine gc_bind1 (k := 12) (gc_addZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma haLo (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma bl_one (by omega))) ?_
  refine gc_bind1 (k := 11) (gc_mulZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hsm (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_add haLo bl_one) (by omega))) ?_
  refine gc_bind1 (k := 10) (gc_cdivZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_mul hsm (bl_add haLo bl_one)) (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hden (by omega))) ?_
  refine gc_bind1 (k := 9) (gc_subZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma haHi (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma bl_one (by omega))) ?_
  refine gc_bind1 (k := 8) (gc_mulZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hsm (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_sub haHi bl_one) (by omega))) ?_
  refine gc_bind1 (k := 7) (gc_fdivZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_mul hsm (bl_sub haHi bl_one)) (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hden (by omega))) ?_
  refine gc_bind1 (k := 6) (gc_shlZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hzs (by omega))) ?_
  by_cases hr : s.r ≤ s.sv
  · have hb := hlow1 hr
    simp only [hr, ↓reduceIte]
    refine gc_bind1 (k := 5) (gc_pure _) ?_
    refine gc_bind1 (k := 4) (gc_addZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hzs (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hb (by omega))) ?_
    refine gc_bind1 (k := 3) (gc_leZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_cdiv2 (bl_mul hsm (bl_add haLo bl_one))) (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_add hzs hb) (by omega))) ?_
    refine gc_bind1 (k := 2) (gc_ltZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_add hzs hb) (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_fdiv (bl_mul hsm (bl_sub haHi bl_one))) (by omega))) ?_
    refine gc_ite ?_ (gc_pure _)
    refine gc_bind1 (k := 1) (gc_subZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_add hzs hb) (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_cdiv2 (bl_mul hsm (bl_add haLo bl_one))) (by omega))) ?_
    exact gc_bind1 (k := 0) (gc_subZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_fdiv (bl_mul hsm (bl_sub haHi bl_one))) (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_cdiv2 (bl_mul hsm (bl_add haLo bl_one))) (by omega))) (gc_pure _)
  · have hb := hlow2 (by omega)
    simp only [hr, ↓reduceIte]
    refine gc_bind1 (k := 5) (gc_shrZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hb (by omega))) ?_
    refine gc_bind1 (k := 4) (gc_addZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hzs (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma hb (by omega))) ?_
    refine gc_bind1 (k := 3) (gc_leZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_cdiv2 (bl_mul hsm (bl_add haLo bl_one))) (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_add hzs hb) (by omega))) ?_
    refine gc_bind1 (k := 2) (gc_ltZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_add hzs hb) (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_fdiv (bl_mul hsm (bl_sub haHi bl_one))) (by omega))) ?_
    refine gc_ite ?_ (gc_pure _)
    refine gc_bind1 (k := 1) (gc_subZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_add hzs hb) (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_cdiv2 (bl_mul hsm (bl_add haLo bl_one))) (by omega))) ?_
    exact gc_bind1 (k := 0) (gc_subZ (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_fdiv (bl_mul hsm (bl_sub haHi bl_one))) (by omega)) (by (try simp only [pow2_val, addZ_val, subZ_val, mulZ_val, shlZ_val, shrZ_val, fdivZ_val, cdivZ_val, bitLengthZ_val, ch_pure_val]); exact blc_lemma (bl_cdiv2 (bl_mul hsm (bl_add haLo bl_one))) (by omega))) (gc_pure _)
lemma recFinal_val (s : RecState) :
    (recFinal w s).val.pc = .done ∧ RKeep s (recFinal w s).val ∧ (recFinal w s).val.sv = s.sv := by
  unfold recFinal
  simp only [ch_bind_val, ch_ite_val, ch_pure_val]
  split_ifs <;> exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
lemma rec_s6 (O : OracleAccess) (ω : ℕ → Bool) (d : Config RecState) (hpc : d.st.pc = .final)
    (S : ℕ) (hκ : d.st.κ + 1 ≤ S)
    (hsm : bitLen ((d.st.M : ℤ) * 2 ^ d.st.sv) ≤ S) (hzs : bitLen ((d.st.Z : ℤ) * 2 ^ d.st.sv) ≤ S)
    (haLo : bitLen d.st.aLo ≤ S + 1) (haHi : bitLen d.st.aHi ≤ S + 1)
    (hlow1 : d.st.r ≤ d.st.sv → bitLen (d.st.bs : ℤ) ≤ S)
    (hlow2 : d.st.sv < d.st.r → bitLen (Int.fdiv (d.st.bs : ℤ) (2 ^ (d.st.r - d.st.sv))) ≤ S) :
    let d' := (recycle w).advance O w ω d
    d'.st.pc = .done ∧ RKeep d.st d'.st ∧ d'.st.sv = d.st.sv ∧
      (d'.time : ℝ) ≤ d.time + 1 + 15 * gB w (2 * S + 8) ∧ d'.calls = d.calls ∧
      d'.ops ≤ d.ops + 15 := by
  have hs : (recycle w).step d.st = .compute (recFinal w d.st) := by
    rw [rec_step_eq]; unfold recStep; rw [hpc]; rfl
  have hgc := gc_recFinal (w := w) d.st S hκ hsm hzs haLo haHi hlow1 hlow2
  obtain ⟨v1, v2, v3⟩ := recFinal_val (w := w) d.st
  rw [advance_compute hs]
  refine ⟨v1, v2, v3, ?_, by rw [apply_calls]; rfl, ?_⟩
  · have := time_le_of_gc (recycle w) d _ 0 0 0 hgc
    push_cast at this; linarith
  · rw [apply_ops]; have := hgc.ops; omega
lemma div_le_lin (w : ℕ) (hw : 1 ≤ w) (a b L : ℕ) : (a * L + b) / w ≤ a * (L / w) + a + b := by
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have h1 : L < w * (L / w + 1) := by
    have := Nat.lt_div_mul_add (a := L) (b := w) (by omega)
    rw [Nat.mul_comm] at this; linarith
  have h2 : a * L ≤ a * (w * (L / w + 1)) := Nat.mul_le_mul_left _ h1.le
  have h3 : b ≤ b * w := Nat.le_mul_of_pos_right _ (by omega)
  nlinarith
lemma gB_le_arith (w : ℕ) (hw : 1 ≤ w) (a b L B N : ℕ) (hB : B ≤ a * L + b)
    (hL : L ≤ Nat.size N) : gB w B ≤ (a + b + 2) ^ 2 * arithCost w N := by
  unfold gB arithCost limbs
  rw [bitLen_natCast]
  have h1 : B / w ≤ a * (L / w) + a + b :=
    le_trans (Nat.div_le_div_right hB) (div_le_lin w hw a b L)
  have h2 : L / w ≤ Nat.size N / w := Nat.div_le_div_right hL
  have h4 : a * (L / w) ≤ a * (Nat.size N / w) := Nat.mul_le_mul_left _ h2
  have h3 : B / w + 2 ≤ (a + b + 2) * (Nat.size N / w + 1 + 1) := by
    have e : (a + b + 2) * (Nat.size N / w + 1 + 1) =
        a * (Nat.size N / w) + (b + 2) * (Nat.size N / w) + 2 * (a + b + 2) := by ring
    rw [e]; omega
  calc (B / w + 2) ^ 2 ≤ ((a + b + 2) * (Nat.size N / w + 1 + 1)) ^ 2 := Nat.pow_le_pow_left h3 2
    _ = (a + b + 2) ^ 2 * (Nat.size N / w + 1 + 1) ^ 2 := by ring
lemma four_le_arith (w N : ℕ) : 4 ≤ arithCost w N := by
  unfold arithCost
  have : 1 ≤ limbs w N := by unfold limbs; exact Nat.le_add_left 1 _
  nlinarith
end F16
end OnlineRealSampling.Exact
namespace OnlineRealSampling.Exact
namespace F16
lemma cost_le_C {w : ℕ} {O : OracleAccess} {C : ℝ → ℝ → ℝ} (hC : CostBound w O C) (x : ℝ)
    (hx : 0 ≤ x) (ν : ℝ) (hν : 1 ≤ ν) (i k : ℕ) (hi : (i : ℝ) ≤ x)
    (hk : (k : ℤ) ≤ ⌈lg ν⌉) : (O.cost i (k + 1) : ℝ) ≤ C x ν := by
  refine hC.eval_le x ν hx hν i (k + 1) ?_ ?_
  · have := Int.le_ceil x
    have h2 : ((i : ℤ) : ℝ) ≤ (⌈x⌉ : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  · push_cast; omega
lemma le_ceil_lg_of_pow_lt (k : ℕ) (ν : ℝ) (h : (2 : ℝ) ^ k < ν) : (k : ℤ) ≤ ⌈lg ν⌉ := by
  have hν : 0 < ν := lt_trans (by positivity) h
  have h1 : (k : ℝ) < lg ν := by
    unfold lg
    rw [Real.lt_logb_iff_rpow_lt one_lt_two hν, Real.rpow_natCast]; exact h
  have h2 := Int.le_ceil (lg ν)
  have : ((k : ℤ) : ℝ) ≤ (⌈lg ν⌉ : ℝ) := by push_cast; linarith
  exact_mod_cast this
lemma lg_two_pow (k : ℕ) : lg ((2 : ℝ) ^ k) = k := by
  unfold lg
  rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
lemma le_ceil_lg_pow (k : ℕ) : (k : ℤ) ≤ ⌈lg ((2 : ℝ) ^ k)⌉ := by
  rw [lg_two_pow]; simp
lemma arith_le_C {w : ℕ} {O : OracleAccess} {C : ℝ → ℝ → ℝ} (hC : CostBound w O C) (x : ℕ)
    (ν : ℝ) (hν : 1 ≤ ν) : (arithCost w (max x ⌈ν⌉₊) : ℝ) ≤ C x ν := by
  have := hC.arith_le x ν (Nat.cast_nonneg _) hν
  rwa [Nat.ceil_natCast] at this
lemma rec_halt_iff (w : ℕ) (s : RecState) :
    ((recycle w).step s).isHalt = true ↔ s.pc = .done := by
  rw [rec_step_eq]; unfold recStep
  cases hpc : s.pc
  · cases h : estStep w s.est <;> simp [Action.lift, Action.isHalt]
  · simp [Action.isHalt]
  · by_cases h : s.r < s.sv <;> simp [h, Action.isHalt]
  · by_cases h : s.X = 0 <;> simp [h, Action.isHalt]
  · simp [Action.isHalt]
  · simp [Action.isHalt]
  · simp [Action.isHalt]
lemma bl_fdiv_pow (bs r sv : ℕ) (h : bs < 2 ^ r) (hsr : sv ≤ r) :
    bitLen (Int.fdiv (bs : ℤ) (2 ^ (r - sv))) ≤ sv := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]
  rw [show ((bs : ℤ) / 2 ^ (r - sv)) = ((bs / 2 ^ (r - sv) : ℕ) : ℤ) by push_cast; rfl]
  rw [bitLen_natCast, Nat.size_le, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  rwa [show sv + (r - sv) = r by omega]
theorem rec_bound (w : ℕ) (hw : 1 ≤ w) (O : CDFOracle) (hO : O.Valid) (C : ℝ → ℝ → ℝ)
    (hC : CostBound w O.toOracleAccess C) (Z M Δ x r bs : ℕ) (hZM : Z < M) (hbs : bs < 2 ^ r)
    (hMΔ : M ≤ Δ) (hx : 0 < pmf O.F x) (ω : ℕ → Bool) {c2 : Config RecState}
    (hrun : (recycle w).run O.toOracleAccess w ω (RecState.init Z M Δ x r bs) = some c2)
    (hsv : (2 : ℝ) ^ c2.st.sv * M * pmf O.F x ≤ Δ) {ce : Config EstState}
    (hce : (estimatePMF w).run O.toOracleAccess w ω (EstState.init x 1) = some ce)
    (hest : ce.st.estimate ≤ pmf O.F x) :
    c2.calls ≤ ce.calls + 2 ∧ c2.ops ≤ ce.ops + 30 ∧
      (c2.time : ℝ) ≤ ce.time + 4000 * C x (2 * Δ / pmf O.F x) := by
  set p := pmf O.F x with hp
  have hp1 : p ≤ 1 := pmf_le_one hO.cdf x
  have hM1 : 1 ≤ M := by omega
  have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast le_trans hM1 hMΔ
  set ν := 2 * (Δ : ℝ) / p with hν
  have hνΔ : (Δ : ℝ) / p ≤ ν := by
    rw [hν, mul_div_assoc]; have : 0 ≤ (Δ : ℝ) / p := by positivity
    linarith
  have hΔν : (Δ : ℝ) ≤ Δ / p := by rw [le_div_iff₀ hx]; nlinarith
  have hν1 : 1 ≤ ν := by linarith
  set Nr := max x ⌈ν⌉₊ with hNr
  have hNrν : ν ≤ Nr := le_trans (Nat.le_ceil ν) (by exact_mod_cast le_max_right _ _)
  set S := Nat.size Nr with hS
  have hφ := phi_bounds hO
  obtain ⟨Ne, hceN, hHe, hlte⟩ := run_some _ _ _ _ _ hce
  obtain ⟨hfd, hfx, hfν, hfu4, hfu16, hfj⟩ := est_final w hO ω x hx hce hest
  have hhalt : estStep w ce.st = .halt := by unfold estStep; rw [hfd]
  set R := (recycle w).iter O.toOracleAccess w ω (RecState.init Z M Δ x r bs) with hR
  have hsim := rec_sim (w := w) O.toOracleAccess ω Z M Δ x r bs Ne hlte
  obtain ⟨q1, q2, q3, q4, q5⟩ := hsim Ne le_rfl
  rw [hceN] at q1 q2 q3 q4 q5
  have hiter : ∀ n, R (n + 1) = (recycle w).advance O.toOracleAccess w ω (R n) :=
    fun n => iter_succ _ _ _ _ _ _
  have hpc0 : (R Ne).st.pc = .est := by rw [q1]; rfl
  have hest0 : (R Ne).st.est = ce.st := by rw [q1]; rfl
  obtain ⟨p1, k1, b1, t1, c1, o1, -⟩ := rec_s1 (w := w) O.toOracleAccess ω (R Ne) hpc0
    (by rw [hest0]; exact hhalt)
  rw [← hiter] at p1 k1 b1 t1 c1 o1
  obtain ⟨k1Z, k1M, k1Δ, k1X, k1r, k1e⟩ := k1
  have f0Z : (R Ne).st.Z = Z := by rw [q1]; rfl
  have f0M : (R Ne).st.M = M := by rw [q1]; rfl
  have f0Δ : (R Ne).st.Δ = Δ := by rw [q1]; rfl
  have f0X : (R Ne).st.X = x := by rw [q1]; rfl
  have f0r : (R Ne).st.r = r := by rw [q1]; rfl
  have f0b : (R Ne).st.bs = bs := by rw [q1]; rfl
  set j := ce.st.j with hj
  set u := ce.st.u with hu
  have hΔj : Δ * 2 ^ (j + 1) ≤ 2 ^ 3 * Nr := by
    have h1 : (Δ : ℝ) * 2 ^ (j + 1) ≤ 8 * Nr := by
      have h2 : (Δ : ℝ) * 2 ^ (j + 1) * p ≤ 16 * Δ := by nlinarith
      have h3 : (Δ : ℝ) * 2 ^ (j + 1) ≤ 16 * Δ / p := by rw [le_div_iff₀ hx]; exact h2
      have h4 : 16 * (Δ : ℝ) / p = 8 * ν := by rw [hν]; ring
      linarith
    have : ((Δ * 2 ^ (j + 1) : ℕ) : ℝ) ≤ ((2 ^ 3 * Nr : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hMNr : M ≤ Nr := by
    have : (M : ℝ) ≤ Nr := by
      have : (M : ℝ) ≤ Δ := by exact_mod_cast hMΔ
      linarith
    exact_mod_cast this
  have blA : bitLen ((Δ : ℤ) * 2 ^ (j + 1)) ≤ S + 3 := by
    rw [show ((Δ : ℤ) * 2 ^ (j + 1)) = ((Δ * 2 ^ (j + 1) : ℕ) : ℤ) by push_cast; ring]
    exact bitLen_nat_le hΔj
  have blM : bitLen (M : ℤ) ≤ S := by
    rw [bitLen_natCast]; exact Nat.size_le_size hMNr
  have blu : bitLen u ≤ 5 := bitLen_lt_of_lt (by omega) (by norm_num; omega)
  have blMu : bitLen ((M : ℤ) * u) ≤ S + 5 := bl_mul blM blu
  have hL : ∀ a, a ≤ S + 5 → a ≤ 2 * S + 8 := fun a h => by omega
  have hpc1 : (R (Ne + 1)).st.pc = .setS := p1
  obtain ⟨p2, k2, b2, sv2, κ2, t2, c2', o2, -⟩ := rec_s2 (w := w) O.toOracleAccess ω (R (Ne + 1))
    hpc1 (2 * S + 8)
    (by rw [k1Δ, k1e, f0Δ, hest0]; exact hL _ (le_trans blA (by omega)))
    (by rw [k1M, k1e, f0M, hest0]; exact hL _ blMu)
    (by rw [k1M, f0M]; exact hL _ (le_trans blM (by omega)))
    (by rw [k1e, hest0]; exact hL _ (le_trans blu (by omega))) (by omega)
  rw [← hiter] at p2 k2 b2 sv2 κ2 t2 c2' o2
  set sv := (R (Ne + 2)).st.sv with hsvdef
  set κ := (R (Ne + 2)).st.κ with hκdef
  have hcm := ceilLog2Ratio_M (w := w) M hM1
  have hκsv : κ = sv + (ceilLog2Ratio w (M : ℤ) 1).val.toNat := by
    rw [κ2, k1M, f0M]
  have k12 := RKeep.trans ⟨k1Z, k1M, k1Δ, k1X, k1r, k1e⟩ k2
  have hpc2 : (R (Ne + 2)).st.pc = .read := p2
  obtain ⟨k12Z, k12M, k12Δ, k12X, k12r, k12e⟩ := k12
  have hbs2 : (R (Ne + 2)).st.bs < 2 ^ (R (Ne + 2)).st.r := by
    rw [b2, b1, f0b, k12r, f0r]; exact hbs
  obtain ⟨p3, k3, sv3, κ3, bs3a, bs3b, -, c3, o3⟩ := rec_s3 (w := w) O.toOracleAccess ω (R (Ne + 2))
    hpc2 sv le_rfl hbs2
  rw [← hiter] at p3 k3 sv3 κ3 bs3a bs3b c3 o3
  obtain ⟨p4, k4, sv4, κ4, bs4, aLo4a, aLo4b, t4, c4, o4⟩ := rec_s4 (w := w) O.toOracleAccess ω
    (R (Ne + 3)) hφ p3
  rw [← hiter] at p4 k4 sv4 κ4 bs4 aLo4a aLo4b t4 c4 o4
  obtain ⟨p5, k5, sv5, κ5, bs5, aLo5, aHi5a, aHi5b, t5, c5, o5⟩ := rec_s5 (w := w)
    O.toOracleAccess ω (R (Ne + 4)) hφ p4
  rw [← hiter] at p5 k5 sv5 κ5 bs5 aLo5 aHi5a aHi5b t5 c5 o5
  have hpc5 : (R (Ne + 5)).st.pc = .final := p5
  have hs6 : (recycle w).step (R (Ne + 5)).st = .compute (recFinal w (R (Ne + 5)).st) := by
    rw [rec_step_eq]; unfold recStep; rw [hpc5]; rfl
  obtain ⟨v1, -, v3⟩ := recFinal_val (w := w) (R (Ne + 5)).st
  have h6st : (R (Ne + 6)).st = (recFinal w (R (Ne + 5)).st).val := by
    rw [hiter, advance_compute hs6, apply_st]
  have hpc6 : (R (Ne + 6)).st.pc = .done := by rw [h6st]; exact v1
  have hsv6 : (R (Ne + 6)).st.sv = sv := by rw [h6st, v3, sv5, sv4, sv3]
  have hnh : ∀ n < Ne + 6, ¬ (recycle w).HaltsBy O.toOracleAccess w ω
      (RecState.init Z M Δ x r bs) n := by
    intro n hn hH
    have hd : (R n).st.pc = .done := (rec_halt_iff w _).1 hH
    rcases (by omega : n ≤ Ne ∨ n = Ne + 1 ∨ n = Ne + 2 ∨ n = Ne + 3 ∨ n = Ne + 4 ∨
      n = Ne + 5) with h | h | h | h | h | h
    · obtain ⟨r1, -⟩ := hsim n h
      rw [r1] at hd; exact absurd hd (by simp [recE])
    · rw [h, p1] at hd; exact absurd hd (by decide)
    · rw [h, p2] at hd; exact absurd hd (by decide)
    · rw [h, p3] at hd; exact absurd hd (by decide)
    · rw [h, p4] at hd; exact absurd hd (by decide)
    · rw [h, p5] at hd; exact absurd hd (by decide)
  have hrun6 := run_of _ _ _ _ _ ((rec_halt_iff w _).2 hpc6) hnh
  have hc2 : c2 = R (Ne + 6) := by
    rw [hrun6] at hrun; exact (Option.some.inj hrun).symm
  rw [hc2, hsv6] at hsv
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have h2sv : (2 : ℝ) ^ sv * M ≤ Δ / p := by rw [le_div_iff₀ hx]; linarith
  have hsvNr : 2 ^ sv * M ≤ Nr := by
    have : ((2 ^ sv * M : ℕ) : ℝ) ≤ Nr := by push_cast; linarith
    exact_mod_cast this
  have hsvS : sv + 1 ≤ S := by
    have : 2 ^ sv ≤ Nr := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hsvNr
    exact Nat.lt_size.2 this
  obtain ⟨hcm0, hcm1⟩ := hcm
  have hκν : (2 : ℝ) ^ κ < ν := by
    rw [hκsv, pow_add]
    have h1 : ((2 ^ (ceilLog2Ratio w (M : ℤ) 1).val.toNat : ℕ) : ℝ) < 2 * M := by
      exact_mod_cast hcm1
    push_cast at h1
    have h3 : (2 : ℝ) ^ sv * (2 * M) ≤ ν := by
      have : (2 : ℝ) ^ sv * (2 * M) = 2 * ((2 : ℝ) ^ sv * M) := by ring
      rw [this, hν, mul_div_assoc]; linarith
    have h4 : (0 : ℝ) < 2 ^ sv := by positivity
    calc (2 : ℝ) ^ sv * 2 ^ (ceilLog2Ratio w (M : ℤ) 1).val.toNat < 2 ^ sv * (2 * M) :=
          mul_lt_mul_of_pos_left h1 h4
      _ ≤ ν := h3
  have hκS : κ + 1 ≤ S := by
    have : ((2 ^ κ : ℕ) : ℝ) ≤ Nr := by push_cast; linarith
    exact Nat.lt_size.2 (by exact_mod_cast this)
  have hκlg := le_ceil_lg_of_pow_lt κ ν hκν
  obtain ⟨k3Z, k3M, k3Δ, k3X, k3r, k3e⟩ := k3
  obtain ⟨k4Z, k4M, k4Δ, k4X, k4r, k4e⟩ := k4
  obtain ⟨k5Z, k5M, k5Δ, k5X, k5r, k5e⟩ := k5
  have f5M : (R (Ne + 5)).st.M = M := by rw [k5M, k4M, k3M, k12M, f0M]
  have f5Z : (R (Ne + 5)).st.Z = Z := by rw [k5Z, k4Z, k3Z, k12Z, f0Z]
  have f5r : (R (Ne + 5)).st.r = r := by rw [k5r, k4r, k3r, k12r, f0r]
  have f3X : (R (Ne + 3)).st.X = x := by rw [k3X, k12X, f0X]
  have f4X : (R (Ne + 4)).st.X = x := by rw [k4X, f3X]
  have f5sv : (R (Ne + 5)).st.sv = sv := by rw [sv5, sv4, sv3]
  have f5κ : (R (Ne + 5)).st.κ = κ := by rw [κ5, κ4, κ3]
  have f3κ : (R (Ne + 3)).st.κ = κ := by rw [κ3]
  have f4κ : (R (Ne + 4)).st.κ = κ := by rw [κ4, κ3]
  have f2r : (R (Ne + 2)).st.r = r := by rw [k12r, f0r]
  obtain ⟨-, -, -, -, -, -, t3, -, -⟩ := rec_s3 (w := w) O.toOracleAccess ω (R (Ne + 2))
    hpc2 (2 * S + 8) (by omega) hbs2
  rw [← hiter] at t3
  have hlow1 : (R (Ne + 5)).st.r ≤ (R (Ne + 5)).st.sv → bitLen ((R (Ne + 5)).st.bs : ℤ) ≤ S := by
    intro h
    rw [f5r, f5sv] at h
    rw [bs5, bs4, bitLen_natCast, Nat.size_le]
    have := bs3a (by rw [f2r]; exact h)
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlow2 : (R (Ne + 5)).st.sv < (R (Ne + 5)).st.r →
      bitLen (Int.fdiv ((R (Ne + 5)).st.bs : ℤ) (2 ^ ((R (Ne + 5)).st.r - (R (Ne + 5)).st.sv)))
        ≤ S := by
    intro h
    rw [f5r, f5sv] at h ⊢
    rw [bs5, bs4, bs3b (by rw [f2r]; exact h), b2, b1, f0b]
    refine le_trans (bl_fdiv_pow bs r sv hbs h.le) (by omega)
  have hsm : bitLen (((R (Ne + 5)).st.M : ℤ) * 2 ^ (R (Ne + 5)).st.sv) ≤ S := by
    rw [f5M, f5sv]
    have : bitLen (((2 ^ sv * M : ℕ) : ℤ)) ≤ S := by
      rw [bitLen_natCast]; exact Nat.size_le_size hsvNr
    rwa [show ((2 ^ sv * M : ℕ) : ℤ) = (M : ℤ) * 2 ^ sv by push_cast; ring] at this
  have hzs : bitLen (((R (Ne + 5)).st.Z : ℤ) * 2 ^ (R (Ne + 5)).st.sv) ≤ S := by
    rw [f5Z, f5sv]
    have : bitLen (((2 ^ sv * Z : ℕ) : ℤ)) ≤ S := by
      rw [bitLen_natCast]
      exact Nat.size_le_size (le_trans (Nat.mul_le_mul_left _ hZM.le) hsvNr)
    rwa [show ((2 ^ sv * Z : ℕ) : ℤ) = (Z : ℤ) * 2 ^ sv by push_cast; ring] at this
  have haLo : bitLen (R (Ne + 5)).st.aLo ≤ S + 1 := by
    rw [aLo5]
    refine le_trans (bl_of_bounds aLo4a aLo4b) ?_
    rw [f3κ]; omega
  have haHi : bitLen (R (Ne + 5)).st.aHi ≤ S + 1 := by
    refine le_trans (bl_of_bounds aHi5a aHi5b) ?_
    rw [f4κ]; omega
  obtain ⟨-, -, -, t6, c6, o6⟩ := rec_s6 (w := w) O.toOracleAccess ω (R (Ne + 5)) hpc5 S
    (by rw [f5κ]; exact hκS) hsm hzs haLo haHi hlow1 hlow2
  rw [← hiter] at t6 c6 o6
  rw [hc2]
  have hg : (gB w (2 * S + 8) : ℝ) ≤ 144 * C x ν := by
    have h1 := gB_le_arith w hw 2 8 S (2 * S + 8) Nr le_rfl le_rfl
    have h2 := arith_le_C hC x ν hν1
    have : (gB w (2 * S + 8) : ℝ) ≤ (144 : ℕ) * (arithCost w Nr : ℝ) := by
      have : gB w (2 * S + 8) ≤ 144 * arithCost w Nr := by simpa using h1
      exact_mod_cast this
    push_cast at this; linarith
  have hA4 : (4 : ℝ) ≤ C x ν := by
    have h1 : ((4 : ℕ) : ℝ) ≤ arithCost w Nr := by exact_mod_cast four_le_arith w Nr
    have h2 := arith_le_C hC x ν hν1
    push_cast at h1; linarith
  have hsvw : ((sv / w : ℕ) : ℝ) ≤ C x ν := by
    have h1 : sv / w ≤ arithCost w Nr := by
      unfold arithCost limbs; rw [bitLen_natCast]
      have : sv / w ≤ S / w := Nat.div_le_div_right (by omega)
      exact le_trans this (le_trans (by omega : S / w ≤ S / w + 1 + 1)
        (Nat.le_self_pow two_ne_zero _))
    have h2 := arith_le_C hC x ν hν1
    have : ((sv / w : ℕ) : ℝ) ≤ arithCost w Nr := by exact_mod_cast h1
    linarith
  have hq1 : (O.cost ((R (Ne + 3)).st.X - 1) ((R (Ne + 3)).st.κ + 1) : ℝ) ≤ C x ν := by
    rw [f3X, f3κ]
    refine cost_le_C hC x (Nat.cast_nonneg _) ν hν1 _ _ ?_ hκlg
    exact_mod_cast Nat.sub_le x 1
  have hq2 : (O.cost (R (Ne + 4)).st.X ((R (Ne + 4)).st.κ + 1) : ℝ) ≤ C x ν := by
    rw [f4X, f4κ]
    exact cost_le_C hC x (Nat.cast_nonneg _) ν hν1 _ _ le_rfl hκlg
  have hsv3 : (R (Ne + 2)).st.sv = sv := rfl
  rw [hsv3] at t3
  have a2 : Ne + 1 + 1 = Ne + 2 := rfl
  have a3 : Ne + 2 + 1 = Ne + 3 := rfl
  have a4 : Ne + 3 + 1 = Ne + 4 := rfl
  have a5 : Ne + 4 + 1 = Ne + 5 := rfl
  have a6 : Ne + 5 + 1 = Ne + 6 := rfl
  simp only [a2, a3, a4, a5, a6] at c1 o1 t1 c2' o2 t2 c3 o3 t3 c4 o4 t4 c5 o5 t5 c6 o6 t6
  have q3' : (R Ne).time = ce.time := q3
  have q4' : (R Ne).calls = ce.calls := q4
  have q5' : (R Ne).ops = ce.ops := q5
  refine ⟨by omega, by omega, ?_⟩
  have e1 : ((R (Ne + 1)).time : ℝ) = (R Ne).time + 1 := by rw [t1]; push_cast; ring
  have e0 : ((R Ne).time : ℝ) = ce.time := by rw [q3']
  linarith
end F16
end OnlineRealSampling.Exact
namespace OnlineRealSampling.Exact
namespace F16
lemma arith_le_C2 {w : ℕ} {O : OracleAccess} {C : ℝ → ℝ → ℝ} (hC : CostBound w O C) (a b : ℕ)
    (hb : 1 ≤ b) : (arithCost w (max a b) : ℝ) ≤ C a b := by
  have := hC.arith_le a b (Nat.cast_nonneg _) (by exact_mod_cast hb)
  rwa [Nat.ceil_natCast, Nat.ceil_natCast] at this
theorem is_bound_C (w : ℕ) (hw : 1 ≤ w) (O : OracleAccess)
    (hφ : ∀ x k, 0 ≤ O.φ x k ∧ O.φ x k ≤ 2 ^ k) (C : ℝ → ℝ → ℝ) (hC : CostBound w O C)
    (ω : ℕ → Bool) {z M : ℕ} (hzM : z < M) {c : Config ISState}
    (hrun : (intervalSample w).run O w ω (ISState.init z M) = some c) :
    c.calls ≤ 4 * c.st.t + 8 * Nat.size c.st.lo + 10 ∧
      c.ops ≤ 17 * (4 * c.st.t + 8 * Nat.size c.st.lo + 10) ∧
      (c.time : ℝ) ≤ 300000 * ((∑ i ∈ Finset.range c.st.t, C (2 * c.st.lo) (2 ^ i)) +
        (Nat.size c.st.lo + 1) * C (2 * c.st.lo) (2 ^ c.st.t)) := by
  set X := c.st.lo with hX
  set b : ℕ → ℝ := fun t => C (2 * X) (2 ^ t) with hbdef
  have hbC : ∀ t, b t = C ((2 * X : ℕ) : ℝ) ((2 ^ t : ℕ) : ℝ) := fun t => by
    simp only [hbdef]; push_cast; rfl
  have hA : ∀ t, (arithCost w (max (2 * X) (2 ^ t)) : ℝ) ≤ b t := fun t => by
    rw [hbC]; exact arith_le_C2 hC _ _ (Nat.one_le_two_pow)
  have hb4 : ∀ t, (4 : ℝ) ≤ b t := fun t => by
    have h1 : ((4 : ℕ) : ℝ) ≤ arithCost w (max (2 * X) (2 ^ t)) := by
      exact_mod_cast four_le_arith w _
    push_cast at h1; linarith [hA t]
  have hg : ∀ t, (gB w (isB X t) : ℝ) ≤ 1296 * b t := fun t => by
    set N := max (2 * X) (2 ^ t)
    have h1 : t + 1 ≤ Nat.size N := by
      rw [Nat.add_one_le_iff, Nat.lt_size]; exact le_max_right _ _
    have h2 : Nat.size X ≤ Nat.size N := Nat.size_le_size (le_trans (by omega) (le_max_left _ _))
    have h3 := gB_le_arith w hw 10 24 (Nat.size N) (isB X t) N (by unfold isB; omega) le_rfl
    have h4 : (gB w (isB X t) : ℝ) ≤ (1296 : ℕ) * (arithCost w N : ℝ) := by
      exact_mod_cast (show gB w (isB X t) ≤ 1296 * arithCost w N by simpa using h3)
    push_cast at h4; linarith [hA t]
  set P : ℕ → ℝ := fun t => b t + 17 * gB w (isB X t) + 2 with hPdef
  have hPb : ∀ t, P t ≤ 22034 * b t := fun t => by
    simp only [hPdef]; linarith [hg t, hb4 t]
  have hP1 : ∀ t, (17 * gB w (isB c.st.lo t) : ℝ) + 2 ≤ P t := fun t => by
    simp only [hPdef]; linarith [hb4 t]
  have hP2 : ∀ t m, m ≤ 2 * c.st.lo → (O.cost m (t + 1) : ℝ) + 2 ≤ P t := fun t m hm => by
    have h1 := cost_le_C hC (2 * X : ℝ) (by positivity) (2 ^ t) (one_le_pow₀ (by norm_num)) m t
      (by exact_mod_cast hm) (le_ceil_lg_pow t)
    have h2 : (0 : ℝ) ≤ gB w (isB X t) := Nat.cast_nonneg _
    simp only [hPdef, hbdef]; linarith
  have hPm : Monotone P := by
    refine monotone_nat_of_le_succ (fun t => ?_)
    simp only [hPdef, hbdef]
    have h1 : C (2 * X) (2 ^ t) ≤ C (2 * X) (2 ^ (t + 1)) :=
      hC.mono_ν _ _ _ (by positivity) (one_le_pow₀ (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ t))
    have h2 : (gB w (isB X t) : ℝ) ≤ gB w (isB X (t + 1)) := by
      exact_mod_cast gB_mono w (by unfold isB; omega)
    linarith
  obtain ⟨hc, ho, ht⟩ := is_bound w O hφ ω hzM hrun P hP1 hP2 hPm
  refine ⟨hc, ho, le_trans ht ?_⟩
  have hs1 : (∑ i ∈ Finset.range c.st.t, 4 * P i) ≤
      88136 * ∑ i ∈ Finset.range c.st.t, b i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by linarith [hPb i])
  have hs2 : (0 : ℝ) ≤ ∑ i ∈ Finset.range c.st.t, b i :=
    Finset.sum_nonneg (fun i _ => by linarith [hb4 i])
  have hsz : (0 : ℝ) ≤ Nat.size X := Nat.cast_nonneg _
  have h3 : ((8 * Nat.size X + 10 : ℕ) : ℝ) * P c.st.t ≤
      (8 * Nat.size X + 10 : ℝ) * (22034 * b c.st.t) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (hPb _) (by positivity)
  have h4 := hb4 c.st.t
  simp only [hbdef] at hs1 hs2 h3 h4 ⊢
  push_cast at h3 ⊢
  nlinarith
end F16
end OnlineRealSampling.Exact
namespace OnlineRealSampling.Exact
namespace F16
theorem sample_pt (w : ℕ) (hw : 1 ≤ w) (O : CDFOracle) (hO : O.Valid) (C : ℝ → ℝ → ℝ)
    (hC : CostBound w O.toOracleAccess C) (M Δ : ℕ) (hM : 1 ≤ M) (hMΔ : M ≤ Δ) (x : ℕ)
    (hx : 0 < pmf O.F x) (K3 : ℝ)
    (h32 : ∀ ω' : ℕ → Bool, ∃ ce : Config EstState,
      (estimatePMF w).run O.toOracleAccess w ω' (EstState.init x 1) = some ce ∧
      ce.st.estimate ≤ pmf O.F x ∧ (ce.calls : ℝ) ≤ K3 * slog (1 / pmf O.F x) ∧
      (ce.ops : ℝ) ≤ K3 * slog (1 / pmf O.F x) ∧
      (ce.time : ℝ) ≤ K3 * slog (1 / pmf O.F x) * C x (8 / pmf O.F x))
    (z : ℕ) (hz : z < M) (ω : ℕ → Bool) (out : SampleOut)
    (hout : sampleRun w O.toOracleAccess z M Δ ω = some out) (hX : out.X = x) :
    (out.usage.time : ℝ) ≤ 4000 * C x (2 * Δ / pmf O.F x) +
        K3 * slog (1 / pmf O.F x) * C x (8 / pmf O.F x) +
        300000 * ((∑ i ∈ Finset.range out.tFinal, C (2 * x) (2 ^ i)) +
          (Nat.size x + 1) * C (2 * x) (2 ^ out.tFinal)) ∧
      (out.usage.calls : ℝ) ≤ 4 * out.tFinal + 8 * Nat.size x + 12 + K3 * slog (1 / pmf O.F x) ∧
      (out.usage.ops : ℝ) ≤
        17 * (4 * out.tFinal + 8 * Nat.size x + 10) + 30 + K3 * slog (1 / pmf O.F x) := by
  have h52 := proposition_5_2 w O hO M Δ z hM hMΔ hz ω out hout
  have hφ := phi_bounds hO
  unfold sampleRun at hout
  rcases h1 : (intervalSample w).run O.toOracleAccess w ω (ISState.init z M) with _ | c1
  · rw [h1] at hout; exact absurd hout (by simp)
  rw [h1] at hout; dsimp only at hout
  rcases h2 : (recycle w).run O.toOracleAccess w (fun j => ω (c1.pos + j))
      (RecState.init z M Δ c1.st.lo c1.st.r c1.st.bs) with _ | c2
  · rw [h2] at hout; exact absurd hout (by simp)
  rw [h2] at hout
  simp only [Option.some.injEq] at hout
  subst hout
  simp only at hX h52 ⊢
  subst hX
  obtain ⟨hic, hio, hit⟩ := is_bound_C w hw O.toOracleAccess hφ C hC ω hz h1
  obtain ⟨N, hN, -, -⟩ := run_some _ _ _ _ _ h1
  have hS := (is_sinv_all w O.toOracleAccess hφ ω hz N).1
  rw [hN] at hS
  obtain ⟨ce, hce, hest, hcc, hco, hct⟩ := h32 (fun j => ω (c1.pos + j))
  obtain ⟨hrc, hro, hrt⟩ := rec_bound w hw O hO C hC z M Δ c1.st.lo c1.st.r c1.st.bs hz hS.hbs
    hMΔ hx _ h2 h52.2.1 hce hest
  simp only [Config.usage, Usage.seq]
  refine ⟨?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast
    have : (c1.calls : ℝ) ≤ 4 * c1.st.t + 8 * Nat.size c1.st.lo + 10 := by exact_mod_cast hic
    have : (c2.calls : ℝ) ≤ ce.calls + 2 := by exact_mod_cast hrc
    linarith
  · push_cast
    have : (c1.ops : ℝ) ≤ 17 * (4 * c1.st.t + 8 * Nat.size c1.st.lo + 10) := by exact_mod_cast hio
    have : (c2.ops : ℝ) ≤ ce.ops + 30 := by exact_mod_cast hro
    linarith
end F16
end OnlineRealSampling.Exact
namespace OnlineRealSampling.Exact
namespace F16
lemma meas_sample (w : ℕ) (O : OracleAccess) (M Δ : ℕ) (P : SampleOut → Prop) :
    MeasurableSet {p : ℕ × (ℕ → Bool) | ∃ out, sampleOn w O M Δ p = some out ∧ P out} := by
  have hz : ∀ z : ℕ, MeasurableSet {ω : ℕ → Bool | ∃ out, sampleRun w O z M Δ ω = some out ∧ P out} := by
    intro z
    set τ : (ℕ → Bool) → Option ℕ := fun ω => (sampleRun w O z M Δ ω).map SampleOut.T with hτdef
    have hτ : ∀ ω n, τ ω = some n → ∀ ω' : ℕ → Bool, (∀ j, j < n → ω' j = ω j) →
        τ ω' = some n := by
      intro ω n h ω' hω
      simp only [hτdef, Option.map_eq_some_iff] at h
      obtain ⟨out, hout, rfl⟩ := h
      have := Aux.sample_local w O z M Δ ω ω' out hout hω
      simp [hτdef, this]
    refine (Aux.coin_stopping_indep τ hτ _ ?_ Set.univ MeasurableSet.univ).1
    rintro ω ⟨out, hout, hP⟩
    refine ⟨out.T, by simp [hτdef, hout], fun ω' hω => ⟨out, ?_, hP⟩⟩
    exact Aux.sample_local w O z M Δ ω ω' out hout hω
  have : {p : ℕ × (ℕ → Bool) | ∃ out, sampleOn w O M Δ p = some out ∧ P out} =
      ⋃ z : ℕ, (Prod.fst ⁻¹' {z}) ∩
        (Prod.snd ⁻¹' {ω : ℕ → Bool | ∃ out, sampleRun w O z M Δ ω = some out ∧ P out}) := by
    ext ⟨z, ω⟩
    simp [sampleOn]
  rw [this]
  exact MeasurableSet.iUnion (fun z => (measurable_fst (measurableSet_singleton z)).inter
    (measurable_snd (hz z)))
lemma lint_tail {α : Type} [MeasurableSpace α] (μ : Measure α) (E : Set α) (hE : MeasurableSet E)
    (T : α → ℕ) (S : ℕ → Set α) (hS : ∀ k, MeasurableSet (S k))
    (hSE : ∀ k a, a ∈ E → k < T a → a ∈ S k) (f : α → ℝ≥0∞) (g0 : ℝ≥0∞) (d : ℕ → ℝ≥0∞)
    (hf : ∀ᵐ a ∂μ, a ∈ E → f a ≤ g0 + ∑ k ∈ Finset.range (T a), d k) :
    ∫⁻ a in E, f a ∂μ ≤ g0 * μ E + ∑' k, d k * μ (S k) := by
  have key : ∀ a ∈ E, ∑ k ∈ Finset.range (T a), d k ≤
      ∑' k, d k * (S k).indicator 1 a := by
    intro a ha
    calc ∑ k ∈ Finset.range (T a), d k = ∑ k ∈ Finset.range (T a), d k * (S k).indicator 1 a := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [Set.indicator_of_mem (hSE k a ha (Finset.mem_range.1 hk))]
          simp
      _ ≤ ∑' k, d k * (S k).indicator 1 a := ENNReal.sum_le_tsum _
  calc ∫⁻ a in E, f a ∂μ ≤ ∫⁻ a in E, (g0 + ∑' k, d k * (S k).indicator 1 a) ∂μ := by
        refine lintegral_mono_ae ?_
        rw [ae_restrict_iff' hE]
        filter_upwards [hf] with a ha haE
        exact le_trans (ha haE) (add_le_add le_rfl (key a haE))
    _ = g0 * μ E + ∑' k, d k * μ.restrict E (S k) := by
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ]
        congr 1
        rw [lintegral_tsum (fun k => ((measurable_one.indicator (hS k)).const_mul (d k)).aemeasurable)]
        refine tsum_congr (fun k => ?_)
        rw [lintegral_const_mul _ (measurable_one.indicator (hS k)),
          lintegral_indicator_one (hS k)]
    _ ≤ g0 * μ E + ∑' k, d k * μ (S k) := by
        gcongr with k
        exact Measure.restrict_le_self
end F16
end OnlineRealSampling.Exact
namespace OnlineRealSampling.Exact
namespace F16
instance fairBit_prob : IsProbabilityMeasure fairBit := by
  constructor
  simp only [fairBit, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, one_div, ENNReal.inv_mul_cancel] <;> norm_num
instance coin_prob : IsProbabilityMeasure coinMeasure := by unfold coinMeasure; infer_instance
lemma ae_fst_lt (M : ℕ) : ∀ᵐ p ∂(stepMeasure M), p.1 < M := by
  rw [ae_iff]
  have : {p : ℕ × (ℕ → Bool) | ¬ p.1 < M} = {z : ℕ | M ≤ z} ×ˢ (Set.univ : Set (ℕ → Bool)) := by
    ext ⟨z, ω⟩; simp
  rw [this, stepMeasure, Measure.prod_prod]
  have h0 : uniformNat M {z | M ≤ z} = 0 := by
    simp only [uniformNat, Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_zero (fun z hz => ?_), mul_zero]
    rw [Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
    simp only [Finset.mem_range] at hz
    simp [Set.indicator, show ¬ M ≤ z by omega]
  rw [h0, zero_mul]
lemma sampleOn_is (w : ℕ) (O : OracleAccess) (M Δ : ℕ) (p : ℕ × (ℕ → Bool)) (out : SampleOut)
    (h : sampleOn w O M Δ p = some out) :
    ∃ c1, intervalSampleOn w O M p = some c1 ∧ c1.st.lo = out.X ∧ c1.st.t = out.tFinal := by
  unfold sampleOn sampleRun at h
  rcases h1 : (intervalSample w).run O w p.2 (ISState.init p.1 M) with _ | c1
  · rw [h1] at h; exact absurd h (by simp)
  rw [h1] at h; dsimp only at h
  rcases h2 : (recycle w).run O w (fun j => p.2 (c1.pos + j))
      (RecState.init p.1 M Δ c1.st.lo c1.st.r c1.st.bs) with _ | c2
  · rw [h2] at h; exact absurd h (by simp)
  rw [h2] at h
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨c1, h1, rfl, rfl⟩
lemma tail_prob (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M Δ : ℕ) (hM : 1 ≤ M) (x : ℕ)
    (hx : 0 < pmf O.F x) (k : ℕ) :
    stepMeasure M {p | ∃ out, sampleOn w O.toOracleAccess M Δ p = some out ∧
        (out.X = x ∧ k < out.tFinal)} ≤
      ENNReal.ofReal (min 1 (6 / (2 ^ k * pmf O.F x))) *
        stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) := by
  have hsub1 : {p | ∃ out, sampleOn w O.toOracleAccess M Δ p = some out ∧
      (out.X = x ∧ k < out.tFinal)} ⊆ sampleEvent w O.toOracleAccess M Δ x := by
    rintro p ⟨out, h, hX, -⟩; exact ⟨out, h, hX⟩
  have hsub2 : {p | ∃ out, sampleOn w O.toOracleAccess M Δ p = some out ∧
      (out.X = x ∧ k < out.tFinal)} ⊆ {p | ∃ c : Config ISState,
        intervalSampleOn w O.toOracleAccess M p = some c ∧ c.st.lo = x ∧ k < c.st.t} := by
    rintro p ⟨out, h, hX, hk⟩
    obtain ⟨c1, h1, e1, e2⟩ := sampleOn_is w _ M Δ p out h
    exact ⟨c1, h1, by rw [e1, hX], by rw [e2]; exact hk⟩
  have h55 := proposition_5_5 w O hO M hM x hx k
  have h53 := (proposition_5_3 w O hO M hM).2.1 x
  have hlaw := (Aux.sample_law w O hO M Δ hM).2 x
  rcases min_cases (1 : ℝ) (6 / (2 ^ k * pmf O.F x)) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h, ENNReal.ofReal_one, one_mul]; exact measure_mono hsub1
  · rw [h]
    calc _ ≤ _ := measure_mono hsub2
      _ ≤ _ := h55
      _ = _ := by rw [h53, hlaw]
lemma b_tele (b : ℕ → ℝ) (hb : Monotone b) (hb0 : ∀ k, 0 ≤ b k) (t0 t : ℕ) :
    b t ≤ b t0 + ∑ k ∈ Finset.range t, (if t0 ≤ k then b (k + 1) else 0) := by
  have hs : ∀ n, 0 ≤ ∑ k ∈ Finset.range n, (if t0 ≤ k then b (k + 1) else 0) := fun n =>
    Finset.sum_nonneg (fun k _ => by split_ifs <;> simp [hb0])
  induction t with
  | zero => have := hb (Nat.zero_le t0); linarith [hs 0]
  | succ t ih =>
    rw [Finset.sum_range_succ]
    by_cases h : t0 ≤ t
    · rw [if_pos h]; linarith [hb0 t0, hs t]
    · rw [if_neg h]; have := hb (show t + 1 ≤ t0 by omega); linarith [hs t]
lemma slog_ge_one (y : ℝ) : 1 ≤ slog y := by
  unfold slog
  have h := Real.log_le_log (Real.exp_pos 1) (le_max_right y (Real.exp 1))
  rwa [Real.log_exp] at h
lemma slog_mono {a b : ℝ} (h : a ≤ b) : slog a ≤ slog b := by
  unfold slog
  exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _))
    (max_le_max h le_rfl)
lemma log_le_slog {y : ℝ} (hy : 0 < y) : Real.log y ≤ slog y := by
  unfold slog; exact Real.log_le_log hy (le_max_left _ _)
lemma pow_le_slog (n : ℕ) (y : ℝ) (h : (2 : ℝ) ^ n ≤ y) : (n : ℝ) ≤ 2 * slog y := by
  have hy : 0 < y := lt_of_lt_of_le (by positivity) h
  have h1 : (n : ℝ) * Real.log 2 ≤ Real.log y := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h
  have h2 := log_le_slog hy
  have h3 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith
lemma size_le_slog (x : ℕ) (y : ℝ) (hy : (x : ℝ) ≤ y) : (Nat.size x : ℝ) ≤ 2 * slog y + 1 := by
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · subst h0; simp; linarith [slog_ge_one y]
  · have h1 : 2 ^ (Nat.size x - 1) ≤ x := Nat.lt_size.1 (Nat.sub_lt (Nat.size_pos.2 h0) one_pos)
    have h2 : (2 : ℝ) ^ (Nat.size x - 1) ≤ y := le_trans (by exact_mod_cast h1) hy
    have h3 := pow_le_slog _ y h2
    have h4 : ((Nat.size x - 1 : ℕ) : ℝ) = (Nat.size x : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.size_pos.2 h0)]; simp
    rw [h4] at h3; linarith
end F16
end OnlineRealSampling.Exact
namespace OnlineRealSampling.Exact
namespace F16
lemma eml {a b c : ℝ≥0∞} (h : b ≤ c) : a * b ≤ a * c := by gcongr
lemma emr {a b c : ℝ≥0∞} (h : b ≤ c) : b * a ≤ c * a := by gcongr
lemma C_nonneg {w : ℕ} {O : OracleAccess} {C : ℝ → ℝ → ℝ} (hC : CostBound w O C) {a ν : ℝ}
    (ha : 0 ≤ a) (hν : 1 ≤ ν) : 0 ≤ C a ν :=
  le_trans (Nat.cast_nonneg _) (hC.arith_le a ν ha hν)
lemma assemble (μE g0 : ℝ≥0∞) (d μS m : ℕ → ℝ≥0∞) (hS : ∀ k, μS k ≤ m k * μE) :
    g0 * μE + ∑' k, d k * μS k ≤ (g0 + ∑' k, d k * m k) * μE := by
  calc g0 * μE + ∑' k, d k * μS k ≤ g0 * μE + ∑' k, d k * (m k * μE) := by
        refine add_le_add le_rfl (ENNReal.tsum_le_tsum (fun k => ?_))
        exact eml (hS k)
    _ = _ := by simp_rw [← mul_assoc]; rw [ENNReal.tsum_mul_right, add_mul]
lemma ens_split (f : ℕ → ℝ≥0∞) (t0 : ℕ) :
    ∑' k, f k = (∑ k ∈ Finset.range t0, f k) + ∑' j, f (j + t0) :=
  (ENNReal.summable.sum_add_tsum_nat_add').symm
lemma unit_series (D : ℝ) (hD : 0 ≤ D) (t0 : ℕ) (m : ℕ → ℝ) (hm0 : ∀ k, 0 ≤ m k)
    (hm1 : ∀ k, m k ≤ 1) (hmj : ∀ j, m (j + t0) * 2 ^ j ≤ 12) :
    ∑' k, ENNReal.ofReal D * ENNReal.ofReal (m k) ≤ ENNReal.ofReal (D * t0 + 24 * D) := by
  rw [ens_split _ t0, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ ?_
  · calc ∑ k ∈ Finset.range t0, ENNReal.ofReal D * ENNReal.ofReal (m k)
          ≤ ∑ k ∈ Finset.range t0, ENNReal.ofReal D := by
            refine Finset.sum_le_sum (fun k _ => ?_)
            calc ENNReal.ofReal D * ENNReal.ofReal (m k) ≤ ENNReal.ofReal D * 1 :=
                  eml (ENNReal.ofReal_le_one.2 (hm1 k))
              _ = _ := mul_one _
      _ = ENNReal.ofReal (D * t0) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm,
              ENNReal.ofReal_mul hD, ENNReal.ofReal_natCast]
  · have hg : ∀ j : ℕ, 0 ≤ 12 * D * (1 / 2 : ℝ) ^ j := fun j => by positivity
    have hsum : Summable (fun j : ℕ => 12 * D * (1 / 2 : ℝ) ^ j) :=
      summable_geometric_two.mul_left _
    calc ∑' j, ENNReal.ofReal D * ENNReal.ofReal (m (j + t0))
          ≤ ∑' j, ENNReal.ofReal (12 * D * (1 / 2 : ℝ) ^ j) := by
            refine ENNReal.tsum_le_tsum (fun j => ?_)
            rw [← ENNReal.ofReal_mul hD]
            apply ENNReal.ofReal_le_ofReal
            have h1 := hmj j
            have h2 : (0:ℝ) < 2 ^ j := by positivity
            have h3 : m (j + t0) ≤ 12 * (1 / 2 : ℝ) ^ j := by
              rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ h2]; exact h1
            calc D * m (j + t0) ≤ D * (12 * (1 / 2 : ℝ) ^ j) := mul_le_mul_of_nonneg_left h3 hD
              _ = _ := by ring
      _ = ENNReal.ofReal (24 * D) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg hg hsum, tsum_mul_left, tsum_geometric_two]
            congr 1; ring
lemma time_series (KI s : ℝ) (hKI : 0 ≤ KI) (hs : 0 ≤ s) (b c m : ℕ → ℝ) (t0 : ℕ)
    (hb0 : ∀ k, 0 ≤ b k) (hc0 : ∀ j, 0 ≤ c j) (hm0 : ∀ k, 0 ≤ m k) (hm1 : ∀ k, m k ≤ 1)
    (hlow : ∀ k, k ≤ t0 → b k ≤ c 0) (hbj : ∀ j, b (j + t0) ≤ 2 ^ j * c j)
    (hmj : ∀ j, m (j + t0) * 2 ^ j ≤ 12) :
    ∑' k, ENNReal.ofReal (KI * b k + KI * s * (if t0 ≤ k then b (k + 1) else 0)) *
        ENNReal.ofReal (m k) ≤
      ENNReal.ofReal (KI * t0) * ENNReal.ofReal (c 0) +
        ENNReal.ofReal (KI * (12 + 24 * s)) * ∑' j, ENNReal.ofReal (c j) := by
  have hD0 : ∀ k, 0 ≤ KI * b k + KI * s * (if t0 ≤ k then b (k + 1) else 0) := fun k => by
    have := hb0 k; have := hb0 (k + 1); split_ifs <;> positivity
  rw [ens_split _ t0]
  refine add_le_add ?_ ?_
  · calc ∑ k ∈ Finset.range t0, ENNReal.ofReal (KI * b k + KI * s * (if t0 ≤ k then b (k + 1) else 0)) *
            ENNReal.ofReal (m k)
          ≤ ∑ k ∈ Finset.range t0, ENNReal.ofReal (KI * c 0) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hk' : ¬ t0 ≤ k := by simp only [Finset.mem_range] at hk; omega
          rw [← ENNReal.ofReal_mul (hD0 k)]
          apply ENNReal.ofReal_le_ofReal
          rw [if_neg hk', mul_zero, add_zero]
          have h1 := hlow k (by simp only [Finset.mem_range] at hk; omega)
          calc KI * b k * m k ≤ KI * b k * 1 :=
                mul_le_mul_of_nonneg_left (hm1 k) (mul_nonneg hKI (hb0 k))
            _ ≤ KI * c 0 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h1 hKI
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  · calc ∑' j, ENNReal.ofReal (KI * b (j + t0) + KI * s *
            (if t0 ≤ j + t0 then b (j + t0 + 1) else 0)) * ENNReal.ofReal (m (j + t0))
          ≤ ∑' j, (ENNReal.ofReal (KI * 12) * ENNReal.ofReal (c j) +
            ENNReal.ofReal (KI * s * 24) * ENNReal.ofReal (c (j + 1))) := by
          refine ENNReal.tsum_le_tsum (fun j => ?_)
          have hcj := hc0 j; have hcj1 := hc0 (j + 1)
          rw [← ENNReal.ofReal_mul (hD0 _), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [if_pos (by omega), show j + t0 + 1 = (j + 1) + t0 by omega]
          have e1 := hbj j; have e2 := hbj (j + 1); have e3 := hmj j
          have m0 := hm0 (j + t0)
          have p1 : b (j + t0) * m (j + t0) ≤ 12 * c j := by
            calc b (j + t0) * m (j + t0) ≤ 2 ^ j * c j * m (j + t0) :=
                  mul_le_mul_of_nonneg_right e1 m0
              _ = c j * (m (j + t0) * 2 ^ j) := by ring
              _ ≤ c j * 12 := mul_le_mul_of_nonneg_left e3 hcj
              _ = _ := by ring
          have p2 : b (j + 1 + t0) * m (j + t0) ≤ 24 * c (j + 1) := by
            calc b (j + 1 + t0) * m (j + t0) ≤ 2 ^ (j + 1) * c (j + 1) * m (j + t0) :=
                  mul_le_mul_of_nonneg_right e2 m0
              _ = 2 * c (j + 1) * (m (j + t0) * 2 ^ j) := by ring
              _ ≤ 2 * c (j + 1) * 12 := mul_le_mul_of_nonneg_left e3 (by positivity)
              _ = _ := by ring
          have q1 := mul_le_mul_of_nonneg_left p1 hKI
          have q2 := mul_le_mul_of_nonneg_left p2 (mul_nonneg hKI hs)
          linarith
      _ = ENNReal.ofReal (KI * 12) * ∑' j, ENNReal.ofReal (c j) +
          ENNReal.ofReal (KI * s * 24) * ∑' j, ENNReal.ofReal (c (j + 1)) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (KI * 12) * ∑' j, ENNReal.ofReal (c j) +
          ENNReal.ofReal (KI * s * 24) * ∑' j, ENNReal.ofReal (c j) := by
          refine add_le_add le_rfl (eml ?_)
          exact ENNReal.tsum_comp_le_tsum_of_injective (f := Nat.succ) Nat.succ_injective
            (fun j => ENNReal.ofReal (c j))
      _ = _ := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
theorem lint_res (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M Δ : ℕ) (hM : 1 ≤ M) (x : ℕ)
    (hx : 0 < pmf O.F x) (f : Usage → ℕ) (G0 : ℝ) (hG0 : 0 ≤ G0) (D : ℕ → ℝ)
    (hD0 : ∀ k, 0 ≤ D k)
    (hpt : ∀ z, z < M → ∀ ω out, sampleRun w O.toOracleAccess z M Δ ω = some out → out.X = x →
      (f out.usage : ℝ) ≤ G0 + ∑ k ∈ Finset.range out.tFinal, D k) :
    ∫⁻ p in sampleEvent w O.toOracleAccess M Δ x, sampleRes w O.toOracleAccess M Δ f p
        ∂(stepMeasure M) ≤
      (ENNReal.ofReal G0 + ∑' k, ENNReal.ofReal (D k) *
          ENNReal.ofReal (min 1 (6 / (2 ^ k * pmf O.F x)))) *
        stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) := by
  set E := sampleEvent w O.toOracleAccess M Δ x with hEdef
  set T : ℕ × (ℕ → Bool) → ℕ := fun a =>
    ((sampleOn w O.toOracleAccess M Δ a).map SampleOut.tFinal).getD 0 with hTdef
  set S : ℕ → Set (ℕ × (ℕ → Bool)) := fun k => {p | ∃ out,
    sampleOn w O.toOracleAccess M Δ p = some out ∧ (out.X = x ∧ k < out.tFinal)} with hSdef
  have hE : MeasurableSet E := meas_sample w O.toOracleAccess M Δ (fun out => out.X = x)
  have hS : ∀ k, MeasurableSet (S k) := fun k =>
    meas_sample w O.toOracleAccess M Δ (fun out => out.X = x ∧ k < out.tFinal)
  have hSE : ∀ k a, a ∈ E → k < T a → a ∈ S k := by
    rintro k a ⟨out, h, hX⟩ hk
    refine ⟨out, h, hX, ?_⟩
    simpa [hTdef, h] using hk
  have hf : ∀ᵐ a ∂(stepMeasure M), a ∈ E → sampleRes w O.toOracleAccess M Δ f a ≤
      ENNReal.ofReal G0 + ∑ k ∈ Finset.range (T a), ENNReal.ofReal (D k) := by
    filter_upwards [ae_fst_lt M] with a ha haE
    obtain ⟨out, h, hX⟩ := haE
    have hres : sampleRes w O.toOracleAccess M Δ f a = (f out.usage : ℝ≥0∞) := by
      simp only [sampleRes, h]
    have hT : T a = out.tFinal := by simp [hTdef, h]
    rw [hres, hT, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => hD0 k),
      ← ENNReal.ofReal_add hG0 (Finset.sum_nonneg (fun k _ => hD0 k))]
    exact ENNReal.ofReal_le_ofReal (hpt a.1 ha a.2 out h hX)
  calc _ ≤ ENNReal.ofReal G0 * stepMeasure M E +
        ∑' k, ENNReal.ofReal (D k) * stepMeasure M (S k) :=
        lint_tail _ E hE T S hS hSE _ _ _ hf
    _ ≤ _ := assemble _ _ _ _ _ (fun k => tail_prob w O hO M Δ hM x hx k)
end F16
end OnlineRealSampling.Exact
namespace OnlineRealSampling.Exact
namespace F16
theorem p57 :
    ∃ K : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ (O : CDFOracle) (C : ℝ → ℝ → ℝ), O.Valid →
      CostBound w O.toOracleAccess C → ∀ M Δ : ℕ, 1 ≤ M → M ≤ Δ → ∀ x : ℕ, 0 < pmf O.F x →
        ∫⁻ p in sampleEvent w O.toOracleAccess M Δ x,
            sampleRes w O.toOracleAccess M Δ Usage.time p ∂(stepMeasure M) ≤
          ENNReal.ofReal K * (ENNReal.ofReal (C x (2 * Δ / pmf O.F x)) +
            ENNReal.ofReal (slog (x + 1 / pmf O.F x)) *
              ∑' j : ℕ, ENNReal.ofReal (C (2 * x) (2 ^ j / pmf O.F x) / 2 ^ j)) *
            stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) ∧
        ∫⁻ p in sampleEvent w O.toOracleAccess M Δ x,
            sampleRes w O.toOracleAccess M Δ Usage.calls p ∂(stepMeasure M) ≤
          ENNReal.ofReal (K * slog (x + 1 / pmf O.F x)) *
            stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) ∧
        ∫⁻ p in sampleEvent w O.toOracleAccess M Δ x,
            sampleRes w O.toOracleAccess M Δ Usage.ops p ∂(stepMeasure M) ≤
          ENNReal.ofReal (K * slog (x + 1 / pmf O.F x)) *
            stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) := by
  obtain ⟨K3, hK3⟩ := proposition_3_2
  set K3p := max K3 1 with hK3p
  have hK3le : K3 ≤ K3p := le_max_left _ _
  have hK3p1 : 1 ≤ K3p := le_max_right _ _
  refine ⟨40000000 + 9 * K3p, ?_⟩
  intro w hw O C hO hC M Δ hM hMΔ x hx
  have hp1 : pmf O.F x ≤ 1 := pmf_le_one hO.cdf x
  have h32 : ∀ ω' : ℕ → Bool, ∃ ce : Config EstState,
      (estimatePMF w).run O.toOracleAccess w ω' (EstState.init x 1) = some ce ∧
      ce.st.estimate ≤ pmf O.F x ∧ (ce.calls : ℝ) ≤ K3 * slog (1 / pmf O.F x) ∧
      (ce.ops : ℝ) ≤ K3 * slog (1 / pmf O.F x) ∧
      (ce.time : ℝ) ≤ K3 * slog (1 / pmf O.F x) * C x (8 / pmf O.F x) := by
    intro ω'
    obtain ⟨ce, h1, h2, -, h3, h4, h5⟩ := (hK3 w hw O C hO hC x 1 le_rfl ω').2 hx
    refine ⟨ce, h1, h2, ?_, ?_, ?_⟩
    · simpa only [Nat.cast_one] using h3
    · simpa only [Nat.cast_one] using h4
    · simpa only [Nat.cast_one, mul_one] using h5
  set p := pmf O.F x with hpdef
  have hp0 : 0 < p := hx
  have hinv1 : 1 ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hx2 : (0 : ℝ) ≤ 2 * x := by positivity
  set t0 := Nat.log 2 ⌊1 / p⌋₊ with ht0def
  have hfl1 : 1 ≤ ⌊1 / p⌋₊ := Nat.le_floor (by exact_mod_cast hinv1)
  have ht0a : (2 : ℝ) ^ t0 ≤ 1 / p := by
    have h1 : 2 ^ t0 ≤ ⌊1 / p⌋₊ := Nat.pow_log_le_self 2 (by omega)
    calc (2 : ℝ) ^ t0 = ((2 ^ t0 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (⌊1 / p⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ 1 / p := Nat.floor_le (by positivity)
  have ht0b : 1 / p < (2 : ℝ) ^ (t0 + 1) := by
    have h1 : ⌊1 / p⌋₊ < 2 ^ (t0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : ⌊1 / p⌋₊ + 1 ≤ 2 ^ (t0 + 1) := h1
    calc 1 / p < (⌊1 / p⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((2 ^ (t0 + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      _ = _ := by push_cast; ring
  have hhalf : 1 / 2 < (2 : ℝ) ^ t0 * p := by
    rw [div_lt_iff₀ hp0, pow_succ] at ht0b; linarith
  set σ := slog (x + 1 / p) with hσdef
  have hσ1 : 1 ≤ σ := slog_ge_one _
  have hsl : slog (1 / p) ≤ σ := slog_mono (by linarith)
  have hsl1 : 1 ≤ slog (1 / p) := slog_ge_one _
  have ht0σ : (t0 : ℝ) ≤ 2 * σ := pow_le_slog t0 _ (by linarith)
  set s : ℝ := (Nat.size x : ℝ) with hsdef
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hsσ : s ≤ 2 * σ + 1 := size_le_slog x _ (by have : 0 ≤ 1 / p := (by positivity); linarith)
  have hKσ : 0 ≤ K3p * σ := mul_nonneg (by linarith) (by linarith)
  have hslK : K3 * slog (1 / p) ≤ K3p * σ :=
    calc K3 * slog (1 / p) ≤ K3p * slog (1 / p) := mul_le_mul_of_nonneg_right hK3le (by linarith)
      _ ≤ K3p * σ := mul_le_mul_of_nonneg_left hsl (by linarith)
  set b : ℕ → ℝ := fun i => C (2 * x) (2 ^ i) with hbdef
  set c : ℕ → ℝ := fun j => C (2 * x) (2 ^ j / p) / 2 ^ j with hcdef
  set m : ℕ → ℝ := fun k => min 1 (6 / (2 ^ k * p)) with hmdef
  have hb0 : ∀ k, 0 ≤ b k := fun k => C_nonneg hC hx2 (one_le_pow₀ (by norm_num))
  have hν : ∀ j : ℕ, 1 ≤ (2 : ℝ) ^ j / p := fun j => by
    rw [le_div_iff₀ hp0, one_mul]
    have := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := j); linarith
  have hc0 : ∀ j, 0 ≤ c j := fun j => div_nonneg (C_nonneg hC hx2 (hν j)) (by positivity)
  have hm0 : ∀ k, 0 ≤ m k := fun k => le_min zero_le_one (by positivity)
  have hm1 : ∀ k, m k ≤ 1 := fun k => min_le_left _ _
  have hc0eq : c 0 = C (2 * x) (1 / p) := by simp [hcdef]
  have hlow : ∀ k, k ≤ t0 → b k ≤ c 0 := fun k hk => by
    rw [hc0eq]
    exact hC.mono_ν _ _ _ hx2 (one_le_pow₀ (by norm_num))
      (le_trans (pow_le_pow_right₀ (by norm_num) hk) ht0a)
  have hbj : ∀ j, b (j + t0) ≤ 2 ^ j * c j := fun j => by
    have e : (2 : ℝ) ^ j * c j = C (2 * x) (2 ^ j / p) := by
      simp only [hcdef]; field_simp
    rw [e]
    refine hC.mono_ν _ _ _ hx2 (one_le_pow₀ (by norm_num)) ?_
    calc (2 : ℝ) ^ (j + t0) = 2 ^ j * 2 ^ t0 := pow_add _ _ _
      _ ≤ 2 ^ j * (1 / p) := mul_le_mul_of_nonneg_left ht0a (by positivity)
      _ = 2 ^ j / p := by ring
  have hmj : ∀ j, m (j + t0) * 2 ^ j ≤ 12 := fun j => by
    have h1 : m (j + t0) ≤ 6 / (2 ^ (j + t0) * p) := min_le_right _ _
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    have h3 : 6 / (2 ^ (j + t0) * p) * 2 ^ j = 6 / (2 ^ t0 * p) := by
      rw [pow_add]; field_simp
    have h4 : 6 / (2 ^ t0 * p) ≤ 12 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    calc m (j + t0) * 2 ^ j ≤ 6 / (2 ^ (j + t0) * p) * 2 ^ j :=
          mul_le_mul_of_nonneg_right h1 h2.le
      _ ≤ 12 := by rw [h3]; exact h4
  have hbm : Monotone b := monotone_nat_of_le_succ (fun k =>
    hC.mono_ν _ _ _ hx2 (one_le_pow₀ (by norm_num))
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)))
  have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast le_trans hM hMΔ
  have hΔp : 1 ≤ 2 * (Δ : ℝ) / p := by rw [le_div_iff₀ hp0, one_mul]; linarith
  set Dv := C x (2 * Δ / p) with hDv
  have hDv0 : 0 ≤ Dv := C_nonneg hC hx0 hΔp
  have h8 : (1 : ℝ) ≤ 8 / p := by rw [le_div_iff₀ hp0, one_mul]; linarith
  have hC8_0 : 0 ≤ C x (8 / p) := C_nonneg hC hx0 h8
  have hC8 : C x (8 / p) ≤ 8 * c 3 := by
    have e : 8 * c 3 = C (2 * x) (8 / p) := by
      simp only [hcdef]; rw [show (2 : ℝ) ^ 3 = 8 by norm_num]; ring
    rw [e]; exact hC.mono_x _ _ _ hx0 (by linarith) h8
  have hK3C : K3 * slog (1 / p) * C x (8 / p) ≤ 8 * K3p * σ * c 3 :=
    calc K3 * slog (1 / p) * C x (8 / p) ≤ K3p * σ * C x (8 / p) :=
          mul_le_mul_of_nonneg_right hslK hC8_0
      _ ≤ K3p * σ * (8 * c 3) := mul_le_mul_of_nonneg_left hC8 hKσ
      _ = 8 * K3p * σ * c 3 := by ring
  refine ⟨?_, ?_, ?_⟩
  · 
    have hc3 := hc0 3
    have hcz := hc0 0
    have hA1 : 0 ≤ 8 * K3p * σ := by linarith
    have hA2 : (0 : ℝ) ≤ 300000 * (s + 1) := by positivity
    have hA3 : (0 : ℝ) ≤ 300000 * (t0 : ℝ) := by positivity
    have hA4 : (0 : ℝ) ≤ 300000 * (12 + 24 * (s + 1)) := by positivity
    have hG0 : 0 ≤ 4000 * Dv + 8 * K3p * σ * c 3 + 300000 * (s + 1) * c 0 := by
      have := mul_nonneg hA1 hc3; have := mul_nonneg hA2 hcz; linarith
    have hD0 : ∀ k, 0 ≤ 300000 * b k + 300000 * (s + 1) * (if t0 ≤ k then b (k + 1) else 0) :=
      fun k => by have := hb0 k; have := hb0 (k + 1); split_ifs <;> positivity
    have hlint := lint_res w O hO M Δ hM x hx Usage.time
      (4000 * Dv + 8 * K3p * σ * c 3 + 300000 * (s + 1) * c 0) hG0
      (fun k => 300000 * b k + 300000 * (s + 1) * (if t0 ≤ k then b (k + 1) else 0)) hD0
      (fun z hz ω out hout hX => by
        obtain ⟨h1, -, -⟩ := sample_pt w hw O hO C hC M Δ hM hMΔ x hx K3 h32 z hz ω out hout hX
        have h1' : (out.usage.time : ℝ) ≤ 4000 * Dv + K3 * slog (1 / p) * C x (8 / p) +
            300000 * ((∑ i ∈ Finset.range out.tFinal, b i) + (s + 1) * b out.tFinal) := h1
        have hbt := b_tele b hbm hb0 t0 out.tFinal
        have hbt' : (s + 1) * b out.tFinal ≤ (s + 1) * c 0 + (s + 1) *
            ∑ k ∈ Finset.range out.tFinal, (if t0 ≤ k then b (k + 1) else 0) := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (le_trans hbt (add_le_add (hlow t0 le_rfl) le_rfl))
            (by linarith)
        show (out.usage.time : ℝ) ≤ _ + ∑ k ∈ Finset.range out.tFinal,
          (300000 * b k + 300000 * (s + 1) * (if t0 ≤ k then b (k + 1) else 0))
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith)
    have hser := time_series 300000 (s + 1) (by norm_num) (by linarith) b c m t0 hb0 hc0 hm0 hm1
      hlow hbj hmj
    set T := ∑' j, ENNReal.ofReal (c j) with hTdef
    have hc0T : ENNReal.ofReal (c 0) ≤ T := ENNReal.le_tsum 0
    have hc3T : ENNReal.ofReal (c 3) ≤ T := ENNReal.le_tsum 3
    have hsplit : ENNReal.ofReal (4000 * Dv + 8 * K3p * σ * c 3 + 300000 * (s + 1) * c 0) =
        ENNReal.ofReal 4000 * ENNReal.ofReal Dv + ENNReal.ofReal (8 * K3p * σ) * ENNReal.ofReal (c 3) +
          ENNReal.ofReal (300000 * (s + 1)) * ENNReal.ofReal (c 0) := by
      rw [ENNReal.ofReal_add (by have := mul_nonneg hA1 hc3; linarith) (mul_nonneg hA2 hcz),
        ENNReal.ofReal_add (by positivity) (mul_nonneg hA1 hc3), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul hA1, ENNReal.ofReal_mul hA2]
    have hreal : 8 * K3p * σ + 300000 * (s + 1) + 300000 * (t0 : ℝ) +
        300000 * (12 + 24 * (s + 1)) ≤ (40000000 + 9 * K3p) * σ := by
      nlinarith
    have hK0 : (0 : ℝ) ≤ 40000000 + 9 * K3p := by linarith
    calc _ ≤ _ := hlint
      _ ≤ (ENNReal.ofReal (40000000 + 9 * K3p) * (ENNReal.ofReal Dv + ENNReal.ofReal σ * T)) *
            stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) := by
        refine emr ?_
        refine le_trans (add_le_add le_rfl hser) ?_
        rw [hsplit]
        calc ENNReal.ofReal 4000 * ENNReal.ofReal Dv + ENNReal.ofReal (8 * K3p * σ) * ENNReal.ofReal (c 3) +
              ENNReal.ofReal (300000 * (s + 1)) * ENNReal.ofReal (c 0) +
              (ENNReal.ofReal (300000 * (t0 : ℝ)) * ENNReal.ofReal (c 0) +
                ENNReal.ofReal (300000 * (12 + 24 * (s + 1))) * T)
            ≤ ENNReal.ofReal 4000 * ENNReal.ofReal Dv + ENNReal.ofReal (8 * K3p * σ) * T +
              ENNReal.ofReal (300000 * (s + 1)) * T +
              (ENNReal.ofReal (300000 * (t0 : ℝ)) * T +
                ENNReal.ofReal (300000 * (12 + 24 * (s + 1))) * T) := by
              gcongr
          _ = ENNReal.ofReal 4000 * ENNReal.ofReal Dv + ENNReal.ofReal (8 * K3p * σ +
                300000 * (s + 1) + 300000 * (t0 : ℝ) + 300000 * (12 + 24 * (s + 1))) * T := by
              rw [ENNReal.ofReal_add (by linarith) hA4, ENNReal.ofReal_add (by linarith) hA3,
                ENNReal.ofReal_add hA1 hA2]
              ring
          _ ≤ ENNReal.ofReal (40000000 + 9 * K3p) * ENNReal.ofReal Dv +
                ENNReal.ofReal ((40000000 + 9 * K3p) * σ) * T := by
              refine add_le_add (emr (ENNReal.ofReal_le_ofReal (by linarith)))
                (emr (ENNReal.ofReal_le_ofReal hreal))
          _ = _ := by rw [ENNReal.ofReal_mul hK0]; ring
      _ = _ := rfl
  · 
    have hG0 : 0 ≤ 8 * s + 12 + K3p * σ := by linarith
    have hlint := lint_res w O hO M Δ hM x hx Usage.calls (8 * s + 12 + K3p * σ) hG0
      (fun _ => 4) (fun _ => by norm_num)
      (fun z hz ω out hout hX => by
        obtain ⟨-, h2, -⟩ := sample_pt w hw O hO C hC M Δ hM hMΔ x hx K3 h32 z hz ω out hout hX
        have h2' : (out.usage.calls : ℝ) ≤ 4 * out.tFinal + 8 * s + 12 + K3 * slog (1 / p) := h2
        show (out.usage.calls : ℝ) ≤ _ + ∑ k ∈ Finset.range out.tFinal, (4 : ℝ)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        linarith)
    have hser := unit_series 4 (by norm_num) t0 m hm0 hm1 hmj
    calc _ ≤ _ := hlint
      _ ≤ ENNReal.ofReal ((40000000 + 9 * K3p) * σ) *
            stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) := by
        refine emr ?_
        refine le_trans (add_le_add le_rfl hser) ?_
        rw [← ENNReal.ofReal_add hG0 (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · 
    have hG0 : 0 ≤ 136 * s + 200 + K3p * σ := by linarith
    have hlint := lint_res w O hO M Δ hM x hx Usage.ops (136 * s + 200 + K3p * σ) hG0
      (fun _ => 68) (fun _ => by norm_num)
      (fun z hz ω out hout hX => by
        obtain ⟨-, -, h3⟩ := sample_pt w hw O hO C hC M Δ hM hMΔ x hx K3 h32 z hz ω out hout hX
        have h3' : (out.usage.ops : ℝ) ≤
            17 * (4 * out.tFinal + 8 * s + 10) + 30 + K3 * slog (1 / p) := h3
        show (out.usage.ops : ℝ) ≤ _ + ∑ k ∈ Finset.range out.tFinal, (68 : ℝ)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        linarith)
    have hser := unit_series 68 (by norm_num) t0 m hm0 hm1 hmj
    calc _ ≤ _ := hlint
      _ ≤ ENNReal.ofReal ((40000000 + 9 * K3p) * σ) *
            stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) := by
        refine emr ?_
        refine le_trans (add_le_add le_rfl hser) ?_
        rw [← ENNReal.ofReal_add hG0 (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
end F16
end OnlineRealSampling.Exact
open OnlineRealSampling.Exact
theorem solution :
    ∃ K : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ (O : CDFOracle) (C : ℝ → ℝ → ℝ), O.Valid →
      CostBound w O.toOracleAccess C → ∀ M Δ : ℕ, 1 ≤ M → M ≤ Δ → ∀ x : ℕ, 0 < pmf O.F x →
        ∫⁻ p in sampleEvent w O.toOracleAccess M Δ x,
            sampleRes w O.toOracleAccess M Δ Usage.time p ∂(stepMeasure M) ≤
          ENNReal.ofReal K * (ENNReal.ofReal (C x (2 * Δ / pmf O.F x)) +
            ENNReal.ofReal (slog (x + 1 / pmf O.F x)) *
              ∑' j : ℕ, ENNReal.ofReal (C (2 * x) (2 ^ j / pmf O.F x) / 2 ^ j)) *
            stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) ∧
        ∫⁻ p in sampleEvent w O.toOracleAccess M Δ x,
            sampleRes w O.toOracleAccess M Δ Usage.calls p ∂(stepMeasure M) ≤
          ENNReal.ofReal (K * slog (x + 1 / pmf O.F x)) *
            stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) ∧
        ∫⁻ p in sampleEvent w O.toOracleAccess M Δ x,
            sampleRes w O.toOracleAccess M Δ Usage.ops p ∂(stepMeasure M) ≤
          ENNReal.ofReal (K * slog (x + 1 / pmf O.F x)) *
            stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) :=
  OnlineRealSampling.Exact.F16.p57
