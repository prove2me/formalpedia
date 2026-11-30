-- Prove2me | solution 1 for MSCAlg.poly_coreZ
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:42:20.017135+00:00
-- url     : https://prove2.me/submissions/0d9e6f5b-27b3-4053-91e3-9b1c67309cc4

import Definitions.hex_2e.hex_76.Def_MultiSpinCounting_Positive_MSCAlgDefs
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_31.hex_b4.Def_ChvatalOneHard398_SAT_PolyBridge
import Theorems.hex_a2.hex_2c.Thm_FptBridge_poly_foldl
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow
noncomputable section

namespace MSCAlg
open MultiSpinCounting.Positive OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PA1

theorem encQ_len (x : ℚ) : (enc x).length = 7 + 2 * x.num.natAbs.size + x.den.size := by
  have h := Ratio.encode_length x
  simp only [Nat.size_eq_bits_len] at h
  exact h

theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size :=
  Nat.size_le.2 (by rw [pow_add]; exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b))

theorem size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  apply Nat.size_le.2
  have h1 := Nat.lt_size_self a
  have h2 := Nat.lt_size_self b
  have h3 : 2 ^ a.size ≤ 2 ^ max a.size b.size := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h4 : 2 ^ b.size ≤ 2 ^ max a.size b.size := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  rw [pow_succ]; omega

theorem numden_le (a : ℤ) (b : ℕ) (hb : b ≠ 0) :
    ((a : ℚ) / (b : ℚ)).num.natAbs ≤ a.natAbs ∧ ((a : ℚ) / (b : ℚ)).den ≤ b := by
  obtain ⟨c, h1, h2⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den a (d := (b : ℤ)) (by exact_mod_cast hb)
  have hc : c ≠ 0 := by rintro rfl; simp at h2; exact hb h2
  have hc1 : 1 ≤ c.natAbs := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 hc)
  have e1 := congrArg Int.natAbs h1
  have e2 := congrArg Int.natAbs h2
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.cast_natCast] at e1 e2
  constructor
  · exact (Nat.le_mul_of_pos_left _ hc1).trans e1.symm.le
  · exact (Nat.le_mul_of_pos_left _ hc1).trans e2.symm.le

theorem size_le_of_le {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size := Nat.size_le_size h

theorem rat_mul_size (x y : ℚ) : (enc (x * y)).length ≤ (enc x).length + (enc y).length := by
  have he : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    push_cast
    rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den]
  have hb : x.den * y.den ≠ 0 := Nat.mul_ne_zero x.den_nz y.den_nz
  obtain ⟨h1, h2⟩ := numden_le (x.num * y.num) (x.den * y.den) hb
  rw [← he] at h1 h2
  rw [Int.natAbs_mul] at h1
  have s1 := (size_le_of_le h1).trans (size_mul_le _ _)
  have s2 := (size_le_of_le h2).trans (size_mul_le _ _)
  rw [encQ_len, encQ_len, encQ_len]; omega

theorem rat_add_size (x y : ℚ) : (enc (x + y)).length ≤ 3 * ((enc x).length + (enc y).length) := by
  have he : x + y = ((x.num * y.den + y.num * x.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp
  have hb : x.den * y.den ≠ 0 := Nat.mul_ne_zero x.den_nz y.den_nz
  obtain ⟨h1, h2⟩ := numden_le (x.num * y.den + y.num * x.den) (x.den * y.den) hb
  rw [← he] at h1 h2
  have h1' := h1.trans (Int.natAbs_add_le _ _)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1'
  have s1 := (size_le_of_le h1').trans (size_add_le _ _)
  have s3 := size_mul_le x.num.natAbs y.den
  have s4 := size_mul_le y.num.natAbs x.den
  have s2 := (size_le_of_le h2).trans (size_mul_le _ _)
  rw [encQ_len, encQ_len, encQ_len]
  have : max (x.num.natAbs * y.den).size (y.num.natAbs * x.den).size ≤
      x.num.natAbs.size + y.den.size + y.num.natAbs.size + x.den.size := by
    rcases le_total (x.num.natAbs * y.den).size (y.num.natAbs * x.den).size with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  omega

theorem rat_inv_size (x : ℚ) : (enc x⁻¹).length ≤ 2 * (enc x).length := by
  by_cases hx : x = 0
  · subst hx; simp [encQ_len]
  have h1 : x⁻¹.num.natAbs = x.den := by
    rw [Rat.num_inv]; simp [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.2 hx)]
  have h2 : x⁻¹.den = x.num.natAbs := Rat.den_inv_of_ne_zero hx
  rw [encQ_len, encQ_len, h1, h2]; omega

theorem rat_div_size (x y : ℚ) : (enc (x / y)).length ≤ (enc x).length + 2 * (enc y).length := by
  rw [div_eq_mul_inv]
  exact (rat_mul_size x y⁻¹).trans (by have := rat_inv_size y; omega)

theorem natDiv_poly : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
theorem natSize_poly : Poly (fun x : ℕ => Nat.size x) := ⟨PolyProgram.natSize⟩

theorem sumL_poly : Poly sumL := by
  have h : Poly (fun x : List ℚ × ℚ => x.1.foldl (·+·) x.2) := ⟨PolyProgram.ratFoldAdd⟩
  exact Poly.comp (g := fun xs : List ℚ => (xs, (0:ℚ))) h (Poly.pair Poly.identity (Automatic.Poly.const 0))

theorem prodL_poly : Poly prodL := by
  have h : Poly (fun x : List ℚ × ℚ => x.1.foldl (·*·) x.2) := ⟨PolyProgram.ratFoldMul⟩
  exact Poly.comp (g := fun xs : List ℚ => (xs, (1:ℚ))) h (Poly.pair Poly.identity (Automatic.Poly.const 1))

theorem minL_eq (xs : List ℚ) :
    minL xs = xs.foldl (fun b a => if decide (a < b) then a else b) (xs.head?.getD 0) := by
  unfold minL
  rw [List.headD_eq_head?_getD]
  congr 1
  funext b a
  by_cases h : a < b
  · simp [h, min_eq_right h.le]
  · simp [h, min_eq_left (not_lt.1 h)]

theorem maxL_eq (xs : List ℚ) :
    maxL xs = xs.foldl (fun b a => if decide (b < a) then a else b) (xs.head?.getD 0) := by
  unfold maxL
  rw [List.headD_eq_head?_getD]
  congr 1
  funext b a
  by_cases h : b < a
  · simp [h, max_eq_right h.le]
  · simp [h, max_eq_left (not_lt.1 h)]

theorem minL_poly : Poly minL := by
  have hp : Poly (fun x : ℚ × ℚ => decide (x.2 < x.1)) := Poly.rat_lt_comp Poly.snd Poly.fst
  have hc : Poly (fun x : List ℚ × ℚ =>
      x.1.foldl (fun b a => if decide (a < b) then a else b) x.2) :=
    ⟨PolyProgram.listChoose (p := fun x : ℚ × ℚ => decide (x.2 < x.1)) hp.program 0⟩
  have he : minL = fun xs => (fun x : List ℚ × ℚ =>
      x.1.foldl (fun b a => if decide (a < b) then a else b) x.2) (xs, xs.head?.getD 0) :=
    funext minL_eq
  rw [he]
  exact Poly.comp hc (Poly.pair Poly.identity (Poly.list_head 0))

theorem maxL_poly : Poly maxL := by
  have hp : Poly (fun x : ℚ × ℚ => decide (x.1 < x.2)) := Poly.rat_lt_comp Poly.fst Poly.snd
  have hc : Poly (fun x : List ℚ × ℚ =>
      x.1.foldl (fun b a => if decide (b < a) then a else b) x.2) :=
    ⟨PolyProgram.listChoose (p := fun x : ℚ × ℚ => decide (x.1 < x.2)) hp.program 0⟩
  have he : maxL = fun xs => (fun x : List ℚ × ℚ =>
      x.1.foldl (fun b a => if decide (b < a) then a else b) x.2) (xs, xs.head?.getD 0) :=
    funext maxL_eq
  rw [he]
  exact Poly.comp hc (Poly.pair Poly.identity (Poly.list_head 0))

section Comb
variable {α : Type} [Coding α]
theorem natMul_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun a => f a * g a) :=
  Poly.comp Poly.nat_mul (Poly.pair hf hg)
theorem natAdd_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun a => f a + g a) :=
  Poly.comp Poly.nat_add (Poly.pair hf hg)
theorem natSub_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun a => f a - g a) :=
  Poly.comp Poly.nat_sub (Poly.pair hf hg)
theorem natDiv_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun a => f a / g a) :=
  Poly.comp natDiv_poly (Poly.pair hf hg)
theorem ratDiv_c {f g : α → ℚ} (hf : Poly f) (hg : Poly g) : Poly (fun a => f a / g a) :=
  Poly.comp Poly.rat_div (Poly.pair hf hg)
theorem ratOfNat_c {f : α → ℕ} (hf : Poly f) : Poly (fun a => (f a : ℚ)) :=
  Poly.comp Poly.rat_ofNat hf
theorem drop_c {β : Type} [Coding β] [Inhabited β] {f : α → List β} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).drop (g a)) :=
  Poly.comp QMCNumericRuntime.parser_drop_poly (Poly.pair hf hg)
theorem append_c {β : Type} [Coding β] [Inhabited β] {f g : α → List β}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => f a ++ g a) :=
  Poly.comp Poly.list_append (Poly.pair hf hg)
theorem cons_c {β : Type} [Coding β] {f : α → β} {g : α → List β}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => f a :: g a) :=
  Poly.comp Poly.list_cons (Poly.pair hf hg)
theorem length_c {β : Type} [Coding β] [Inhabited β] {f : α → List β} (hf : Poly f) :
    Poly (fun a => (f a).length) := Poly.comp Poly.list_length hf
theorem bits_poly : Poly (Nat.bits : ℕ → List Bool) := by
  let P : PolyProgram Nat.bits id (Nat.bits : ℕ → List Bool) :=
    (PolyProgram.identity (id : List Bool → List Bool)).recode Nat.bits (fun _ => rfl) (fun _ => rfl)
  exact ⟨(P.comp BooleanLists.packProgram).congr _ (fun _ => rfl)⟩
theorem bits_c {f : α → ℕ} (hf : Poly f) : Poly (fun a => (f a).bits) := Poly.comp bits_poly hf
theorem ratMax_c {f g : α → ℚ} (hf : Poly f) (hg : Poly g) : Poly (fun a => max (f a) (g a)) := by
  have he : (fun a => max (f a) (g a)) = fun a => if f a ≤ g a then g a else f a :=
    funext fun a => max_def _ _
  rw [he]; exact Poly.ite_prop (Poly.rat_le_comp hf hg) hg hf
theorem ratMin_c {f g : α → ℚ} (hf : Poly f) (hg : Poly g) : Poly (fun a => min (f a) (g a)) := by
  have he : (fun a => min (f a) (g a)) = fun a => if f a ≤ g a then f a else g a :=
    funext fun a => min_def _ _
  rw [he]; exact Poly.ite_prop (Poly.rat_le_comp hf hg) hf hg
end Comb

theorem pow2_fold (l : List Bool) (g : ℕ) : l.foldl (fun g _ => 2 * g) g = g * 2 ^ l.length := by
  induction l generalizing g with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, List.length_cons, pow_succ]; ring

theorem pow2_poly : Poly (fun l : List Bool => (2 : ℕ) ^ l.length) := by
  have hop : Poly (fun p : List Bool × (ℕ × Bool) => 2 * p.2.1) :=
    natMul_c (Automatic.Poly.const 2) (Poly.comp Poly.fst Poly.snd)
  have h := FptBridge.poly_foldl_grow (α := List Bool) (β := Bool) (γ := ℕ)
    (op := fun _ g _ => 2 * g) (xs := id) (g0 := fun _ => 1) hop Poly.identity (Automatic.Poly.const 1) 2 0
    (by
      intro a g b
      show (Nat.bits (2 * g)).length ≤ (Nat.bits g).length + 2 * (2 * (enc b).length + 1) + _
      rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
      have := (show (2 * g).size ≤ 2 + g.size from Nat.size_le.2 (by rw [pow_add]; exact Nat.mul_lt_mul'' (by norm_num) (Nat.lt_size_self g)))
      simp only [Polynomial.eval_zero]
      omega)
  have he : (fun l : List Bool => (2 : ℕ) ^ l.length) = fun l => (id l).foldl (fun g _ => 2 * g) 1 := by
    funext l; rw [id, pow2_fold, one_mul]
  rw [he]; exact h

def capA (n d : ℕ) : List Bool :=
  if d * 2 ^ n.bits.length ≤ n * 2 ^ d.bits.length then true :: n.bits else n.bits
def capB (Pl : List Bool) (d : ℕ) : List Bool := d.bits ++ Pl
def eu (Pl : List Bool) (n d : ℕ) : ℕ := ((capA n d).drop (capB Pl d).length).length
def ev (Pl : List Bool) (n d : ℕ) : ℕ := ((capB Pl d).drop (capA n d).length).length

theorem two_pow_size_le (n : ℕ) (hn : 0 < n) : 2 ^ n.size ≤ 2 * n := by
  have hs := Nat.size_pos.2 hn
  have h : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.1 (by omega)
  have h1 : n.size = n.size - 1 + 1 := by omega
  rw [h1, pow_succ]; omega

theorem log_eq (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    Int.log 2 ((n : ℚ) / d) = ((capA n d).length : ℤ) - 1 - d.size := by
  have hy : 0 < (n : ℚ) / d := by positivity
  have hn1 := Nat.lt_size_self n
  have hd1 := Nat.lt_size_self d
  have hn2 := two_pow_size_le n hn
  have hd2 := two_pow_size_le d hd
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  have hdq : (0:ℚ) < d := by exact_mod_cast hd
  suffices H : ((2:ℕ):ℚ) ^ (((capA n d).length : ℤ) - 1 - d.size) ≤ (n:ℚ)/d ∧
      (n:ℚ)/d < ((2:ℕ):ℚ) ^ (((capA n d).length : ℤ) - 1 - d.size + 1) by
    apply le_antisymm
    · have := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hy).1 H.2; omega
    · exact (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hy).1 H.1
  simp only [Nat.cast_ofNat]
  unfold capA
  simp only [Nat.size_eq_bits_len]
  split_ifs with hc
  · rw [List.length_cons, Nat.size_eq_bits_len]
    have e1 : ((n.size + 1 : ℕ) : ℤ) - 1 - d.size = (n.size : ℤ) - d.size := by push_cast; ring
    have e2 : (n.size : ℤ) - d.size + 1 = ((n.size + 1 : ℕ) : ℤ) - d.size := by
      push_cast; ring
    rw [e1, e2, zpow_sub₀ two_ne_zero, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast,
      zpow_natCast]
    have hp1 : (0:ℚ) < 2 ^ d.size := by positivity
    constructor
    · rw [div_le_div_iff₀ hp1 hdq]
      exact_mod_cast (by linarith : 2 ^ n.size * d ≤ n * 2 ^ d.size)
    · rw [div_lt_div_iff₀ hdq hp1]
      have : n * 2 ^ d.size < 2 ^ (n.size + 1) * d := by
        rw [pow_succ]
        calc n * 2 ^ d.size ≤ n * (2 * d) := Nat.mul_le_mul_left _ hd2
          _ < 2 ^ n.size * (2 * d) := Nat.mul_lt_mul_of_pos_right hn1 (by omega)
          _ = 2 ^ n.size * 2 * d := by ring
      exact_mod_cast this
  · have e1 : ((n.size : ℕ) : ℤ) - 1 - d.size = (n.size : ℤ) - 1 - d.size := rfl
    have e2 : ((n.size : ℕ) : ℤ) - 1 - d.size + 1 = (n.size : ℤ) - d.size := by ring
    rw [Nat.size_eq_bits_len, e2, zpow_sub₀ two_ne_zero, zpow_sub₀ two_ne_zero, zpow_sub₀ two_ne_zero, zpow_natCast,
      zpow_natCast, zpow_one]
    have hp1 : (0:ℚ) < 2 ^ d.size := by positivity
    push Not at hc
    constructor
    · rw [div_div, div_le_div_iff₀ (by positivity) hdq]
      have : 2 ^ n.size * d ≤ n * (2 * 2 ^ d.size) := by
        calc 2 ^ n.size * d ≤ (2 * n) * d := Nat.mul_le_mul_right _ hn2
          _ ≤ (2 * n) * 2 ^ d.size := Nat.mul_le_mul_left _ hd1.le
          _ = n * (2 * 2 ^ d.size) := by ring
      exact_mod_cast this
    · rw [div_lt_div_iff₀ hdq hp1]
      exact_mod_cast (by linarith : n * 2 ^ d.size < 2 ^ n.size * d)

theorem e_eq (P : ℕ) (Pl : List Bool) (hP : Pl.length = P) (n d : ℕ) :
    ((capA n d).length : ℤ) - 1 - d.size - P + 1 = (eu Pl n d : ℤ) - ev Pl n d := by
  simp only [eu, ev, capB, List.length_drop, List.length_append, hP, Nat.size_eq_bits_len]
  omega

theorem ceil_div_nat (a b : ℕ) (hb : 0 < b) :
    ⌈(a : ℚ) / b⌉ = (((a + b - 1) / b : ℕ) : ℤ) := by
  rw [Int.ceil_eq_iff]
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  set q := (a + b - 1) / b
  set r := (a + b - 1) % b
  have hbq : (0:ℚ) < b := by exact_mod_cast hb
  have hA : a ≤ q * b := by
    rw [mul_comm]; clear_value q r; generalize b * q = m at h1 ⊢; omega
  have hB : q * b < a + b := by
    rw [mul_comm]; clear_value q r; generalize b * q = m at h1 ⊢; omega
  push_cast
  constructor
  · rw [lt_div_iff₀ hbq]
    have : (q:ℚ) * b < a + b := by exact_mod_cast hB
    linarith
  · rw [div_le_iff₀ hbq]
    exact_mod_cast hA

theorem rdown_formula (P : ℕ) (Pl : List Bool) (hP : Pl.length = P) (n d : ℕ) (hn : 0 < n)
    (hd : 0 < d) : rdownQ P ((n : ℚ) / d) =
      ((2 ^ eu Pl n d * ((n * 2 ^ ev Pl n d) / (d * 2 ^ eu Pl n d)) : ℕ) : ℚ) /
        ((2 ^ ev Pl n d : ℕ) : ℚ) := by
  unfold rdownQ
  rw [log_eq n d hn hd, e_eq P Pl hP, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  have hq : (n : ℚ) / d / (2 ^ eu Pl n d / 2 ^ ev Pl n d) =
      ((n * 2 ^ ev Pl n d : ℕ) : ℚ) / ((d * 2 ^ eu Pl n d : ℕ) : ℚ) := by
    push_cast; field_simp
  rw [hq, Rat.floor_natCast_div_natCast, ← Int.natCast_div, Int.cast_natCast]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem rup_formula (P : ℕ) (Pl : List Bool) (hP : Pl.length = P) (n d : ℕ) (hn : 0 < n)
    (hd : 0 < d) : rupQ P ((n : ℚ) / d) =
      ((2 ^ eu Pl n d * ((n * 2 ^ ev Pl n d + d * 2 ^ eu Pl n d - 1) / (d * 2 ^ eu Pl n d)) : ℕ)
        : ℚ) / ((2 ^ ev Pl n d : ℕ) : ℚ) := by
  unfold rupQ
  rw [log_eq n d hn hd, e_eq P Pl hP, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  have hq : (n : ℚ) / d / (2 ^ eu Pl n d / 2 ^ ev Pl n d) =
      ((n * 2 ^ ev Pl n d : ℕ) : ℚ) / ((d * 2 ^ eu Pl n d : ℕ) : ℚ) := by
    push_cast; field_simp
  rw [hq, ceil_div_nat _ _ (by positivity), Int.cast_natCast]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem intH (z : ℤ) (L : ℕ) (h : |z| ≤ 2 ^ L) : HasHeight (z : ℚ) L := by
  refine ⟨by simpa using h, ?_⟩
  simp only [Rat.den_intCast, Nat.cast_one]
  exact one_le_pow₀ (by norm_num)

theorem height_pow_mul (P : ℕ) (e m : ℤ) (h0 : 0 ≤ m) (h1 : m ≤ 2 ^ P) :
    HasHeight ((2 : ℚ) ^ e * (m : ℚ)) (P + e.natAbs) := by
  rcases Int.natAbs_eq e with he | he
  · set k := e.natAbs
    rw [he, zpow_natCast]
    have : (2 : ℚ) ^ k * (m : ℚ) = ((2 ^ k * m : ℤ) : ℚ) := by push_cast; ring
    rw [this]
    apply intH
    rw [abs_of_nonneg (by positivity), pow_add, mul_comm ((2:ℤ) ^ P)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · set k := e.natAbs
    rw [he, zpow_neg, zpow_natCast]
    have : ((2 : ℚ) ^ k)⁻¹ * (m : ℚ) = (m : ℚ) / ((2 ^ k : ℤ) : ℚ) := by push_cast; ring
    rw [this]
    exact HasHeight.div (intH m P (by rwa [abs_of_nonneg h0])) (intH _ k (by rw [abs_of_nonneg (by positivity)]))

theorem log_bound (r : ℚ) (hr : 0 < r) (H : ℕ) (h : HasHeight r H) :
    -(H : ℤ) ≤ Int.log 2 r ∧ Int.log 2 r ≤ H := by
  have hnum : 0 < r.num := Rat.num_pos.2 hr
  have hden : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  have hrr : r = (r.num : ℚ) / r.den := (Rat.num_div_den r).symm
  have h1 : (r.num : ℚ) ≤ 2 ^ H := by
    have := h.1; rw [abs_of_pos hnum] at this; exact_mod_cast this
  have h2 : (r.den : ℚ) ≤ 2 ^ H := by have := h.2; exact_mod_cast this
  have hn1 : (1 : ℚ) ≤ r.num := by exact_mod_cast hnum
  have hd1 : (1 : ℚ) ≤ r.den := by exact_mod_cast r.den_pos
  constructor
  · apply (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hr).1
    rw [zpow_neg, zpow_natCast, Nat.cast_ofNat, hrr]
    rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hden]
    nlinarith
  · have : r < ((2:ℕ):ℚ) ^ ((H : ℤ) + 1) := by
      rw [Nat.cast_ofNat, zpow_add_one₀ two_ne_zero, zpow_natCast, hrr, div_lt_iff₀ hden]
      nlinarith
    have := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hr).1 this
    omega

theorem mantissa_bounds (P : ℕ) (y : ℚ) (hy : 0 < y) :
    0 ≤ ⌊y / (2 : ℚ) ^ (Int.log 2 y - (P : ℤ) + 1)⌋ ∧
    ⌊y / (2 : ℚ) ^ (Int.log 2 y - (P : ℤ) + 1)⌋ ≤ 2 ^ P ∧
    0 ≤ ⌈y / (2 : ℚ) ^ (Int.log 2 y - (P : ℤ) + 1)⌉ ∧
    ⌈y / (2 : ℚ) ^ (Int.log 2 y - (P : ℤ) + 1)⌉ ≤ 2 ^ P := by
  set L := Int.log 2 y
  have h1 : ((2:ℕ):ℚ) ^ L ≤ y := Int.zpow_log_le_self (by norm_num) hy
  have h2 : y < ((2:ℕ):ℚ) ^ (L + 1) := Int.lt_zpow_succ_log_self (by norm_num) y
  rw [Nat.cast_ofNat] at h1 h2
  have hpos : (0:ℚ) < 2 ^ (L - (P:ℤ) + 1) := by positivity
  have hup : y / 2 ^ (L - (P:ℤ) + 1) < 2 ^ P := by
    rw [div_lt_iff₀ hpos]
    calc y < 2 ^ (L + 1) := h2
      _ = (2:ℚ) ^ ((P:ℤ) + (L - P + 1)) := by congr 1; ring
      _ = 2 ^ P * 2 ^ (L - (P:ℤ) + 1) := by rw [zpow_add₀ two_ne_zero, zpow_natCast]
  have hlo : 0 ≤ y / 2 ^ (L - (P:ℤ) + 1) := by positivity
  refine ⟨Int.floor_nonneg.2 hlo, ?_, Int.ceil_nonneg hlo, ?_⟩
  · have := Int.floor_le_floor hup.le
    rw [show ((2:ℚ) ^ P) = ((2 ^ P : ℤ) : ℚ) by push_cast; rfl, Int.floor_intCast] at this
    exact this
  · rw [Int.ceil_le]; push_cast; exact hup.le

theorem height_round (P : ℕ) (d : Bool) (y : ℚ) (hy : 0 < y) :
    HasHeight (if d then rdownQ P y else rupQ P y) (P + (Int.log 2 y - (P : ℤ) + 1).natAbs) := by
  obtain ⟨a1, a2, a3, a4⟩ := mantissa_bounds P y hy
  cases d
  · exact height_pow_mul P _ _ a3 (by exact_mod_cast a4)
  · exact height_pow_mul P _ _ a1 (by exact_mod_cast a2)

theorem size_clamp : ∃ D : Polynomial ℕ, ∀ (P : ℕ) (d : Bool) (x lo hi : ℚ),
    (enc (clampRound P d x lo hi)).length ≤ D.eval (P + (enc lo).length + (enc hi).length) := by
  refine ⟨6 * Polynomial.X + 13, ?_⟩
  intro P d x lo hi
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  unfold clampRound
  by_cases hc : 0 < lo ∧ lo ≤ hi
  · rw [if_pos hc]
    obtain ⟨hlo, hlh⟩ := hc
    set y := max lo (min x hi)
    have hy1 : lo ≤ y := le_max_left _ _
    have hy2 : y ≤ hi := max_le hlh (min_le_right _ _)
    have hy : 0 < y := lt_of_lt_of_le hlo hy1
    have Hl := log_bound lo hlo _ (Ratio.height_length lo)
    have Hh := log_bound hi (lt_of_lt_of_le hlo hlh) _ (Ratio.height_length hi)
    have m1 := Int.log_mono_right (b := 2) hlo hy1
    have m2 := Int.log_mono_right (b := 2) hy hy2
    have hH := height_round P d y hy
    have hb : (Int.log 2 y - (P : ℤ) + 1).natAbs ≤
        P + 1 + (Ratio.encode lo).length + (Ratio.encode hi).length := by
      omega
    have := Ratio.length_height (hH.mono (Nat.add_le_add_left hb P))
    show (Ratio.encode (if d = true then rdownQ P y else rupQ P y)).length ≤
      6 * (P + (Ratio.encode lo).length + (Ratio.encode hi).length) + 13
    omega
  · rw [if_neg hc]
    have := Ratio.length_height (HasHeight.one 0)
    show (Ratio.encode 1).length ≤ _
    omega

def coreR (down : Bool) (Pl : List Bool) (n d : ℕ) : ℚ :=
  if down then
    ((2 ^ eu Pl n d * ((n * 2 ^ ev Pl n d) / (d * 2 ^ eu Pl n d)) : ℕ) : ℚ) / ((2 ^ ev Pl n d : ℕ) : ℚ)
  else
    ((2 ^ eu Pl n d * ((n * 2 ^ ev Pl n d + d * 2 ^ eu Pl n d - 1) / (d * 2 ^ eu Pl n d)) : ℕ) : ℚ) /
      ((2 ^ ev Pl n d : ℕ) : ℚ)

theorem int_parts_poly : Poly (fun z : ℤ => (decide (z < 0), z.natAbs)) :=
  ⟨(PolyProgram.identity (Signed.encode)).recode id (fun _ => rfl) (fun _ => rfl)⟩
theorem int_natAbs_poly : Poly (fun z : ℤ => z.natAbs) :=
  Poly.comp (f := fun x : Bool × ℕ => x.2) Poly.snd int_parts_poly
theorem rat_parts_poly : Poly (fun q : ℚ => (q.num, q.den)) :=
  ⟨(PolyProgram.identity (Ratio.encode)).recode id (fun _ => rfl) (fun _ => rfl)⟩
theorem rat_num_poly : Poly (fun q : ℚ => q.num) :=
  Poly.comp (f := fun x : ℤ × ℕ => x.1) Poly.fst rat_parts_poly
theorem rat_den_poly : Poly (fun q : ℚ => q.den) :=
  Poly.comp (f := fun x : ℤ × ℕ => x.2) Poly.snd rat_parts_poly

theorem capA_poly : Poly (fun z : ℕ × ℕ => capA z.1 z.2) := by
  unfold capA
  exact Poly.ite_prop
    (Poly.nat_le_comp (natMul_c Poly.snd (Poly.comp (f := fun l : List Bool => (2:ℕ) ^ l.length) pow2_poly (bits_c Poly.fst)))
      (natMul_c Poly.fst (Poly.comp (f := fun l : List Bool => (2:ℕ) ^ l.length) pow2_poly (bits_c Poly.snd))))
    (cons_c (Automatic.Poly.const true) (bits_c Poly.fst)) (bits_c Poly.fst)

theorem coreR_poly :
    Poly (fun z : Bool × (List Bool × (ℕ × ℕ)) => coreR z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have hn : Poly (fun z : Bool × (List Bool × (ℕ × ℕ)) => z.2.2.1) :=
    Poly.comp Poly.fst (Poly.comp Poly.snd Poly.snd)
  have hd : Poly (fun z : Bool × (List Bool × (ℕ × ℕ)) => z.2.2.2) :=
    Poly.comp Poly.snd (Poly.comp Poly.snd Poly.snd)
  have hPl : Poly (fun z : Bool × (List Bool × (ℕ × ℕ)) => z.2.1) := Poly.comp Poly.fst Poly.snd
  have hA : Poly (fun z : Bool × (List Bool × (ℕ × ℕ)) => capA z.2.2.1 z.2.2.2) :=
    Poly.comp capA_poly (Poly.comp Poly.snd Poly.snd)
  have hB : Poly (fun z : Bool × (List Bool × (ℕ × ℕ)) => capB z.2.1 z.2.2.2) :=
    append_c (f := fun z : Bool × (List Bool × (ℕ × ℕ)) => z.2.2.2.bits) (bits_c hd) hPl
  have hU : Poly (fun z : Bool × (List Bool × (ℕ × ℕ)) => 2 ^ eu z.2.1 z.2.2.1 z.2.2.2) :=
    Poly.comp (f := fun l : List Bool => (2:ℕ) ^ l.length) pow2_poly (drop_c hA (length_c hB))
  have hV : Poly (fun z : Bool × (List Bool × (ℕ × ℕ)) => 2 ^ ev z.2.1 z.2.2.1 z.2.2.2) :=
    Poly.comp (f := fun l : List Bool => (2:ℕ) ^ l.length) pow2_poly (drop_c hB (length_c hA))
  unfold coreR
  exact Poly.ite Poly.fst
    (ratDiv_c (ratOfNat_c (natMul_c hU (natDiv_c (natMul_c hn hV) (natMul_c hd hU)))) (ratOfNat_c hV))
    (ratDiv_c (ratOfNat_c (natMul_c hU (natDiv_c
      (natSub_c (natAdd_c (natMul_c hn hV) (natMul_c hd hU)) (Automatic.Poly.const 1))
      (natMul_c hd hU)))) (ratOfNat_c hV))

theorem clampRound_eq (Pl : List Unit) (d : Bool) (x lo hi : ℚ) :
    clampRound Pl.length d x lo hi =
      if (decide (0 < lo) && decide (lo ≤ hi)) then
        coreR d (Pl.map (fun _ => false)) (max lo (min x hi)).num.natAbs (max lo (min x hi)).den
      else 1 := by
  unfold clampRound
  by_cases hc : 0 < lo ∧ lo ≤ hi
  · have hc' : (decide (0 < lo) && decide (lo ≤ hi)) = true := by simp [hc.1, hc.2]
    rw [if_pos hc, if_pos hc']
    set y := max lo (min x hi)
    have hy : 0 < y := lt_of_lt_of_le hc.1 (le_max_left _ _)
    have hnum : 0 < y.num := Rat.num_pos.2 hy
    have hyq : y = ((y.num.natAbs : ℕ) : ℚ) / ((y.den : ℕ) : ℚ) := by
      have h1 : ((y.num.natAbs : ℕ) : ℤ) = y.num := Int.natAbs_of_nonneg hnum.le
      rw [← Int.cast_natCast (R := ℚ) y.num.natAbs, h1]; exact (Rat.num_div_den y).symm
    have hn : 0 < y.num.natAbs := Int.natAbs_pos.2 hnum.ne'
    have hP : (Pl.map (fun _ => false)).length = Pl.length := List.length_map _
    cases d
    · rw [hyq, rup_formula Pl.length _ hP _ _ hn y.den_pos, ← hyq]; rfl
    · rw [hyq, rdown_formula Pl.length _ hP _ _ hn y.den_pos, ← hyq]; rfl
  · have hc' : (decide (0 < lo) && decide (lo ≤ hi)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_contra h; push Not at h; exact hc h
    rw [if_neg hc, hc']; rfl

theorem clampRound_poly :
    Poly (fun x : (List Unit × Bool) × (ℚ × (ℚ × ℚ)) =>
      clampRound x.1.1.length x.1.2 x.2.1 x.2.2.1 x.2.2.2) := by
  have he := funext (fun x : (List Unit × Bool) × (ℚ × (ℚ × ℚ)) =>
    clampRound_eq x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
  rw [he]
  have hlo : Poly (fun x : (List Unit × Bool) × (ℚ × (ℚ × ℚ)) => x.2.2.1) :=
    Poly.comp Poly.fst (Poly.comp Poly.snd Poly.snd)
  have hhi : Poly (fun x : (List Unit × Bool) × (ℚ × (ℚ × ℚ)) => x.2.2.2) :=
    Poly.comp Poly.snd (Poly.comp Poly.snd Poly.snd)
  have hx : Poly (fun x : (List Unit × Bool) × (ℚ × (ℚ × ℚ)) => x.2.1) :=
    Poly.comp Poly.fst Poly.snd
  have hY := ratMax_c hlo (ratMin_c hx hhi)
  have hmap : Poly (fun x : (List Unit × Bool) × (ℚ × (ℚ × ℚ)) => x.1.1.map (fun _ => false)) :=
    Poly.list_map (f := fun _ _ => false) (Automatic.Poly.const false) (Poly.comp Poly.fst Poly.fst)
  have hcore := Poly.comp coreR_poly (Poly.pair (Poly.comp Poly.snd Poly.fst)
    (Poly.pair hmap (Poly.pair (Poly.comp int_natAbs_poly (Poly.comp rat_num_poly hY))
      (Poly.comp rat_den_poly hY))))
  exact Poly.ite (Poly.comp Poly.bool_and (Poly.pair
    (Poly.rat_lt_comp (Automatic.Poly.const 0) hlo) (Poly.rat_le_comp hlo hhi))) hcore
    (Automatic.Poly.const 1)

theorem enc_pow2 (k : ℕ) : (enc ((2 ^ k : ℕ) : ℚ)).length = 2 * k + 10 := by
  rw [encQ_len, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, Nat.size_pow, Nat.size_one]
  ring

theorem enc_inv_pow2 (k : ℕ) : (enc (((2 ^ k : ℕ) : ℚ)⁻¹)).length = k + 10 := by
  rw [encQ_len, Rat.inv_natCast_num_of_pos (by positivity), Rat.inv_natCast_den_of_pos (by positivity),
    Int.natAbs_one, Nat.size_pow, Nat.size_one]
  ring

theorem enc_one : (enc (1 : ℚ)).length = 10 := by
  rw [encQ_len]; simp

theorem not_size_rat_inv : ¬ ∃ c : ℕ, ∀ x : ℚ, (enc x⁻¹).length ≤ (enc x).length + c := by
  rintro ⟨c, h⟩
  have := h (((2 ^ (c + 1) : ℕ) : ℚ)⁻¹)
  rw [inv_inv, enc_pow2, enc_inv_pow2] at this
  omega

theorem not_size_rat_div :
    ¬ ∃ c : ℕ, ∀ x y : ℚ, (enc (x / y)).length ≤ (enc x).length + (enc y).length + c := by
  rintro ⟨c, h⟩
  have := h 1 (((2 ^ (c + 11) : ℕ) : ℚ)⁻¹)
  rw [one_div, inv_inv, enc_pow2, enc_inv_pow2, enc_one] at this
  omega

theorem not_size_rat_add :
    ¬ ∃ c : ℕ, ∀ x y : ℚ, (enc (x + y)).length ≤ (enc x).length + (enc y).length + c := by
  rintro ⟨c, h⟩
  set k := c + 6
  have := h 1 (((2 ^ k : ℕ) : ℚ)⁻¹)
  rw [enc_inv_pow2, enc_one] at this
  have he : (1 : ℚ) + ((2 ^ k : ℕ) : ℚ)⁻¹ = (((2 ^ k + 1 : ℕ) : ℤ) : ℚ) / (((2 ^ k : ℕ) : ℤ) : ℚ) := by
    push_cast; field_simp
  have hcop : Nat.Coprime (((2 ^ k + 1 : ℕ) : ℤ)).natAbs (((2 ^ k : ℕ) : ℤ)).natAbs := by
    simp only [Int.natAbs_natCast]
    rw [add_comm]; exact (Nat.coprime_add_self_left).2 (Nat.coprime_one_left _)
  have hpos : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by positivity
  have hd : ((((2 ^ k + 1 : ℕ) : ℤ) : ℚ) / (((2 ^ k : ℕ) : ℤ) : ℚ)).den = 2 ^ k := by
    have := Rat.den_div_eq_of_coprime hpos hcop; exact_mod_cast this
  rw [he, encQ_len, Rat.num_div_eq_of_coprime hpos hcop, hd] at this
  simp only [Int.natAbs_natCast] at this
  have h1 : (2 ^ k).size ≤ (2 ^ k + 1).size := Nat.size_le_size (by omega)
  rw [Nat.size_pow] at h1
  rw [Nat.size_pow] at this
  omega

theorem enc_mem_le {α : Type} [Coding α] {xs : List α} {a : α} (h : a ∈ xs) :
    (enc a).length ≤ (enc xs).length :=
  EncodedList.member_length enc xs a h

theorem enc_getD_le {α : Type} [Coding α] (xs : List α) (i : ℕ) (a0 : α) :
    (enc (xs[i]?.getD a0)).length ≤ (enc xs).length + (enc a0).length := by
  cases h : xs[i]? with
  | none => simp
  | some a =>
    have := enc_mem_le (xs := xs) (List.mem_of_getElem? h)
    simp only [Option.getD_some]; omega

theorem enc_headD_le {α : Type} [Coding α] (xs : List α) (a0 : α) :
    (enc (xs.head?.getD a0)).length ≤ (enc xs).length + (enc a0).length := by
  cases xs with
  | nil => simp
  | cons a t =>
    have := enc_mem_le (xs := a :: t) (List.mem_cons_self)
    simp only [List.head?_cons, Option.getD_some]; omega

theorem enc_max_le (a b : ℚ) : (enc (max a b)).length ≤ (enc a).length + (enc b).length := by
  rcases max_choice a b with h | h <;> rw [h] <;> omega

theorem enc_min_le (a b : ℚ) : (enc (min a b)).length ≤ (enc a).length + (enc b).length := by
  rcases min_choice a b with h | h <;> rw [h] <;> omega

theorem foldl_min_mem (xs : List ℚ) (b : ℚ) : xs.foldl min b = b ∨ xs.foldl min b ∈ xs := by
  induction xs generalizing b with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases ih (min b a) with h | h
    · rcases min_choice b a with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (by rw [h, h']; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem foldl_max_mem (xs : List ℚ) (b : ℚ) : xs.foldl max b = b ∨ xs.foldl max b ∈ xs := by
  induction xs generalizing b with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases ih (max b a) with h | h
    · rcases max_choice b a with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (by rw [h, h']; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem minL_mem (xs : List ℚ) : xs = [] ∨ minL xs ∈ xs := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons a t =>
    right
    rcases foldl_min_mem (a :: t) a with h | h
    · unfold minL; simp only [List.headD_cons]; rw [h]; exact List.mem_cons_self
    · unfold minL; simpa only [List.headD_cons] using h

theorem maxL_mem (xs : List ℚ) : xs = [] ∨ maxL xs ∈ xs := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons a t =>
    right
    rcases foldl_max_mem (a :: t) a with h | h
    · unfold maxL; simp only [List.headD_cons]; rw [h]; exact List.mem_cons_self
    · unfold maxL; simpa only [List.headD_cons] using h

theorem enc_minL_le (xs : List ℚ) : (enc (minL xs)).length ≤ (enc xs).length + 8 := by
  rcases minL_mem xs with h | h
  · subst h; show (Ratio.encode (minL [])).length ≤ _
    rw [Ratio.encode_length]; simp [minL]
  · have := enc_mem_le h; omega

theorem enc_maxL_le (xs : List ℚ) : (enc (maxL xs)).length ≤ (enc xs).length + 8 := by
  rcases maxL_mem xs with h | h
  · subst h; show (Ratio.encode (maxL [])).length ≤ _
    rw [Ratio.encode_length]; simp [maxL]
  · have := enc_mem_le h; omega

end PA1

theorem poly_natDiv : Poly (fun x : ℕ × ℕ => x.1 / x.2) := PA1.natDiv_poly

theorem poly_natSize : Poly (fun x : ℕ => Nat.size x) := PA1.natSize_poly

theorem size_rat_add : ∀ x y : ℚ, (enc (x + y)).length ≤ 3 * ((enc x).length + (enc y).length) :=
  PA1.rat_add_size

theorem size_rat_mul : ∃ c : ℕ, ∀ x y : ℚ, (enc (x * y)).length ≤ (enc x).length + (enc y).length + c :=
  ⟨0, fun x y => PA1.rat_mul_size x y⟩

theorem size_rat_div : ∀ x y : ℚ, (enc (x / y)).length ≤ (enc x).length + 2 * (enc y).length :=
  PA1.rat_div_size

theorem size_rat_inv : ∀ x : ℚ, (enc x⁻¹).length ≤ 2 * (enc x).length :=
  PA1.rat_inv_size

theorem poly_sumL : Poly sumL := PA1.sumL_poly

theorem poly_prodL : Poly prodL := PA1.prodL_poly

theorem poly_minL : Poly minL := PA1.minL_poly

theorem poly_maxL : Poly maxL := PA1.maxL_poly

theorem poly_clampRound :
    Poly (fun x : (List Unit × Bool) × (ℚ × (ℚ × ℚ)) =>
      clampRound x.1.1.length x.1.2 x.2.1 x.2.2.1 x.2.2.2) := PA1.clampRound_poly

theorem size_clampRound : ∃ D : Polynomial ℕ, ∀ (P : ℕ) (d : Bool) (x lo hi : ℚ),
    (enc (clampRound P d x lo hi)).length ≤ D.eval (P + (enc lo).length + (enc hi).length) :=
  PA1.size_clamp

end MSCAlg

end

noncomputable section

namespace MSCAlg
namespace PA2
open MultiSpinCounting.Positive OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

section PolyPart

variable {α : Type} [Coding α]

theorem tget_eq (T : Tab) (a c : ℕ) : tget T a c = (T[a]?.getD [])[c]?.getD 0 := by
  simp [tget, List.getD_eq_getElem?_getD]

@[fun_prop] theorem poly_tget {T : α → Tab} {a c : α → ℕ} (hT : Poly T) (ha : Poly a) (hc : Poly c) :
    Poly (fun x => tget (T x) (a x) (c x)) := by
  simp only [tget_eq]; fun_prop

theorem decide_pair_eq (p q : ℕ × ℕ) : decide (p = q) = (decide (p.1 = q.1) && decide (p.2 = q.2)) := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩; simp

theorem min_eq_ite (u v : ℕ) : min u v = if u ≤ v then u else v := by
  split_ifs with h <;> omega
theorem max_eq_ite (u v : ℕ) : max u v = if u ≤ v then v else u := by
  split_ifs with h <;> omega

@[fun_prop] theorem poly_nat_min {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => min (f x) (g x)) := by
  simp only [min_eq_ite]; fun_prop
@[fun_prop] theorem poly_nat_max {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => max (f x) (g x)) := by
  simp only [max_eq_ite]; fun_prop

theorem key_test (e : (ℕ × ℕ) × Tab) (u v : ℕ) : decide (e.1 = edgeKey u v) =
    (decide (e.1.1 = min u v) && decide (e.1.2 = max u v)) := by
  rw [decide_pair_eq]; rfl

theorem poly_adjL0 : Poly (fun x : EdgeL × (ℕ × ℕ) => adjL x.1 x.2.1 x.2.2) := by
  unfold adjL; simp only [key_test]; fun_prop
@[fun_prop] theorem poly_adjL {E : α → EdgeL} {u v : α → ℕ} (hE : Poly E) (hu : Poly u) (hv : Poly v) :
    Poly (fun x => adjL (E x) (u x) (v x)) := Poly.comp (f := fun y : EdgeL × (ℕ × ℕ) => adjL y.1 y.2.1 y.2.2) poly_adjL0 (Poly.pair hE (Poly.pair hu hv))

theorem poly_interL0 : Poly (fun x : EdgeL × (ℕ × ℕ) => interL x.1 x.2.1 x.2.2) := by
  unfold interL; simp only [key_test]; fun_prop
@[fun_prop] theorem poly_interL {E : α → EdgeL} {u v : α → ℕ} (hE : Poly E) (hu : Poly u) (hv : Poly v) :
    Poly (fun x => interL (E x) (u x) (v x)) := Poly.comp (f := fun y : EdgeL × (ℕ × ℕ) => interL y.1 y.2.1 y.2.2) poly_interL0 (Poly.pair hE (Poly.pair hu hv))

theorem decide_prod_eq {A B : Type} [DecidableEq A] [DecidableEq B] (p q : A × B) :
    decide (p = q) = (decide (p.1 = q.1) && decide (p.2 = q.2)) := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩; simp

@[fun_prop] theorem poly_sumL_c {f : α → List ℚ} (hf : Poly f) : Poly (fun x => sumL (f x)) :=
  Poly.comp (f := sumL) poly_sumL hf
@[fun_prop] theorem poly_prodL_c {f : α → List ℚ} (hf : Poly f) : Poly (fun x => prodL (f x)) :=
  Poly.comp (f := prodL) poly_prodL hf
@[fun_prop] theorem poly_minL_c {f : α → List ℚ} (hf : Poly f) : Poly (fun x => minL (f x)) :=
  Poly.comp (f := minL) poly_minL hf
@[fun_prop] theorem poly_maxL_c {f : α → List ℚ} (hf : Poly f) : Poly (fun x => maxL (f x)) :=
  Poly.comp (f := maxL) poly_maxL hf
@[fun_prop] theorem poly_clampRound_c {u : α → List Unit} {d : α → Bool} {a b c : α → ℚ}
    (hu : Poly u) (hd : Poly d) (ha : Poly a) (hb : Poly b) (hc : Poly c) :
    Poly (fun x => clampRound (u x).length (d x) (a x) (b x) (c x)) :=
  Poly.comp (f := fun x : (List Unit × Bool) × (ℚ × (ℚ × ℚ)) =>
      clampRound x.1.1.length x.1.2 x.2.1 x.2.2.1 x.2.2.2) poly_clampRound
    (Poly.pair (Poly.pair hu hd) (Poly.pair ha (Poly.pair hb hc)))

theorem poly_rat_inv0 : Poly (fun x : ℚ => x⁻¹) := by
  have : (fun x : ℚ => x⁻¹) = fun x => (1:ℚ) / x := by funext x; simp
  rw [this]; fun_prop
@[fun_prop] theorem poly_rat_inv {f : α → ℚ} (hf : Poly f) : Poly (fun x => (f x)⁻¹) :=
  Poly.comp (f := fun x : ℚ => x⁻¹) poly_rat_inv0 hf

@[fun_prop] theorem poly_range_length {β : Type} [Coding β] [Inhabited β] {xs : α → List β}
    (h : Poly xs) : Poly (fun x => List.range (xs x).length) :=
  Poly.comp (f := fun l : List β => List.range l.length) Poly.list_indices h

theorem poly_setFalse0 : Poly (fun x : List Bool × ℕ => setFalse x.1 x.2) := by
  unfold setFalse; fun_prop
@[fun_prop] theorem poly_setFalse {a : α → List Bool} {v : α → ℕ} (ha : Poly a) (hv : Poly v) :
    Poly (fun x => setFalse (a x) (v x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => setFalse x.1 x.2) poly_setFalse0 (Poly.pair ha hv)

theorem poly_rowMul0 : Poly (fun x : List ℚ × List ℚ => rowMul x.1 x.2) := by
  unfold rowMul; fun_prop
@[fun_prop] theorem poly_rowMul {a b : α → List ℚ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => rowMul (a x) (b x)) :=
  Poly.comp (f := fun x : List ℚ × List ℚ => rowMul x.1 x.2) poly_rowMul0 (Poly.pair ha hb)

theorem poly_nbrsL0 : Poly (fun x : EdgeL × Node => nbrsL x.1 x.2) := by
  unfold nbrsL; simp only [List.getD_eq_getElem?_getD]; fun_prop
@[fun_prop] theorem poly_nbrsL {E : α → EdgeL} {n : α → Node} (hE : Poly E) (hn : Poly n) :
    Poly (fun x => nbrsL (E x) (n x)) :=
  Poly.comp (f := fun x : EdgeL × Node => nbrsL x.1 x.2) poly_nbrsL0 (Poly.pair hE hn)

theorem poly_childFields0 :
    Poly (fun x : (EdgeL × Node) × (ℕ × (ℕ × ℕ)) => childFields x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold childFields; simp only [List.getD_eq_getElem?_getD]; fun_prop

theorem poly_childNode0 :
    Poly (fun x : (EdgeL × Node) × (ℕ × (ℕ × ℕ)) => childNode x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold childNode
  have := poly_childFields0
  fun_prop
@[fun_prop] theorem poly_childNode {E : α → EdgeL} {n : α → Node} {i a b : α → ℕ} (hE : Poly E)
    (hn : Poly n) (hi : Poly i) (ha : Poly a) (hb : Poly b) :
    Poly (fun x => childNode (E x) (n x) (i x) (a x) (b x)) :=
  Poly.comp (f := fun x : (EdgeL × Node) × (ℕ × (ℕ × ℕ)) => childNode x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    poly_childNode0 (Poly.pair (Poly.pair hE hn) (Poly.pair hi (Poly.pair ha hb)))

variable (q : ℕ)

theorem poly_childrenL0 : Poly (fun x : EdgeL × Node => childrenL q x.1 x.2) := by
  unfold childrenL; fun_prop

theorem poly_leafVal0 : Poly (fun x : EdgeL × Node => leafVal q x.1 x.2) := by
  unfold leafVal; fun_prop

theorem poly_tightL0 :
    Poly (fun x : (Tab × Tab) × (ℕ × (ℕ × ℕ)) => tightL x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold tightL; fun_prop
@[fun_prop] theorem poly_tightL {L U : α → Tab} {k c d : α → ℕ} (hL : Poly L) (hU : Poly U)
    (hk : Poly k) (hc : Poly c) (hd : Poly d) :
    Poly (fun x => tightL (L x) (U x) (k x) (c x) (d x)) :=
  Poly.comp (f := fun x : (Tab × Tab) × (ℕ × (ℕ × ℕ)) => tightL x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    poly_tightL0 (Poly.pair (Poly.pair hL hU) (Poly.pair hk (Poly.pair hc hd)))

abbrev ShapeL := ℕ × (List ℕ × List ℕ)

theorem poly_candStepL0 :
    Poly (fun x : ((Tab × Tab) × ShapeL) × List ℚ => candStepL q x.1.1.1 x.1.1.2 x.1.2 x.2) := by
  unfold candStepL; simp only [List.getD_eq_getElem?_getD]; fun_prop

theorem poly_iterate {X B : Type} [Coding X] [Coding B] {F : X × B → B} (hF : Poly F) (k : ℕ) :
    Poly (fun y : X × B => (fun h => F (y.1, h))^[k] y.2) := by
  induction k with
  | zero => simpa using (Poly.snd : Poly (Prod.snd : X × B → B))
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact Poly.comp (f := F) (g := fun y : X × B => (y.1, (fun h => F (y.1, h))^[k] y.2)) hF
      (Poly.pair Poly.fst ih)

theorem foldl_ignore {B C : Type} (f : B → B) (l : List C) (init : B) :
    l.foldl (fun h _ => f h) init = f^[l.length] init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]

theorem poly_candRawL0 : Poly (fun x : (Tab × Tab) × ShapeL => candRawL q x.1.1 x.1.2 x.2) := by
  have h := poly_iterate (poly_candStepL0 q) q
  have e : (fun x : (Tab × Tab) × ShapeL => candRawL q x.1.1 x.1.2 x.2) =
      fun x => (fun y : ((Tab × Tab) × ShapeL) × List ℚ =>
        (fun h => candStepL q (y.1, h).1.1.1 (y.1, h).1.1.2 (y.1, h).1.2 (y.1, h).2)^[q] y.2)
        (x, List.replicate q 1) := by
    funext x; simp only [candRawL, foldl_ignore, List.length_range]
  rw [e]; exact Poly.comp h (Poly.pair Poly.identity (Automatic.Poly.const _))
@[fun_prop] theorem poly_candRawL {L U : α → Tab} {s : α → ShapeL} (hL : Poly L) (hU : Poly U)
    (hs : Poly s) : Poly (fun x => candRawL q (L x) (U x) (s x)) :=
  Poly.comp (f := fun x : (Tab × Tab) × ShapeL => candRawL q x.1.1 x.1.2 x.2)
    (poly_candRawL0 q) (Poly.pair (Poly.pair hL hU) hs)

omit [Coding α] in
@[fun_prop] theorem poly_allL {α β : Type} [Coding α] [Coding β] [Inhabited α] [Inhabited β]
    {f : α → β → Bool} {xs : α → List β}
    (hf : Poly (fun y : α × β => f y.1 y.2)) (hx : Poly xs) : Poly (fun x => allL (f x) (xs x)) := by
  unfold allL
  exact Poly.comp (f := List.isEmpty) Poly.list_empty
    (Poly.list_filter (f := fun x b => !f x b) (Poly.comp Poly.bool_not hf) hx)

theorem poly_feasA : Poly (fun x : (Tab × Tab) × List ℚ =>
    allL (fun a => decide (0 ≤ x.2.getD a 0)) (List.range q)) := by
  simp only [List.getD_eq_getElem?_getD]; fun_prop
theorem poly_feasB : Poly (fun x : (Tab × Tab) × List ℚ => decide (sumL x.2 = 1)) := by
  fun_prop
theorem poly_feasC : Poly (fun x : (Tab × Tab) × List ℚ =>
    allL (fun ab => decide (tget x.1.1 ab.1 ab.2 * x.2.getD ab.2 0 ≤ x.2.getD ab.1 0) &&
    decide (x.2.getD ab.1 0 ≤ tget x.1.2 ab.1 ab.2 * x.2.getD ab.2 0)) (pairsL q)) := by
  simp only [List.getD_eq_getElem?_getD]; fun_prop

theorem poly_feasibleL0 : Poly (fun x : (Tab × Tab) × List ℚ => feasibleL q x.1.1 x.1.2 x.2) := by
  have hA := poly_feasA q
  have hB := poly_feasB
  have hC := poly_feasC q
  exact Poly.comp Poly.bool_and (Poly.pair (Poly.comp Poly.bool_and (Poly.pair hA hB)) hC)

theorem poly_feasibleCandsL0 : Poly (fun x : Tab × Tab => feasibleCandsL q x.1 x.2) := by
  have := poly_feasibleL0 q
  unfold feasibleCandsL normalizeL; fun_prop
@[fun_prop] theorem poly_feasibleCandsL {L U : α → Tab} (hL : Poly L) (hU : Poly U) :
    Poly (fun x => feasibleCandsL q (L x) (U x)) := by
  have h := Poly.comp (poly_feasibleCandsL0 q) (Poly.pair hL hU)
  dsimp only at h; exact h

theorem poly_candMinL0 : Poly (fun x : Val × (List ℚ × List ℚ) => candMinL q x.1.1 x.1.2 x.2.1 x.2.2) := by
  unfold candMinL lfL dotL; fun_prop
theorem poly_candMaxL0 : Poly (fun x : Val × (List ℚ × List ℚ) => candMaxL q x.1.1 x.1.2 x.2.1 x.2.2) := by
  unfold candMaxL lfL dotL; fun_prop

@[fun_prop] theorem poly_candMinL {L U : α → Tab} {a b : α → List ℚ} (hL : Poly L) (hU : Poly U)
    (ha : Poly a) (hb : Poly b) : Poly (fun x => candMinL q (L x) (U x) (a x) (b x)) := by
  have h := Poly.comp (poly_candMinL0 q) (Poly.pair (Poly.pair hL hU) (Poly.pair ha hb))
  dsimp only at h; exact h
@[fun_prop] theorem poly_candMaxL {L U : α → Tab} {a b : α → List ℚ} (hL : Poly L) (hU : Poly U)
    (ha : Poly a) (hb : Poly b) : Poly (fun x => candMaxL q (L x) (U x) (a x) (b x)) := by
  have h := Poly.comp (poly_candMaxL0 q) (Poly.pair (Poly.pair hL hU) (Poly.pair ha hb))
  dsimp only at h; exact h

theorem poly_lookupVal0 : Poly (fun x : List (Tag × Val) × Tag => lookupVal x.1 x.2) := by
  unfold lookupVal; simp only [decide_prod_eq]; fun_prop
@[fun_prop] theorem poly_lookupVal {c : α → List (Tag × Val)} {t : α → Tag} (hc : Poly c) (ht : Poly t) :
    Poly (fun x => lookupVal (c x) (t x)) := by
  have h := Poly.comp poly_lookupVal0 (Poly.pair hc ht)
  dsimp only at h; exact h

theorem poly_ratioLo0 : Poly (fun x : List ℚ × List ℚ => ratioLo q x.1 x.2) := by
  unfold ratioLo; simp only [List.getD_eq_getElem?_getD]; fun_prop
theorem poly_ratioHi0 : Poly (fun x : List ℚ × List ℚ => ratioHi q x.1 x.2) := by
  unfold ratioHi; simp only [List.getD_eq_getElem?_getD]; fun_prop
@[fun_prop] theorem poly_ratioLo {a b : α → List ℚ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => ratioLo q (a x) (b x)) := by
  have h := Poly.comp (poly_ratioLo0 q) (Poly.pair ha hb)
  dsimp only at h; exact h
@[fun_prop] theorem poly_ratioHi {a b : α → List ℚ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => ratioHi q (a x) (b x)) := by
  have h := Poly.comp (poly_ratioHi0 q) (Poly.pair ha hb)
  dsimp only at h; exact h

theorem poly_combineVal0 :
    Poly (fun x : (List Unit × EdgeL) × (Node × List (Tag × Val)) =>
      combineVal q x.1.1.length x.1.2 x.2.1 x.2.2) := by
  unfold combineVal; simp only [List.getD_eq_getElem?_getD]; fun_prop

theorem poly_rootNode0 : Poly (fun x : RawIn × ℕ => rootNode q x.1 x.2) := by
  unfold rootNode; fun_prop

theorem poly_weight00 : Poly weight0 := by
  unfold weight0; simp only [List.getD_eq_getElem?_getD]; fun_prop

end PolyPart

section SizePart

section Size
variable {β γ : Type} [Coding β] [Coding γ]

theorem enc_nil : (enc ([] : List β)).length = 0 := rfl
theorem enc_cons (a : β) (as : List β) :
    (enc (a :: as)).length = 2 * (enc a).length + 1 + (enc as).length :=
  EncodedList.cons_length _ a as
theorem enc_pair (a : β) (b : γ) : (enc (a, b)).length = 2 * (enc a).length + 1 + (enc b).length :=
  encodePair_length _ _ _
theorem enc_bool (b : Bool) : (enc b).length = 1 := rfl
theorem enc_nat (n : ℕ) : (enc n).length ≤ n := by
  show n.bits.length ≤ n
  rw [Nat.size_eq_bits_len]; exact Nat.size_le.2 Nat.lt_two_pow_self

theorem enc_list_length (as : List β) : as.length ≤ (enc as).length := by
  induction as with
  | nil => simp [enc_nil]
  | cons a as ih => rw [enc_cons]; simp; omega

theorem enc_mem {a : β} {as : List β} (h : a ∈ as) : 2 * (enc a).length + 1 ≤ (enc as).length := by
  induction as with
  | nil => simp at h
  | cons b as ih =>
    rw [enc_cons]; rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem enc_mem' {a : β} {as : List β} (h : a ∈ as) : (enc a).length ≤ (enc as).length := by
  have := enc_mem h; omega

theorem enc_getElem?_getD (as : List β) (i : ℕ) (d : β) :
    (enc (as[i]?.getD d)).length ≤ (enc as).length + (enc d).length := by
  rcases h : as[i]? with _ | a
  · simp
  · simp only [Option.getD_some]
    have := enc_mem' (List.mem_of_getElem? h); omega

theorem enc_getD (as : List β) (i : ℕ) (d : β) :
    (enc (as.getD i d)).length ≤ (enc as).length + (enc d).length := by
  rw [List.getD_eq_getElem?_getD]; exact enc_getElem?_getD as i d

theorem enc_headD (as : List β) (d : β) :
    (enc (as.head?.getD d)).length ≤ (enc as).length + (enc d).length := by
  rcases as with _ | ⟨a, as⟩
  · simp
  · simp only [List.head?_cons, Option.getD_some]
    have := enc_mem' (List.mem_cons_self (a := a) (l := as)); omega

theorem enc_sublist {as bs : List β} (h : as.Sublist bs) : (enc as).length ≤ (enc bs).length := by
  induction h with
  | slnil => simp
  | cons a _ ih => rw [enc_cons]; omega
  | cons_cons a _ ih => rw [enc_cons, enc_cons]; omega

theorem enc_filter (as : List β) (p : β → Bool) : (enc (as.filter p)).length ≤ (enc as).length :=
  enc_sublist (List.filter_sublist)

theorem enc_map_le (as : List γ) (f : γ → β) (K : ℕ) (h : ∀ a ∈ as, (enc (f a)).length ≤ K) :
    (enc (as.map f)).length ≤ as.length * (2 * K + 1) := by
  induction as with
  | nil => simp [enc_nil]
  | cons a as ih =>
    simp only [List.map_cons, List.length_cons]; rw [enc_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    nlinarith

theorem enc_map_le' (as : List γ) (f : γ → β) (g : γ → ℕ) (K : ℕ)
    (h : ∀ a ∈ as, (enc (f a)).length ≤ (enc a).length + g a) :
    (enc (as.map f)).length ≤ (enc as).length + 2 * (as.map g).sum := by
  induction as with
  | nil => simp [enc_nil]
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]; rw [enc_cons, enc_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    omega

end Size

theorem enc_prod_foldl {c : ℕ} (hc : ∀ x y : ℚ, (enc (x * y)).length ≤ (enc x).length + (enc y).length + c)
    (K : ℕ) (xs : List ℚ) (hx : ∀ x ∈ xs, (enc x).length ≤ K) (acc : ℚ) :
    (enc (xs.foldl (· * ·) acc)).length ≤ (enc acc).length + xs.length * (K + c) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (acc * x)
    have h2 := hc acc x
    have h3 := hx x List.mem_cons_self
    nlinarith

theorem enc_prodL (K : ℕ) (xs : List ℚ) (hx : ∀ x ∈ xs, (enc x).length ≤ K) :
    ∃ c : ℕ, (enc (prodL xs)).length ≤ c + xs.length * (K + c) := by
  obtain ⟨c, hc⟩ := size_rat_mul
  exact ⟨max c (enc (1:ℚ)).length, by
    have := enc_prod_foldl hc K xs hx 1
    unfold prodL
    have h1 : (enc (1:ℚ)).length ≤ max c (enc (1:ℚ)).length := le_max_right _ _
    have h2 : xs.length * (K + c) ≤ xs.length * (K + max c (enc (1:ℚ)).length) :=
      Nat.mul_le_mul_left _ (by omega)
    omega⟩

theorem foldl_min_mem (xs : List ℚ) (a : ℚ) : xs.foldl min a ∈ a :: xs := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 (ih (min a x)) with h | h
    · rw [h]; rcases min_choice a x with h' | h' <;> rw [h'] <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem foldl_max_mem (xs : List ℚ) (a : ℚ) : xs.foldl max a ∈ a :: xs := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 (ih (max a x)) with h | h
    · rw [h]; rcases max_choice a x with h' | h' <;> rw [h'] <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem enc_minL (K : ℕ) (xs : List ℚ) (hx : ∀ x ∈ xs, (enc x).length ≤ K) :
    (enc (minL xs)).length ≤ K + (enc (0:ℚ)).length := by
  unfold minL
  rcases xs with _ | ⟨y, ys⟩
  · simp
  · have := foldl_min_mem (y :: ys) y
    simp only [List.headD_cons]
    rcases List.mem_cons.1 this with h | h
    · rw [h]; have := hx y List.mem_cons_self; omega
    · have := hx _ h; omega

theorem enc_maxL (K : ℕ) (xs : List ℚ) (hx : ∀ x ∈ xs, (enc x).length ≤ K) :
    (enc (maxL xs)).length ≤ K + (enc (0:ℚ)).length := by
  unfold maxL
  rcases xs with _ | ⟨y, ys⟩
  · simp
  · have := foldl_max_mem (y :: ys) y
    simp only [List.headD_cons]
    rcases List.mem_cons.1 this with h | h
    · rw [h]; have := hx y List.mem_cons_self; omega
    · have := hx _ h; omega

theorem enc_tget (T : Tab) (a c : ℕ) : (enc (tget T a c)).length ≤ (enc T).length + (enc (0:ℚ)).length := by
  unfold tget
  have h1 := enc_getD T a []
  have h2 := enc_getD (T.getD a []) c 0
  simp only [enc_nil] at h1; omega

theorem poly_eval_mono (D : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : D.eval a ≤ D.eval b := by
  induction D using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval_add, Polynomial.eval_add]; exact add_le_add hp hq
  | monomial n c =>
      rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

theorem enc_list_bool (l : List Bool) : (enc l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [enc_cons, enc_bool, ih]; simp; ring

theorem length_flatMap_le {A B : Type} (l : List A) (f : A → List B) (K : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ K) : (l.flatMap f).length ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    nlinarith

theorem length_pairsL (q : ℕ) : (pairsL q).length ≤ q * q := by
  unfold pairsL
  refine length_flatMap_le _ _ q (fun a _ => ?_) |>.trans (by simp)
  simp only [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem mem_pairsL {q : ℕ} {ab : ℕ × ℕ} (h : ab ∈ pairsL q) : ab.1 < q ∧ ab.2 < q := by
  unfold pairsL at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at h
  obtain ⟨a, ha, b, ⟨hb, _⟩, rfl⟩ := h
  exact ⟨ha, hb⟩

theorem mem_nbrsL {E : EdgeL} {nd : Node} {i : ℕ} (h : i ∈ nbrsL E nd) : i < nd.1.1.length := by
  unfold nbrsL at h
  simp only [List.mem_filter, List.mem_range] at h
  exact h.1

theorem length_nbrsL (E : EdgeL) (nd : Node) : (nbrsL E nd).length ≤ nd.1.1.length := by
  unfold nbrsL; exact (List.length_filter_le _ _).trans (by simp)

abbrev d0 : ℕ := (enc (((0, 0), []) : (ℕ × ℕ) × Tab)).length
abbrev z0 : ℕ := (enc (0:ℚ)).length
abbrev o1 : ℕ := (enc (1:ℚ)).length

theorem enc_snd_le {A B : Type} [Coding A] [Coding B] (p : A × B) :
    (enc p.2).length ≤ (enc p).length := by
  rcases p with ⟨a, b⟩; show (enc b).length ≤ _; rw [enc_pair]; omega
theorem enc_fst_le {A B : Type} [Coding A] [Coding B] (p : A × B) :
    (enc p.1).length ≤ (enc p).length := by
  rcases p with ⟨a, b⟩; show (enc a).length ≤ _; rw [enc_pair]; omega

theorem enc_interL (E : EdgeL) (u v : ℕ) : (enc (interL E u v)).length ≤ (enc E).length + d0 := by
  unfold interL d0
  have h1 := enc_headD (E.filter (fun e => decide (e.1 = edgeKey u v))) ((0, 0), [])
  have h2 := enc_filter E (fun e => decide (e.1 = edgeKey u v))
  have h3 := enc_snd_le ((E.filter (fun e => decide (e.1 = edgeKey u v))).head?.getD ((0, 0), []))
  omega

theorem enc_interRow (E : EdgeL) (u v a : ℕ) :
    (enc ((interL E u v).getD a [])).length ≤ (enc E).length + d0 := by
  have h1 := enc_getD (interL E u v) a []
  have h2 := enc_interL E u v
  simp only [enc_nil] at h1; omega

theorem enc_ratio (hcd : ∀ x y : ℚ, (enc (x / y)).length ≤ (enc x).length + 2 * (enc y).length)
    (T : Tab) (a b c : ℕ) :
    (enc (tget T a c / tget T b c)).length ≤ 3 * (enc T).length + 3 * z0 := by
  unfold z0
  have h1 := hcd (tget T a c) (tget T b c)
  have h2 := enc_tget T a c
  have h3 := enc_tget T b c
  omega

theorem enc_rowMul {c : ℕ} (hc : ∀ x y : ℚ, (enc (x * y)).length ≤ (enc x).length + (enc y).length + c)
    (r s : List ℚ) : (enc (rowMul r s)).length ≤ (enc r).length + (2 * c + 1) * (enc s).length := by
  induction r generalizing s with
  | nil => simp [rowMul, enc_nil]
  | cons x r ih =>
    rcases s with _ | ⟨y, s⟩
    · simp [rowMul, enc_nil]
    · have e : rowMul (x :: r) (y :: s) = (x * y) :: rowMul r s := rfl
      rw [e, enc_cons, enc_cons, enc_cons]
      have h1 := ih s
      have h2 := hc x y
      nlinarith

theorem enc_nd_fields (nd : Node) : (enc nd.1.2).length ≤ (enc nd).length ∧
    nd.1.1.length ≤ (enc nd).length ∧ (enc nd.1.1).length ≤ (enc nd).length := by
  rcases nd with ⟨⟨act, F⟩, v⟩
  simp only [enc_pair]
  have := enc_list_length act
  omega

theorem enc_map_zip_range (F : Tab) (g : ℕ × List ℚ → List ℚ) (n K : ℕ)
    (h : ∀ j row, (enc (g (j, row))).length ≤ (enc row).length + (if j < n then K else 0)) :
    (enc (((List.range F.length).zip F).map g)).length ≤ (enc F).length + 2 * n * K := by
  have key : ∀ (F : Tab) (s : ℕ), (enc (((List.range' s F.length).zip F).map g)).length ≤
      (enc F).length + 2 * K * (n - s) := by
    intro F
    induction F with
    | nil => intro s; simp [enc_nil]
    | cons row F ih =>
      intro s
      simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.map_cons]
      rw [enc_cons, enc_cons]
      have h1 := ih (s + 1)
      have h2 := h s row
      by_cases hs : s < n
      · rw [if_pos hs] at h2
        obtain ⟨t, rfl⟩ : ∃ t, n = s + 1 + t := ⟨n - s - 1, by omega⟩
        have e1 : s + 1 + t - (s + 1) = t := by omega
        have e2 : s + 1 + t - s = t + 1 := by omega
        rw [e1] at h1; rw [e2]; nlinarith
      · rw [if_neg hs] at h2
        have e1 : n - (s + 1) = 0 := by omega
        have e2 : n - s = 0 := by omega
        rw [e1] at h1; rw [e2]; omega
  have := key F 0
  rw [List.range_eq_range']; rw [Nat.sub_zero] at this; nlinarith

theorem enc_table (q K : ℕ) (f : ℕ → ℕ → ℚ) (h : ∀ a b, (enc (f a b)).length ≤ K) :
    (enc ((List.range q).map (fun a => (List.range q).map (fun b => f a b)))).length ≤
      q * (2 * (q * (2 * K + 1)) + 1) := by
  have := enc_map_le (List.range q) (fun a => (List.range q).map (fun b => f a b)) (q * (2 * K + 1))
    (fun a _ => by simpa using enc_map_le (List.range q) (fun b => f a b) K (fun b _ => h a b))
  simpa using this

theorem enc_node_eq (nd : Node) : (enc nd).length =
    2 * (2 * (enc nd.1.1).length + 1 + (enc nd.1.2).length) + 1 + (enc nd.2).length := by
  rcases nd with ⟨⟨a, F⟩, v⟩; simp only [enc_pair]

theorem lt_of_getD_true {l : List Bool} {j : ℕ} (h : l.getD j false = true) : j < l.length := by
  by_contra hj
  rw [List.getD_eq_default _ _ (by omega)] at h; exact Bool.false_ne_true h

theorem length_setFalse (act : List Bool) (v : ℕ) : (setFalse act v).length = act.length := by
  simp [setFalse]

theorem length_children' (q : ℕ) (E : EdgeL) (nd : Node) :
    (childrenL q E nd).length ≤ q * q * nd.1.1.length := by
  unfold childrenL
  refine (length_flatMap_le _ _ (q * q) (fun i _ => by simpa using length_pairsL q)).trans ?_
  rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (length_nbrsL E nd)

theorem childFields_bound {cm : ℕ}
    (hcm : ∀ x y : ℚ, (enc (x * y)).length ≤ (enc x).length + (enc y).length + cm)
    (E : EdgeL) (nd : Node) (i a b : ℕ) :
    (enc (childFields E nd i a b)).length ≤
      (enc nd.1.2).length + 2 * nd.1.1.length * ((2 * cm + 1) * ((enc E).length + d0)) := by
  unfold childFields
  apply enc_map_zip_range
  intro j row
  dsimp only
  by_cases hc : (nd.1.1.getD j false && adjL E nd.2 j) = true
  · have hj : j < nd.1.1.length := lt_of_getD_true (Bool.and_eq_true_iff.1 hc).1
    rw [if_pos hc, if_pos hj]
    split_ifs
    · have h1 := enc_rowMul hcm row ((interL E nd.2 j).getD a [])
      have h2 := enc_interRow E nd.2 j a
      nlinarith
    · have h1 := enc_rowMul hcm row ((interL E nd.2 j).getD b [])
      have h2 := enc_interRow E nd.2 j b
      nlinarith
    · omega
  · rw [if_neg hc]; omega

theorem size_child' (q : ℕ) : ∃ D : Polynomial ℕ, ∀ (E : EdgeL) (nd : Node) (c : Tag × Node),
    c ∈ childrenL q E nd →
    (enc c.2).length ≤ (enc nd).length + D.eval ((enc E).length + nd.1.1.length) ∧
    c.2.1.1.length = nd.1.1.length ∧
    (enc c.1).length ≤ D.eval ((enc E).length + nd.1.1.length) := by
  obtain ⟨cm, hcm⟩ := size_rat_mul
  refine ⟨Polynomial.C (4 * (2 * cm + 1) * (d0 + 1) + 3 * q + 4) * (Polynomial.X + 1) ^ 2, ?_⟩
  intro E nd c hc
  unfold childrenL at hc
  simp only [List.mem_flatMap, List.mem_map] at hc
  obtain ⟨i, hi, ab, hab, rfl⟩ := hc
  have hin := mem_nbrsL hi
  have hq := mem_pairsL hab
  have hF := childFields_bound hcm E nd i ab.1 ab.2
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  set n := nd.1.1.length with hn
  set e := (enc E).length with he
  have hY : n * ((2 * cm + 1) * (e + d0)) ≤ (2 * cm + 1) * (d0 + 1) * (e + n + 1) ^ 2 := by
    have h1 : n ≤ e + n + 1 := by omega
    have h2 : e + d0 ≤ (d0 + 1) * (e + n + 1) := by nlinarith
    calc n * ((2 * cm + 1) * (e + d0)) = (2 * cm + 1) * (n * (e + d0)) := by ring
      _ ≤ (2 * cm + 1) * ((e + n + 1) * ((d0 + 1) * (e + n + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ = _ := by ring
  have hY2 : e + n + 1 ≤ (e + n + 1) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · show (enc ((setFalse nd.1.1 nd.2, childFields E nd i ab.1 ab.2), i)).length ≤ _
    rw [enc_pair, enc_pair, enc_list_bool, length_setFalse, enc_node_eq nd, enc_list_bool]
    have h3 := enc_nat i
    nlinarith
  · exact length_setFalse _ _
  · show (enc (i, ab)).length ≤ _
    rw [enc_pair, enc_pair]
    have h3 := enc_nat i
    have h4 := enc_nat ab.1
    have h5 := enc_nat ab.2
    have h6 : (3 * q + 4) * (e + n + 1) ≤ (3 * q + 4) * (e + n + 1) ^ 2 := Nat.mul_le_mul_left _ hY2
    have h7 : 2 * n + 3 * q + 2 ≤ (3 * q + 4) * (e + n + 1) := by nlinarith
    have h8 : (3 * q + 4) * (e + n + 1) ^ 2 ≤
        (4 * (2 * cm + 1) * (d0 + 1) + 3 * q + 4) * (e + n + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem node_entry {cm : ℕ}
    (hcm : ∀ x y : ℚ, (enc (x * y)).length ≤ (enc x).length + (enc y).length + cm)
    (hcd : ∀ x y : ℚ, (enc (x / y)).length ≤ (enc x).length + 2 * (enc y).length)
    (E : EdgeL) (nd : Node) (a b : ℕ) (g : ℕ → ℚ) (G : ℕ) (hg : ∀ i, (enc (g i)).length ≤ G) :
    (enc (if a = b then (1:ℚ) else
      tget nd.1.2 nd.2 a / tget nd.1.2 nd.2 b * prodL ((nbrsL E nd).map g))).length ≤
      o1 + 3 * (enc nd).length + 3 * z0 + 2 * cm + (enc nd).length * (G + cm) := by
  unfold o1 z0
  split_ifs
  · omega
  have h1 := hcm (tget nd.1.2 nd.2 a / tget nd.1.2 nd.2 b) (prodL ((nbrsL E nd).map g))
  have h2 := hcd (tget nd.1.2 nd.2 a) (tget nd.1.2 nd.2 b)
  have h5 := enc_tget nd.1.2 nd.2 a
  have h6 := enc_tget nd.1.2 nd.2 b
  have h3 : (enc (prodL ((nbrsL E nd).map g))).length ≤ (enc (1:ℚ)).length +
      ((nbrsL E nd).map g).length * (G + cm) := enc_prod_foldl hcm G ((nbrsL E nd).map g)
    (by intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx; exact hg i) 1
  have h7 := enc_nd_fields nd
  have h4 : ((nbrsL E nd).map g).length * (G + cm) ≤ (enc nd).length * (G + cm) :=
    Nat.mul_le_mul_right _ (by rw [List.length_map]; exact (length_nbrsL E nd).trans h7.2.1)
  omega

theorem fin_tab (q K : ℕ) (hK : 1 ≤ K) (T1 T2 : Tab)
    (h1 : (enc T1).length ≤ q * (2 * (q * (2 * K + 1)) + 1))
    (h2 : (enc T2).length ≤ q * (2 * (q * (2 * K + 1)) + 1)) :
    (enc (T1, T2)).length ≤ (18 * q * q + 3 * q + 1) * K := by
  rw [enc_pair]
  have e : q * (2 * (q * (2 * K + 1)) + 1) = 4 * q * q * K + 2 * q * q + q := by ring
  rw [e] at h1 h2
  have h3 : 2 * q * q + q ≤ (2 * q * q + q) * K := Nat.le_mul_of_pos_right _ hK
  nlinarith

theorem min_entry_bound
    (hcd : ∀ x y : ℚ, (enc (x / y)).length ≤ (enc x).length + 2 * (enc y).length)
    (q : ℕ) (E : EdgeL) (v i a b : ℕ) :
    (enc (minL ((List.range q).map (fun c =>
      tget (interL E v i) a c / tget (interL E v i) b c)))).length ≤
      3 * ((enc E).length + d0) + 4 * z0 ∧
    (enc (maxL ((List.range q).map (fun c =>
      tget (interL E v i) a c / tget (interL E v i) b c)))).length ≤
      3 * ((enc E).length + d0) + 4 * z0 := by
  have hI := enc_interL E v i
  have hall : ∀ x ∈ (List.range q).map (fun c => tget (interL E v i) a c / tget (interL E v i) b c),
      (enc x).length ≤ 3 * ((enc E).length + d0) + 3 * z0 := by
    intro x hx; obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    have := enc_ratio hcd (interL E v i) a b c; omega
  exact ⟨by have := enc_minL _ _ hall; unfold z0 at *; omega,
    by have := enc_maxL _ _ hall; unfold z0 at *; omega⟩

theorem size_leafVal' (q : ℕ) : ∃ D : Polynomial ℕ, ∀ (E : EdgeL) (nd : Node),
    (enc (leafVal q E nd)).length ≤ D.eval ((enc E).length + (enc nd).length) := by
  obtain ⟨cm, hcm⟩ := size_rat_mul
  have hcd := size_rat_div
  set cL := o1 + 3 * z0 + 2 * cm + 3 + 3 * (1 + d0) + 4 * z0 + cm with hcL
  refine ⟨Polynomial.C ((18 * q * q + 3 * q + 1) * cL) * (Polynomial.X + 1) ^ 2, ?_⟩
  intro E nd
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  set e := (enc E).length
  set N := (enc nd).length
  set Y := e + N + 1
  have hY : 1 ≤ Y := by omega
  have hK : ∀ G, G ≤ 3 * (e + d0) + 4 * z0 →
      o1 + 3 * N + 3 * z0 + 2 * cm + N * (G + cm) ≤ cL * Y ^ 2 := by
    intro G hG
    set k := 3 * (1 + d0) + 4 * z0 + cm with hk
    have hNY : N ≤ Y := by omega
    have heY : e ≤ Y := by omega
    have hk1 : G + cm ≤ k * Y := by
      have e1 : k * Y = 3 * Y + (3 * d0 + 4 * z0 + cm) * Y := by rw [hk]; ring
      have e2 : (3 * d0 + 4 * z0 + cm) ≤ (3 * d0 + 4 * z0 + cm) * Y :=
        Nat.le_mul_of_pos_right _ hY
      omega
    have h1 : N * (G + cm) ≤ k * Y ^ 2 := calc
      N * (G + cm) ≤ Y * (k * Y) := Nat.mul_le_mul hNY hk1
      _ = k * Y ^ 2 := by ring
    have h2 : Y ≤ Y ^ 2 := by nlinarith
    have h3 : (o1 + 3 * z0 + 2 * cm) ≤ (o1 + 3 * z0 + 2 * cm) * Y ^ 2 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have e3 : cL * Y ^ 2 = (o1 + 3 * z0 + 2 * cm) * Y ^ 2 + 3 * Y ^ 2 + k * Y ^ 2 := by
      rw [hcL, hk]; ring
    rw [e3]; omega
  have hcL1 : 1 ≤ cL * Y ^ 2 := by
    have : 1 ≤ cL := by omega
    have : 1 ≤ Y ^ 2 := Nat.one_le_pow _ _ hY
    nlinarith
  unfold leafVal
  have hT1 := enc_table q (cL * Y ^ 2) _ (fun a b => (node_entry hcm hcd E nd a b _ _
    (fun i => (min_entry_bound hcd q E nd.2 i a b).1)).trans (hK _ le_rfl))
  have hT2 := enc_table q (cL * Y ^ 2) _ (fun a b => (node_entry hcm hcd E nd a b _ _
    (fun i => (min_entry_bound hcd q E nd.2 i a b).2)).trans (hK _ le_rfl))
  have := fin_tab q _ hcL1 _ _ hT1 hT2
  calc _ ≤ _ := this
    _ = _ := by ring

theorem ratio_lohi_bound (q : ℕ) (r s : List ℚ) (B : ℕ) (hr : (enc r).length ≤ B) (hs : (enc s).length ≤ B) :
    (enc (ratioLo q r s)).length ≤ 3 * (B + z0) + z0 ∧ (enc (ratioHi q r s)).length ≤ 3 * (B + z0) + z0 := by
  have hcd := size_rat_div
  have hall : ∀ x ∈ (List.range q).map (fun c => r.getD c 0 / s.getD c 0),
      (enc x).length ≤ 3 * (B + z0) := by
    intro x hx; obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    have h1 := hcd (r.getD c 0) (s.getD c 0)
    have h2 := enc_getD r c 0
    have h3 := enc_getD s c 0
    unfold z0; omega
  exact ⟨enc_minL _ _ hall, enc_maxL _ _ hall⟩

theorem size_combineVal' (q : ℕ) : ∃ D : Polynomial ℕ, ∀ (P : ℕ) (E : EdgeL) (nd : Node)
    (cv : List (Tag × Val)),
    (enc (combineVal q P E nd cv)).length ≤ D.eval (P + (enc E).length + (enc nd).length) := by
  obtain ⟨cm, hcm⟩ := size_rat_mul
  have hcd := size_rat_div
  obtain ⟨D0, hD0⟩ := size_clampRound
  set k := 6 * (1 + d0 + z0) + 2 * z0 with hk
  set c0 := o1 + 3 * z0 + 3 * cm + 3 with hc0
  refine ⟨Polynomial.C (18 * q * q + 3 * q + 1) *
    ((Polynomial.C c0 + D0.comp (Polynomial.C k * (Polynomial.X + 1))) * (Polynomial.X + 1)), ?_⟩
  intro P E nd cv
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
  set e := (enc E).length
  set N := (enc nd).length
  set Y := P + e + N + 1 with hY
  set G := D0.eval (k * Y) with hG
  have hY1 : 1 ≤ Y := by omega

  have hclamp : ∀ (d : Bool) (x : ℚ) (i a b : ℕ),
      (enc (clampRound P d x (ratioLo q ((interL E nd.2 i).getD a []) ((interL E nd.2 i).getD b []))
        (ratioHi q ((interL E nd.2 i).getD a []) ((interL E nd.2 i).getD b [])))).length ≤ G := by
    intro d x i a b
    have h1 := ratio_lohi_bound q ((interL E nd.2 i).getD a []) ((interL E nd.2 i).getD b [])
      (e + d0) (enc_interRow E nd.2 i a) (enc_interRow E nd.2 i b)
    refine (hD0 P d x _ _).trans (poly_eval_mono D0 ?_)
    have e1 : k * Y = 6 * Y + (6 * d0 + 8 * z0) * Y := by rw [hk]; ring
    have e2 : (6 * d0 + 8 * z0) ≤ (6 * d0 + 8 * z0) * Y := Nat.le_mul_of_pos_right _ hY1
    omega
  have hK : o1 + 3 * N + 3 * z0 + 2 * cm + N * (G + cm) ≤ (c0 + G) * Y := by
    have h1 : N * (G + cm) ≤ Y * (G + cm) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (o1 + 3 * z0 + 2 * cm) ≤ (o1 + 3 * z0 + 2 * cm) * Y := Nat.le_mul_of_pos_right _ hY1
    have e3 : (c0 + G) * Y = (o1 + 3 * z0 + 2 * cm) * Y + 3 * Y + Y * (G + cm) := by rw [hc0]; ring
    rw [e3]; omega
  have hK1 : 1 ≤ (c0 + G) * Y := by
    have : 1 ≤ c0 + G := by omega
    nlinarith
  unfold combineVal
  have hT1 := enc_table q ((c0 + G) * Y) _ (fun a b => (node_entry hcm hcd E nd a b _ _
    (fun i => hclamp true (candMinL q (lookupVal cv (i, (a, b))).1 (lookupVal cv (i, (a, b))).2
      ((interL E nd.2 i).getD a []) ((interL E nd.2 i).getD b [])) i a b)).trans hK)
  have hT2 := enc_table q ((c0 + G) * Y) _ (fun a b => (node_entry hcm hcd E nd a b _ _
    (fun i => hclamp false (candMaxL q (lookupVal cv (i, (a, b))).1 (lookupVal cv (i, (a, b))).2
      ((interL E nd.2 i).getD a []) ((interL E nd.2 i).getD b [])) i a b)).trans hK)
  have := fin_tab q _ hK1 _ _ hT1 hT2
  calc _ ≤ _ := this
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem size_rootNode' (q : ℕ) : ∃ D : Polynomial ℕ, ∀ (raw : RawIn) (j : ℕ), j ≤ raw.2.1.length →
    (enc (rootNode q raw j)).length ≤ D.eval ((enc raw).length) ∧
    (rootNode q raw j).1.1.length = raw.2.1.length := by
  obtain ⟨cm, hcm⟩ := size_rat_mul
  set cR := 1 + z0 + o1 + 1 + d0 + z0 + 2 * cm with hcR
  set C := 2 * (4 * q * cR + 2 * q + 1) + 16 with hC
  refine ⟨Polynomial.C C * (Polynomial.X + 1) ^ 3, ?_⟩
  intro raw j hj
  refine ⟨?_, by simp [rootNode]⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  rcases raw with ⟨⟨n0, q0⟩, F, E, eps⟩
  simp only at hj ⊢
  set X := (enc ((n0, q0), (F, (E, eps)))).length with hX
  have hXe : (enc F).length ≤ X ∧ (enc E).length ≤ X := by
    rw [hX]; simp only [enc_pair]; omega
  have hm : F.length ≤ X := (enc_list_length F).trans hXe.1
  set Y := X + 1 with hY
  have hY1 : 1 ≤ Y := by omega

  have hent : ∀ u c, (enc (tget F u c * prodL (((List.range F.length).filter
        (fun w => decide (w < j) && adjL E w u)).map (fun w => tget (interL E w u) 0 c)))).length ≤
      cR * Y ^ 2 := by
    intro u c
    have h1 := hcm (tget F u c) (prodL (((List.range F.length).filter
        (fun w => decide (w < j) && adjL E w u)).map (fun w => tget (interL E w u) 0 c)))
    have h2 := enc_tget F u c
    have h3 : (enc (prodL (((List.range F.length).filter
        (fun w => decide (w < j) && adjL E w u)).map (fun w => tget (interL E w u) 0 c)))).length ≤
        (enc (1:ℚ)).length + (((List.range F.length).filter
        (fun w => decide (w < j) && adjL E w u)).map (fun w => tget (interL E w u) 0 c)).length *
          (X + d0 + z0 + cm) :=
      enc_prod_foldl hcm _ _ (by
        intro x hx; obtain ⟨w, _, rfl⟩ := List.mem_map.1 hx
        have := enc_tget (interL E w u) 0 c
        have := enc_interL E w u
        unfold z0 at *; omega) 1
    have h4 : (((List.range F.length).filter
        (fun w => decide (w < j) && adjL E w u)).map (fun w => tget (interL E w u) 0 c)).length *
          (X + d0 + z0 + cm) ≤ Y * ((1 + d0 + z0 + cm) * Y) := by
      apply Nat.mul_le_mul
      · rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp; omega)
      · have : (d0 + z0 + cm) ≤ (d0 + z0 + cm) * Y := Nat.le_mul_of_pos_right _ hY1
        nlinarith
    have e1 : Y * ((1 + d0 + z0 + cm) * Y) = (1 + d0 + z0 + cm) * Y ^ 2 := by ring
    have h5 : (X + z0 + o1 + cm) ≤ (1 + z0 + o1 + cm) * Y ^ 2 := by
      have : Y ≤ Y ^ 2 := by nlinarith
      have : (z0 + o1 + cm) ≤ (z0 + o1 + cm) * Y ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
      nlinarith
    have e2 : cR * Y ^ 2 = (1 + z0 + o1 + cm) * Y ^ 2 + (1 + d0 + z0 + cm) * Y ^ 2 := by
      rw [hcR]; ring
    unfold z0 o1 at *
    omega
  have hrows := enc_map_le (List.range F.length) (fun u => (List.range q).map (fun c =>
      tget F u c * prodL (((List.range F.length).filter
        (fun w => decide (w < j) && adjL E w u)).map (fun w => tget (interL E w u) 0 c))))
    (q * (2 * (cR * Y ^ 2) + 1))
    (fun u _ => by simpa using enc_map_le (List.range q) _ (cR * Y ^ 2) (fun c _ => hent u c))
  simp only [List.length_range] at hrows
  unfold rootNode
  simp only
  rw [enc_pair, enc_pair, enc_list_bool, List.length_map, List.length_range]
  have hjn := enc_nat j
  have h6 : F.length * (2 * (q * (2 * (cR * Y ^ 2) + 1)) + 1) ≤
      Y * ((4 * q * cR + 2 * q + 1) * Y ^ 2) := by
    apply Nat.mul_le_mul (by omega)
    have : 2 * q + 1 ≤ (2 * q + 1) * Y ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    have e5 : 2 * (q * (2 * (cR * Y ^ 2) + 1)) + 1 = 4 * q * cR * Y ^ 2 + (2 * q + 1) := by ring
    have e6 : (4 * q * cR + 2 * q + 1) * Y ^ 2 = 4 * q * cR * Y ^ 2 + (2 * q + 1) * Y ^ 2 := by ring
    rw [e5, e6]; omega
  have e3 : Y * ((4 * q * cR + 2 * q + 1) * Y ^ 2) = (4 * q * cR + 2 * q + 1) * Y ^ 3 := by ring
  have h7 : Y ≤ Y ^ 3 := by
    calc Y = Y * 1 := by ring
      _ ≤ Y * Y ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hY1)
      _ = Y ^ 3 := by ring
  have e4 : C * Y ^ 3 = 2 * ((4 * q * cR + 2 * q + 1) * Y ^ 3) + 16 * Y ^ 3 := by rw [hC]; ring
  rw [e4]; omega

end SizePart

end PA2

open MultiSpinCounting.Positive OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

variable (q : ℕ)

theorem poly_childrenL : Poly (fun x : EdgeL × Node => childrenL q x.1 x.2) :=
  PA2.poly_childrenL0 q

theorem poly_leafVal : Poly (fun x : EdgeL × Node => leafVal q x.1 x.2) :=
  PA2.poly_leafVal0 q

theorem poly_candMinL : Poly (fun x : Val × (List ℚ × List ℚ) => candMinL q x.1.1 x.1.2 x.2.1 x.2.2) :=
  PA2.poly_candMinL0 q

theorem poly_combineVal :
    Poly (fun x : (List Unit × EdgeL) × (Node × List (Tag × Val)) =>
      combineVal q x.1.1.length x.1.2 x.2.1 x.2.2) :=
  PA2.poly_combineVal0 q

theorem poly_rootNode : Poly (fun x : RawIn × ℕ => rootNode q x.1 x.2) :=
  PA2.poly_rootNode0 q

theorem poly_weight0 : Poly weight0 :=
  PA2.poly_weight00

theorem length_children (E : EdgeL) (nd : Node) :
    (childrenL q E nd).length ≤ q * q * nd.1.1.length :=
  PA2.length_children' q E nd

theorem size_child : ∃ D : Polynomial ℕ, ∀ (E : EdgeL) (nd : Node) (c : Tag × Node),
    c ∈ childrenL q E nd →
    (enc c.2).length ≤ (enc nd).length + D.eval ((enc E).length + nd.1.1.length) ∧
    c.2.1.1.length = nd.1.1.length ∧
    (enc c.1).length ≤ D.eval ((enc E).length + nd.1.1.length) :=
  PA2.size_child' q

theorem size_leafVal : ∃ D : Polynomial ℕ, ∀ (E : EdgeL) (nd : Node),
    (enc (leafVal q E nd)).length ≤ D.eval ((enc E).length + (enc nd).length) :=
  PA2.size_leafVal' q

theorem size_combineVal : ∃ D : Polynomial ℕ, ∀ (P : ℕ) (E : EdgeL) (nd : Node) (cv : List (Tag × Val)),
    (enc (combineVal q P E nd cv)).length ≤ D.eval (P + (enc E).length + (enc nd).length) :=
  PA2.size_combineVal' q

theorem size_rootNode : ∃ D : Polynomial ℕ, ∀ (raw : RawIn) (j : ℕ), j ≤ raw.2.1.length →
    (enc (rootNode q raw j)).length ≤ D.eval ((enc raw).length) ∧
    (rootNode q raw j).1.1.length = raw.2.1.length :=
  PA2.size_rootNode' q

end MSCAlg

end

noncomputable section

namespace MSCAlg
open MultiSpinCounting.Positive OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PB

theorem len_pair {α β : Type} [Coding α] [Coding β] (x : α × β) :
    (enc x).length = 2 * (enc x.1).length + 1 + (enc x.2).length := encodePair_length _ _ _

theorem len_cons {α : Type} [Coding α] (a : α) (l : List α) :
    (enc (a :: l)).length = 2 * (enc a).length + 1 + (enc l).length := EncodedList.cons_length _ _ _

theorem len_nil {α : Type} [Coding α] : (enc ([] : List α)).length = 0 := rfl

theorem len_list_le {α : Type} [Coding α] (l : List α) (b : ℕ)
    (h : ∀ x ∈ l, (enc x).length ≤ b) : (enc l).length ≤ l.length * (2 * b + 1) := by
  induction l with
  | nil => simp [len_nil]
  | cons a l ih =>
    rw [len_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    have : (l.length + 1) * (2 * b + 1) = l.length * (2 * b + 1) + (2 * b + 1) := by ring
    omega

theorem len_mem_le {α : Type} [Coding α] {l : List α} {x : α} (hx : x ∈ l) :
    (enc x).length ≤ (enc l).length := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [len_cons]
    rcases List.mem_cons.1 hx with rfl | h
    · omega
    · have := ih h; omega

theorem len_length_le {α : Type} [Coding α] (l : List α) : l.length ≤ (enc l).length :=
  EncodedList.length_le _ _

theorem len_unit (l : List Unit) : (enc l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h0 : (enc a).length = 0 := rfl
    rw [len_cons, ih, h0, List.length_cons]; omega

theorem len_nat_le (i : ℕ) : (enc i).length ≤ i := by
  show (Nat.bits i).length ≤ i
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.2 Nat.lt_two_pow_self

theorem nat_bits_poly : Poly (Nat.bits : ℕ → List Bool) := by
  let P : PolyProgram Nat.bits id (Nat.bits : ℕ → List Bool) :=
    (PolyProgram.identity (id : List Bool → List Bool)).recode Nat.bits (fun _ => rfl) (fun _ => rfl)
  exact ⟨(P.comp BooleanLists.packProgram).congr _ (fun _ => rfl)⟩

theorem int_parts_poly : Poly (fun z : ℤ => (decide (z < 0), z.natAbs)) :=
  ⟨(PolyProgram.identity (Signed.encode)).recode id (fun _ => rfl) (fun _ => rfl)⟩
theorem int_natAbs_poly : Poly (fun z : ℤ => z.natAbs) :=
  Poly.comp (f := fun x : Bool × ℕ => x.2) Poly.snd int_parts_poly
theorem rat_parts_poly : Poly (fun q : ℚ => (q.num, q.den)) :=
  ⟨(PolyProgram.identity (Ratio.encode)).recode id (fun _ => rfl) (fun _ => rfl)⟩
theorem rat_num_poly : Poly (fun q : ℚ => q.num) :=
  Poly.comp (f := fun x : ℤ × ℕ => x.1) Poly.fst rat_parts_poly
theorem rat_den_poly : Poly (fun q : ℚ => q.den) :=
  Poly.comp (f := fun x : ℤ × ℕ => x.2) Poly.snd rat_parts_poly

theorem take_poly {α β : Type} [Coding α] [Coding β] [Inhabited β] {f : α → List β} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).take (g a)) :=
  Poly.comp QMCNumericRuntime.parser_take_poly (Poly.pair hf hg)

theorem invScale_poly : Poly invScale := by
  unfold invScale
  have h1 : Poly (fun ε : ℚ => ε.den / ε.num.natAbs) :=
    Poly.comp poly_natDiv (Poly.pair rat_den_poly (Poly.comp int_natAbs_poly rat_num_poly))
  exact Poly.comp (f := fun x : ℕ × ℕ => x.1 + x.2) Poly.nat_add (Poly.pair h1 (Automatic.Poly.const 1))

abbrev A := (RawIn × List Unit) × (List Unit × List Unit)

theorem comp' {α β γ : Type} [Coding α] [Coding β] [Coding γ] (f : β → γ) (g : α → β)
    (hf : Poly f) (hg : Poly g) : Poly (fun a => f (g a)) := Poly.comp hf hg

variable (q : ℕ)

theorem zipRange_poly {α β : Type} [Coding α] [Coding β] [Inhabited β] {f : α → List β}
    (hf : Poly f) : Poly (fun a => (List.range (f a).length).zip (f a)) :=
  Poly.comp Poly.list_zip (Poly.pair (Poly.comp Poly.list_indices hf) hf)

theorem nextLevel_poly :
    Poly (fun x : (EdgeL × List Unit) × List Entry => nextLevel q x.1.1 x.1.2.length x.2) := by
  unfold nextLevel
  have h1 : Poly (fun y : ((EdgeL × List Unit) × List Entry) × (ℕ × Entry) =>
      childrenL q y.1.1.1 y.2.2.2) :=
    comp' (fun x : EdgeL × Node => childrenL q x.1 x.2)
      (fun y : ((EdgeL × List Unit) × List Entry) × (ℕ × Entry) => (y.1.1.1, y.2.2.2))
      (poly_childrenL q) (by fun_prop)
  have h2 : Poly (fun y : ((EdgeL × List Unit) × List Entry) × (ℕ × Entry) =>
      (childrenL q y.1.1.1 y.2.2.2).map (fun c => ((y.2.1, c.1), c.2))) :=
    Poly.list_map (f := fun (y : ((EdgeL × List Unit) × List Entry) × (ℕ × Entry)) (c : Tag × Node) =>
      ((y.2.1, c.1), c.2)) (by fun_prop) h1
  have h3 : Poly (fun x : (EdgeL × List Unit) × List Entry =>
      ((List.range x.2.length).zip x.2).flatMap
        (fun p => (childrenL q x.1.1 p.2.2).map (fun c => ((p.1, c.1), c.2)))) :=
    Poly.list_flatMap (f := fun (x : (EdgeL × List Unit) × List Entry) (p : ℕ × Entry) =>
      (childrenL q x.1.1 p.2.2).map (fun c => ((p.1, c.1), c.2))) h2 (zipRange_poly Poly.snd)
  have h4 : Poly (fun x : (EdgeL × List Unit) × List Entry => x.1.2.length) :=
    Poly.comp Poly.list_length (by fun_prop)
  exact take_poly h3 h4

def rootsOf (raw : RawIn) : List Entry :=
  (List.range raw.2.1.length).map (fun j => ((j, (0, (0, 0))), rootNode q raw j))

theorem rootsOf_poly : Poly (rootsOf q) := by
  unfold rootsOf
  have h1 : Poly (fun raw : RawIn => List.range raw.2.1.length) :=
    Poly.comp (f := fun xs : Tab => List.range xs.length) Poly.list_indices (by fun_prop)
  have h2 : Poly (fun x : RawIn × ℕ => ((x.2, ((0 : ℕ), ((0 : ℕ), (0 : ℕ)))), rootNode q x.1 x.2)) :=
    Poly.pair (Poly.pair Poly.snd (Automatic.Poly.const _)) (poly_rootNode q)
  exact Poly.list_map (f := fun (raw : RawIn) (j : ℕ) => ((j, ((0 : ℕ), ((0 : ℕ), (0 : ℕ)))), rootNode q raw j)) h2 h1

def stepL (E : EdgeL) (pad : List Unit) (acc : List (List Entry)) : List (List Entry) :=
  nextLevel q E pad.length (acc.head?.getD []) :: acc

theorem stepL_poly :
    Poly (fun p : A × (List (List Entry) × ℕ) => stepL q p.1.1.1.2.2.1 p.1.1.2 p.2.1) := by
  unfold stepL
  have h0 : Poly (fun p : A × (List (List Entry) × ℕ) => p.2.1) := by fun_prop
  have h1 : Poly (fun p : A × (List (List Entry) × ℕ) => (p.2.1.head?.getD [])) :=
    Poly.comp (Poly.list_head []) h0
  have h2 : Poly (fun p : A × (List (List Entry) × ℕ) => (p.1.1.1.2.2.1, p.1.1.2)) := by fun_prop
  have h3 : Poly (fun p : A × (List (List Entry) × ℕ) =>
      nextLevel q p.1.1.1.2.2.1 p.1.1.2.length (p.2.1.head?.getD [])) :=
    Poly.comp (nextLevel_poly q) (Poly.pair h2 h1)
  exact Poly.comp Poly.list_cons (Poly.pair h3 h0)

def levG (a : A) : List (List Entry) :=
  levelsRev q a.1.1.2.2.1 a.1.2.length a.2.1.length (rootsOf q a.1.1)

theorem levG_eq (a : A) : levG q a =
    (List.range a.2.1.length).foldl (fun acc (_ : ℕ) => stepL q a.1.1.2.2.1 a.1.2 acc)
      [rootsOf q a.1.1] := rfl

abbrev LX := (List Unit × EdgeL) × ((List Entry × List Val) × List Entry)

def cvOf (acc : List Entry × List Val) (i : ℕ) : List (Tag × Val) :=
  ((acc.1.zip acc.2).filter (fun e => decide (e.1.1.1 = i))).map (fun e => (e.1.1.2, e.2))

theorem cvOf_poly : Poly (fun x : (List Entry × List Val) × ℕ => cvOf x.1 x.2) := by
  unfold cvOf
  have hz : Poly (fun x : (List Entry × List Val) × ℕ => x.1.1.zip x.1.2) :=
    Poly.comp Poly.list_zip (by fun_prop)
  have hf := Poly.list_filter (f := fun (x : (List Entry × List Val) × ℕ) (e : Entry × Val) =>
    decide (e.1.1.1 = x.2)) (Poly.nat_eq_comp (by fun_prop) (by fun_prop)) hz
  have hm := Poly.list_map (f := fun (_ : (List Entry × List Val) × ℕ) (e : Entry × Val) =>
    (e.1.1.2, e.2)) (by fun_prop) hf
  exact hm

def cvStep (P : List Unit) (E : EdgeL) (acc : List Entry × List Val) (p : ℕ × Entry) : Val :=
  combineVal q P.length E p.2.2 (cvOf acc p.1)

theorem cvStep_poly : Poly (fun y : LX × (ℕ × Entry) => cvStep q y.1.1.1 y.1.1.2 y.1.2.1 y.2) := by
  have h1 : Poly (fun y : LX × (ℕ × Entry) => cvOf y.1.2.1 y.2.1) := by
    have hg : Poly (fun y : LX × (ℕ × Entry) => (y.1.2.1, y.2.1)) := by fun_prop
    have h := Poly.comp cvOf_poly hg
    exact h
  have h2 : Poly (fun y : LX × (ℕ × Entry) => ((y.1.1.1, y.1.1.2), (y.2.2.2, cvOf y.1.2.1 y.2.1))) :=
    Poly.pair (by fun_prop) (Poly.pair (by fun_prop) h1)
  have h := Poly.comp (poly_combineVal q) h2
  exact h

theorem levelVals_eq (P : List Unit) (E : EdgeL) (acc : List Entry × List Val) (lev : List Entry) :
    levelVals q P.length E acc lev = (lev, ((List.range lev.length).zip lev).map (cvStep q P E acc)) :=
  rfl

theorem levelVals_poly :
    Poly (fun x : LX => levelVals q x.1.1.length x.1.2 x.2.1 x.2.2) := by
  have hz : Poly (fun x : LX => (List.range x.2.2.length).zip x.2.2) := zipRange_poly (by fun_prop)
  have hl := Poly.list_map (f := fun (x : LX) (p : ℕ × Entry) => cvStep q x.1.1 x.1.2 x.2.1 p)
    (cvStep_poly q) hz
  have hs : Poly (fun x : LX => x.2.2) := by fun_prop
  have h := Poly.pair hs hl
  simp only [levelVals_eq]
  exact h

def valsInit (a : A) : List Entry × List Val :=
  ((levG q a).head?.getD [], ((levG q a).head?.getD []).map (fun e => leafVal q a.1.1.2.2.1 e.2))

def rootValsG (a : A) : List Val :=
  ((levG q a).tail.foldl (levelVals q a.2.2.length a.1.1.2.2.1) (valsInit q a)).2

theorem rootValsG_eq (a : A) : rootValsG q a =
    rootVals q a.2.2.length a.1.1.2.2.1 a.1.2.length a.2.1.length (rootsOf q a.1.1) := rfl

def LevOK (n M S T : ℕ) (lev : List Entry) : Prop :=
  lev.length ≤ M ∧ ∀ e ∈ lev, e.2.1.1.length = n ∧ (enc e.2).length ≤ S ∧
    (enc e.1.2).length ≤ T ∧ e.1.1 ≤ M

theorem LevOK.mono {n M S S' T : ℕ} {lev : List Entry} (h : LevOK n M S T lev) (hS : S ≤ S') :
    LevOK n M S' T lev :=
  ⟨h.1, fun e he => by
    obtain ⟨a, b, c, d⟩ := h.2 e he
    exact ⟨a, b.trans hS, c, d⟩⟩

theorem LevOK.nil (n M S T : ℕ) : LevOK n M S T [] := ⟨by simp, by simp⟩

def ChildBound (D : Polynomial ℕ) : Prop := ∀ (E : EdgeL) (nd : Node) (c : Tag × Node),
    c ∈ childrenL q E nd →
    (enc c.2).length ≤ (enc nd).length + D.eval ((enc E).length + nd.1.1.length) ∧
    c.2.1.1.length = nd.1.1.length ∧
    (enc c.1).length ≤ D.eval ((enc E).length + nd.1.1.length)

theorem nextLevel_ok (D : Polynomial ℕ) (hD : ChildBound q D)
    (E : EdgeL) (N n M S T : ℕ) (lev : List Entry) (h : LevOK n M S T lev) (hN : N ≤ M)
    (hT : D.eval ((enc E).length + n) ≤ T) :
    LevOK n M (S + D.eval ((enc E).length + n)) T (nextLevel q E N lev) := by
  refine ⟨(List.length_take_le _ _).trans hN, ?_⟩
  intro e he
  have he' := List.mem_of_mem_take he
  rw [List.mem_flatMap] at he'
  obtain ⟨p, hp, he2⟩ := he'
  rw [List.mem_map] at he2
  obtain ⟨c, hc, rfl⟩ := he2
  have hp1 := List.of_mem_zip hp
  have hi : p.1 < lev.length := List.mem_range.1 hp1.1
  obtain ⟨hn, hS, -, -⟩ := h.2 p.2 hp1.2
  obtain ⟨h1, h2, h3⟩ := hD E p.2.2 c hc
  rw [hn] at h1 h3
  have hl := h.1
  refine ⟨h2.trans hn, ?_, h3.trans hT, ?_⟩
  · show (enc c.2).length ≤ _
    omega
  · show p.1 ≤ M
    omega

theorem foldl_ignore {β γ : Type} (f : γ → γ) (l : List β) (init : γ) :
    l.foldl (fun acc _ => f acc) init = f^[l.length] init := by
  induction l generalizing init with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]

theorem iter_ok (D : Polynomial ℕ) (hD : ChildBound q D) (E : EdgeL) (pad : List Unit)
    (n M S0 T : ℕ) (roots : List Entry) (hr : LevOK n M S0 T roots) (hN : pad.length ≤ M)
    (hT : D.eval ((enc E).length + n) ≤ T) : ∀ k : ℕ,
    ((stepL q E pad)^[k] [roots]).length = k + 1 ∧
    ∀ lev ∈ (stepL q E pad)^[k] [roots],
      LevOK n M (S0 + k * D.eval ((enc E).length + n)) T lev
  | 0 => ⟨rfl, by
      intro lev hlev
      simp only [Function.iterate_zero, id, List.mem_singleton] at hlev
      subst hlev; simpa using hr⟩
  | k + 1 => by
    obtain ⟨hl, hall⟩ := iter_ok D hD E pad n M S0 T roots hr hN hT k
    rw [Function.iterate_succ_apply']
    generalize (stepL q E pad)^[k] [roots] = L at hl hall
    have hhead : LevOK n M (S0 + k * D.eval ((enc E).length + n)) T (L.head?.getD []) := by
      cases L with
      | nil => exact LevOK.nil _ _ _ _
      | cons h t => exact hall h (by simp)
    refine ⟨by simp [stepL, hl], ?_⟩
    intro lev hlev
    simp only [stepL, List.mem_cons] at hlev
    rcases hlev with rfl | hlev
    · refine (nextLevel_ok q D hD E pad.length n M _ T _ hhead hN hT).mono ?_
      rw [Nat.add_mul, one_mul, Nat.add_assoc]
    · exact (hall lev hlev).mono (by gcongr; omega)

theorem entry_len (M S T : ℕ) (e : Entry) (h1 : (enc e.2).length ≤ S) (h2 : (enc e.1.2).length ≤ T)
    (h3 : e.1.1 ≤ M) : (enc e).length ≤ 2 * (2 * M + 1 + T) + 1 + S := by
  rw [len_pair, len_pair]
  have := len_nat_le e.1.1
  omega

theorem lev_len {n M S T : ℕ} {lev : List Entry} (h : LevOK n M S T lev) :
    (enc lev).length ≤ M * (2 * (2 * (2 * M + 1 + T) + 1 + S) + 1) :=
  (len_list_le lev _ (fun e he => by
    obtain ⟨_, a, b, c⟩ := h.2 e he
    exact entry_len M S T e a b c)).trans (Nat.mul_le_mul_right _ h.1)

theorem A_bounds (a : A) :
    (enc a.1.1).length ≤ (enc a).length ∧ a.1.2.length ≤ (enc a).length ∧
    a.2.1.length ≤ (enc a).length ∧ a.2.2.length ≤ (enc a).length ∧
    (enc a.1.1.2.2.1).length ≤ (enc a).length ∧ a.1.1.2.1.length ≤ (enc a).length := by
  have e1 := len_pair a; have e2 := len_pair a.1; have e3 := len_pair a.2
  have e4 := len_pair a.1.1; have e5 := len_pair a.1.1.2; have e6 := len_pair a.1.1.2.2
  have u1 := len_unit a.1.2; have u2 := len_unit a.2.1; have u3 := len_unit a.2.2
  have l1 := len_length_le a.1.1.2.1
  omega

theorem enc_tag0 : (enc ((0 : ℕ), ((0 : ℕ), (0 : ℕ)))).length = 2 := by
  rw [len_pair, len_pair]
  have h0 : (enc (0 : ℕ)).length = 0 := by
    show (Nat.bits 0).length = 0
    simp
  simp only [h0]

def RootBound (D0 : Polynomial ℕ) : Prop := ∀ (raw : RawIn) (j : ℕ), j ≤ raw.2.1.length →
    (enc (rootNode q raw j)).length ≤ D0.eval ((enc raw).length) ∧
    (rootNode q raw j).1.1.length = raw.2.1.length

theorem roots_ok (D0 : Polynomial ℕ) (hD0 : RootBound q D0) (raw : RawIn) (M T : ℕ)
    (hM : raw.2.1.length ≤ M) (hT : 2 ≤ T) :
    LevOK raw.2.1.length M (D0.eval ((enc raw).length)) T (rootsOf q raw) := by
  refine ⟨by simp [rootsOf]; exact hM, ?_⟩
  intro e he
  simp only [rootsOf, List.mem_map, List.mem_range] at he
  obtain ⟨j, hj, rfl⟩ := he
  obtain ⟨h1, h2⟩ := hD0 raw j hj.le
  refine ⟨h2, h1, ?_, ?_⟩
  · show (enc ((0 : ℕ), ((0 : ℕ), (0 : ℕ)))).length ≤ T
    rw [enc_tag0]; exact hT
  · show j ≤ M
    omega

theorem levG_iter_ok (D D0 : Polynomial ℕ) (hD : ChildBound q D) (hD0 : RootBound q D0) (a : A) :
    ∀ k : ℕ,
    ((stepL q a.1.1.2.2.1 a.1.2)^[k] [rootsOf q a.1.1]).length = k + 1 ∧
    ∀ lev ∈ (stepL q a.1.1.2.2.1 a.1.2)^[k] [rootsOf q a.1.1],
      LevOK a.1.1.2.1.length (a.1.2.length + a.1.1.2.1.length)
        (D0.eval ((enc a.1.1).length) + k * D.eval ((enc a.1.1.2.2.1).length + a.1.1.2.1.length))
        (D.eval ((enc a.1.1.2.2.1).length + a.1.1.2.1.length) + 2) lev :=
  iter_ok q D hD _ _ _ _ _ _ _ (roots_ok q D0 hD0 _ _ _ (by omega) (by omega)) (by omega) (by omega)

theorem levG_eq_iter (a : A) :
    levG q a = (stepL q a.1.1.2.2.1 a.1.2)^[a.2.1.length] [rootsOf q a.1.1] := by
  rw [levG_eq, foldl_ignore (stepL q a.1.1.2.2.1 a.1.2), List.length_range]

open Polynomial in
theorem levG_poly : Poly (levG q) := by
  obtain ⟨D, hD⟩ := size_child q
  obtain ⟨D0, hD0⟩ := size_rootNode q
  have hfun : levG q = fun a : A => (List.range a.2.1.length).foldl
      (fun acc (_ : ℕ) => stepL q a.1.1.2.2.1 a.1.2 acc) [rootsOf q a.1.1] := funext (levG_eq q)
  rw [hfun]
  have hxs : Poly (fun a : A => List.range a.2.1.length) := by
    have h := Poly.comp (Poly.list_indices (α := Unit)) (show Poly (fun a : A => a.2.1) by fun_prop)
    exact h
  have hg : Poly (fun a : A => [rootsOf q a.1.1]) := by
    have h1 : Poly (fun a : A => rootsOf q a.1.1) := Poly.comp (rootsOf_poly q) (by fun_prop)
    have h := Poly.comp Poly.list_cons (Poly.pair h1 (Automatic.Poly.const ([] : List (List Entry))))
    exact h
  let Dd : Polynomial ℕ := D.comp (X + X)
  let Sp : Polynomial ℕ := D0 + X * Dd
  let LBp : Polynomial ℕ := (X + X) * (2 * (2 * (2 * (X + X) + 1 + (Dd + 2)) + 1 + Sp) + 1)
  refine FptBridge.poly_foldl (op := fun (a : A) (acc : List (List Entry)) (_ : ℕ) =>
    stepL q a.1.1.2.2.1 a.1.2 acc) (stepL_poly q) hxs hg ((X + 1) * (2 * LBp + 1)) ?_
  intro a pre suf hps
  have hlen : pre.length ≤ a.2.1.length := by
    have := congrArg List.length hps; simp at this; omega
  rw [foldl_ignore (stepL q a.1.1.2.2.1 a.1.2)]
  obtain ⟨hL, hall⟩ := levG_iter_ok q D D0 hD hD0 a pre.length
  generalize (stepL q a.1.1.2.2.1 a.1.2)^[pre.length] [rootsOf q a.1.1] = L at hL hall
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := A_bounds a
  set s := (enc a).length
  have hC : D.eval ((enc a.1.1.2.2.1).length + a.1.1.2.1.length) ≤ D.eval (s + s) :=
    polynomial_eval_mono _ (by omega)
  have hS0 : D0.eval ((enc a.1.1).length) ≤ D0.eval s := polynomial_eval_mono _ b1
  have h1 := len_list_le L _ (fun lev hlev => lev_len (hall lev hlev))
  rw [hL] at h1
  refine h1.trans ?_
  simp only [LBp, Sp, Dd, eval_mul, eval_add, eval_X, eval_one, eval_comp, eval_ofNat]
  gcongr <;> omega

theorem valsInit_poly : Poly (valsInit q) := by
  unfold valsInit
  have hh : Poly (fun a : A => (levG q a).head?.getD []) := Poly.comp (Poly.list_head []) (levG_poly q)
  have hf : Poly (fun y : A × Entry => leafVal q y.1.1.1.2.2.1 y.2.2) := by
    have hg : Poly (fun y : A × Entry => (y.1.1.1.2.2.1, y.2.2)) := by fun_prop
    have h := Poly.comp (poly_leafVal q) hg
    exact h
  have hm := Poly.list_map (f := fun (a : A) (e : Entry) => leafVal q a.1.1.2.2.1 e.2) hf hh
  exact Poly.pair hh hm

def VOK (n M S T V : ℕ) (acc : List Entry × List Val) : Prop :=
  LevOK n M S T acc.1 ∧ acc.2.length ≤ M ∧ ∀ v ∈ acc.2, (enc v).length ≤ V

theorem vfold_ok (Dc : Polynomial ℕ)
    (hDc : ∀ (P : ℕ) (E : EdgeL) (nd : Node) (cv : List (Tag × Val)),
      (enc (combineVal q P E nd cv)).length ≤ Dc.eval (P + (enc E).length + (enc nd).length))
    (Pl : List Unit) (E : EdgeL) (n M S T V : ℕ)
    (hV : Dc.eval (Pl.length + (enc E).length + S) ≤ V) :
    ∀ (pre : List (List Entry)) (init : List Entry × List Val),
      (∀ lev ∈ pre, LevOK n M S T lev) → VOK n M S T V init →
      VOK n M S T V (pre.foldl (levelVals q Pl.length E) init)
  | [], init, _, h => h
  | lev :: pre, init, hp, h => by
    rw [List.foldl_cons]
    refine vfold_ok Dc hDc Pl E n M S T V hV pre _ (fun l hl => hp l (by simp [hl])) ?_
    have hlev := hp lev (by simp)
    rw [levelVals_eq]
    refine ⟨hlev, ?_, ?_⟩
    · simp only [List.length_map, List.length_zip, List.length_range]
      exact (min_le_left _ _).trans hlev.1
    · intro v hv
      simp only [List.mem_map] at hv
      obtain ⟨p, hp', rfl⟩ := hv
      have hp1 := List.of_mem_zip hp'
      obtain ⟨-, hS, -, -⟩ := hlev.2 p.2 hp1.2
      refine (hDc _ _ _ _).trans (le_trans ?_ hV)
      exact polynomial_eval_mono _ (by omega)

open Polynomial in
theorem rootValsG_poly : Poly (rootValsG q) := by
  obtain ⟨D, hD⟩ := size_child q
  obtain ⟨D0, hD0⟩ := size_rootNode q
  obtain ⟨Dl, hDl⟩ := size_leafVal q
  obtain ⟨Dc, hDc⟩ := size_combineVal q
  have hop : Poly (fun p : A × ((List Entry × List Val) × List Entry) =>
      levelVals q p.1.2.2.length p.1.1.1.2.2.1 p.2.1 p.2.2) := by
    have hg : Poly (fun p : A × ((List Entry × List Val) × List Entry) =>
      ((p.1.2.2, p.1.1.1.2.2.1), (p.2.1, p.2.2))) := by fun_prop
    have h := Poly.comp (levelVals_poly q) hg
    exact h
  have hxs : Poly (fun a : A => (levG q a).tail) := Poly.comp Poly.list_tail (levG_poly q)
  let Dd : Polynomial ℕ := D.comp (X + X)
  let Sp : Polynomial ℕ := D0 + X * Dd
  let LBp : Polynomial ℕ := (X + X) * (2 * (2 * (2 * (X + X) + 1 + (Dd + 2)) + 1 + Sp) + 1)
  let Vp : Polynomial ℕ := Dl.comp (X + Sp) + Dc.comp (X + X + Sp)
  have hF := FptBridge.poly_foldl (op := fun (a : A) (acc : List Entry × List Val) (lev : List Entry) =>
    levelVals q a.2.2.length a.1.1.2.2.1 acc lev) hop hxs (valsInit_poly q)
    (2 * LBp + 1 + (X + X) * (2 * Vp + 1)) ?_
  · have h := Poly.comp (Poly.snd) hF
    exact h
  intro a pre suf hps
  show (enc (pre.foldl (levelVals q a.2.2.length a.1.1.2.2.1) (valsInit q a))).length ≤ _
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := A_bounds a
  set s := (enc a).length
  set n := a.1.1.2.1.length
  set M := a.1.2.length + n
  set C := D.eval ((enc a.1.1.2.2.1).length + n)
  set SR := D0.eval ((enc a.1.1).length) + a.2.1.length * C
  set T := C + 2
  set V := Dl.eval ((enc a.1.1.2.2.1).length + SR) +
    Dc.eval (a.2.2.length + (enc a.1.1.2.2.1).length + SR)
  have hlevs : ∀ lev ∈ levG q a, LevOK n M SR T lev := by
    rw [levG_eq_iter]
    exact (levG_iter_ok q D D0 hD hD0 a a.2.1.length).2
  have hinit : VOK n M SR T V (valsInit q a) := by
    have hh : LevOK n M SR T ((levG q a).head?.getD []) := by
      cases h : levG q a with
      | nil => exact LevOK.nil _ _ _ _
      | cons l t => exact hlevs l (by rw [h]; simp)
    refine ⟨hh, by simp only [valsInit, List.length_map]; exact hh.1, ?_⟩
    intro v hv
    simp only [valsInit, List.mem_map] at hv
    obtain ⟨e, he, rfl⟩ := hv
    obtain ⟨-, hS, -, -⟩ := hh.2 e he
    refine (hDl _ _).trans (le_trans ?_ (Nat.le_add_right _ _))
    exact polynomial_eval_mono _ (by omega)
  have hpre : ∀ lev ∈ pre, LevOK n M SR T lev := fun lev hl =>
    hlevs lev (List.mem_of_mem_tail (hps ▸ List.mem_append_left suf hl))
  have hok := vfold_ok q Dc hDc a.2.2 a.1.1.2.2.1 n M SR T V (Nat.le_add_left _ _) pre _ hpre hinit
  obtain ⟨hk1, hk2, hk3⟩ := hok
  have hC : C ≤ D.eval (s + s) := polynomial_eval_mono _ (by omega)
  have hS0 : D0.eval ((enc a.1.1).length) ≤ D0.eval s := polynomial_eval_mono _ b1
  have hSR : SR ≤ D0.eval s + s * D.eval (s + s) := by
    show D0.eval ((enc a.1.1).length) + a.2.1.length * C ≤ _
    gcongr
  have hV : V ≤ Dl.eval (s + (D0.eval s + s * D.eval (s + s))) +
      Dc.eval (s + s + (D0.eval s + s * D.eval (s + s))) := by
    show Dl.eval ((enc a.1.1.2.2.1).length + SR) +
      Dc.eval (a.2.2.length + (enc a.1.1.2.2.1).length + SR) ≤ _
    apply Nat.add_le_add
    · exact polynomial_eval_mono _ (by omega)
    · exact polynomial_eval_mono _ (by omega)
  rw [len_pair]
  have e1 := lev_len hk1
  have e2 := len_list_le _ _ hk3
  have e3 : (pre.foldl (levelVals q a.2.2.length a.1.1.2.2.1) (valsInit q a)).2.length * (2 * V + 1)
      ≤ M * (2 * V + 1) := Nat.mul_le_mul_right _ hk2
  have hM : M ≤ s + s := by omega
  have hT : T ≤ D.eval (s + s) + 2 := by omega
  have key : M * (2 * (2 * (2 * M + 1 + T) + 1 + SR) + 1) ≤
      (s + s) * (2 * (2 * (2 * (s + s) + 1 + (D.eval (s + s) + 2)) + 1 +
        (D0.eval s + s * D.eval (s + s))) + 1) := by gcongr
  have key2 : M * (2 * V + 1) ≤ (s + s) * (2 * (Dl.eval (s + (D0.eval s + s * D.eval (s + s))) +
      Dc.eval (s + s + (D0.eval s + s * D.eval (s + s)))) + 1) := by gcongr
  simp only [Vp, LBp, Sp, Dd, eval_mul, eval_add, eval_X, eval_one, eval_comp, eval_ofNat]
  omega

def finalZ (a : A) : ℚ :=
  weight0 a.1.1 * prodL ((rootValsG q a).map (fun w => (candMinL q w.1 w.2 (e0L q) (onesL q))⁻¹))

theorem finalZ_poly : Poly (finalZ q) := by
  have hw : Poly (fun a : A => weight0 a.1.1) := Poly.comp poly_weight0 (by fun_prop)
  have hc : Poly (fun y : A × Val => candMinL q y.2.1 y.2.2 (e0L q) (onesL q)) := by
    have hg : Poly (fun y : A × Val => ((y.2.1, y.2.2), (e0L q, onesL q))) :=
      Poly.pair (by fun_prop) (Automatic.Poly.const _)
    have h := Poly.comp (poly_candMinL q) hg
    exact h
  have hi : Poly (fun y : A × Val => (candMinL q y.2.1 y.2.2 (e0L q) (onesL q))⁻¹) := by
    have h := Poly.comp Poly.rat_div (Poly.pair (Automatic.Poly.const (1 : ℚ)) hc)
    simp only [one_div] at h
    exact h
  have hm := Poly.list_map (f := fun (_ : A) (w : Val) => (candMinL q w.1 w.2 (e0L q) (onesL q))⁻¹)
    hi (rootValsG_poly q)
  have hp := Poly.comp poly_prodL hm
  have h := Poly.comp Poly.rat_mul (Poly.pair hw hp)
  unfold finalZ
  exact h

def sizeL (raw : RawIn) : List Unit :=
  (Nat.bits raw.2.1.length).map (fun _ => ()) ++ (Nat.bits (invScale raw.2.2.2)).map (fun _ => ())
    ++ [()]

def repL (c : ℕ) (raw : RawIn) : List Unit := (List.replicate c ()).flatMap (fun _ => sizeL raw)

theorem sizeL_length (raw : RawIn) : (sizeL raw).length = sizeParam raw.2.1.length raw.2.2.2 := by
  simp [sizeL, sizeParam, Nat.size_eq_bits_len]

theorem repL_length (c : ℕ) (raw : RawIn) :
    (repL c raw).length = c * sizeParam raw.2.1.length raw.2.2.2 := by
  simp [repL, List.length_flatMap, sizeL_length]

theorem sizeL_poly : Poly sizeL := by
  have unary : ∀ g : RawIn → ℕ, Poly g → Poly (fun raw => (Nat.bits (g raw)).map (fun _ => ())) := by
    intro g hg
    have h1 : Poly (fun raw => Nat.bits (g raw)) := Poly.comp nat_bits_poly hg
    have h := Poly.list_map (f := fun (_ : RawIn) (_ : Bool) => ()) (Automatic.Poly.const ()) h1
    exact h
  have h1 := unary (fun raw => raw.2.1.length) (Poly.comp Poly.list_length (by fun_prop))
  have h2 := unary (fun raw => invScale raw.2.2.2) (Poly.comp invScale_poly (by fun_prop))
  have h3 := Poly.comp Poly.list_append (Poly.pair h1 h2)
  have h4 := Poly.comp Poly.list_append (Poly.pair h3 (Automatic.Poly.const [()]))
  unfold sizeL
  exact h4

theorem repL_poly (c : ℕ) : Poly (repL c) := by
  have h := Poly.list_flatMap (f := fun (raw : RawIn) (_ : Unit) => sizeL raw)
    (Poly.comp sizeL_poly Poly.fst) (Automatic.Poly.const (List.replicate c ()))
  unfold repL
  exact h

theorem coreZ_eq (cR cP : ℕ) (x : RawIn × List Unit) :
    coreZ q cR cP x.1 x.2.length = finalZ q (x, (repL cR x.1, repL cP x.1 ++ [(), (), ()])) := by
  unfold finalZ
  rw [rootValsG_eq]
  simp only [List.length_append, repL_length, List.length_cons, List.length_nil]
  rfl

end PB

theorem poly_coreZ (q cR cP : ℕ) :
    Poly (fun x : RawIn × List Unit => coreZ q cR cP x.1 x.2.length) := by
  have hg : Poly (fun x : RawIn × List Unit => (x, (PB.repL cR x.1, PB.repL cP x.1 ++ [(), (), ()]))) :=
    Poly.pair Poly.identity (Poly.pair (Poly.comp (PB.repL_poly cR) Poly.fst)
      (Poly.comp Poly.list_append (Poly.pair (Poly.comp (PB.repL_poly cP) Poly.fst)
        (Automatic.Poly.const [(), (), ()]))))
  have h := Poly.comp (PB.finalZ_poly q) hg
  simp only [PB.coreZ_eq q cR cP]
  exact h
end MSCAlg
end

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic in
theorem solution (q cR cP : ℕ) :
    Poly (fun x : MSCAlg.RawIn × List Unit => MSCAlg.coreZ q cR cP x.1 x.2.length) :=
  MSCAlg.poly_coreZ q cR cP
