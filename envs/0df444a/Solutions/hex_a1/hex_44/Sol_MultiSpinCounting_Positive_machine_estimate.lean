-- Prove2me | solution 1 for MultiSpinCounting.Positive.machine_estimate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:42:22.552135+00:00
-- url     : https://prove2.me/submissions/c65be3f7-7bf4-4262-bdfc-02edbbcbda4b

import Definitions.hex_2e.hex_76.Def_MultiSpinCounting_Positive_MSCAlgDefs
import Theorems.hex_2d.hex_0e.Thm_MSCAlg_coreZ_correct
import Theorems.hex_77.hex_0f.Thm_MSCAlg_poly_coreZ
import Theorems.hex_93.hex_03.Thm_MSCAlg_parse_exists
import Theorems.hex_87.hex_ad.Thm_MSCAlg_sym_fpt_of_poly
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_31.hex_b4.Def_ChvatalOneHard398_SAT_PolyBridge
import Theorems.hex_a2.hex_2c.Thm_FptBridge_poly_foldl
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow
import Definitions.hex_ce.hex_f1.Def_ChvatalOneHard398_SAT_Codec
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

namespace MSCAlg.GLUE
open MultiSpinCounting.Positive OnlineCRS.Combine OAI.MetricKMedian.Binary
  OAI.MetricKMedian.Binary.Automatic ChvatalOneHard398.SAT.Bridge ChvatalOneHard398.SAT.Codec

theorem two_pow_size_le (m : ℕ) (hm : 1 ≤ m) : 2 ^ Nat.size m ≤ 2 * m := by
  obtain ⟨k, hk⟩ : ∃ k, Nat.size m = k + 1 :=
    ⟨Nat.size m - 1, by have := Nat.size_pos.2 (show 0 < m by omega); omega⟩
  have h1 : ¬ (Nat.size m ≤ k) := by omega
  rw [Nat.size_le, not_lt] at h1
  rw [hk, pow_succ]; omega

theorem poly_sizeParam : Poly (fun x : ℕ × ℚ => sizeParam x.1 x.2) := by
  have h1 : Poly (fun x : ℕ × ℚ => Nat.size x.1) := Automatic.Poly.comp poly_natSize Automatic.Poly.fst
  have hden : Poly (fun x : ℕ × ℚ => x.2.den) := Automatic.Poly.comp rat_den_poly Automatic.Poly.snd
  have hnum : Poly (fun x : ℕ × ℚ => x.2.num.natAbs) :=
    Automatic.Poly.comp int_natAbs_poly (Automatic.Poly.comp rat_num_poly Automatic.Poly.snd)
  have hdiv : Poly (fun x : ℕ × ℚ => x.2.den / x.2.num.natAbs) :=
    Automatic.Poly.comp poly_natDiv (Automatic.Poly.pair hden hnum)
  have hinv : Poly (fun x : ℕ × ℚ => x.2.den / x.2.num.natAbs + 1) :=
    Automatic.Poly.comp (f := fun x : ℕ × ℕ => x.1 + x.2) Automatic.Poly.nat_add (Automatic.Poly.pair hdiv (Automatic.Poly.const 1))
  have h2 : Poly (fun x : ℕ × ℚ => Nat.size (x.2.den / x.2.num.natAbs + 1)) :=
    Automatic.Poly.comp poly_natSize hinv
  have h3 : Poly (fun x : ℕ × ℚ => Nat.size x.1 + Nat.size (x.2.den / x.2.num.natAbs + 1) + 1) :=
    Automatic.Poly.comp (f := fun x : ℕ × ℕ => x.1 + x.2) Automatic.Poly.nat_add (Automatic.Poly.pair (Automatic.Poly.comp (f := fun x : ℕ × ℕ => x.1 + x.2) Automatic.Poly.nat_add (Automatic.Poly.pair h1 h2)) (Automatic.Poly.const 1))
  exact h3

theorem pad_ok (q : ℕ) (hq : 3 ≤ q) (K α D : ℝ) (hK : 1 ≤ K) (hα : 0 ≤ α) (hD : 1 ≤ D) (cR : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (Φ : Instance n q ℚ) (hw : WalkBound Φ n K α D) (ε : ℚ) :
    ∀ r ≤ depthOf cR n ε, n * q ^ (2 * r) * sawMax Φ r ≤
      2 ^ ((1 + ⌈α⌉₊ + ⌈K⌉₊ + q ^ 2 * ⌈D⌉₊ * cR) * sizeParam n ε) := by
  intro r hr
  set s := sizeParam n ε with hs
  set A := ⌈α⌉₊
  set kK := ⌈K⌉₊
  set B := q ^ 2 * ⌈D⌉₊
  have hs1 : 1 ≤ s := by rw [hs]; unfold sizeParam; omega
  have hns : n ≤ 2 ^ s := by
    have := Nat.lt_size_self n
    have : 2 ^ Nat.size n ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by rw [hs]; unfold sizeParam; omega)
    omega
  have hrs : r ≤ cR * s := by simpa [depthOf, hs] using hr
  have hN : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  have hnR : (n : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast hns
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn

  have hnα : (n : ℝ) ^ α ≤ ((2 : ℝ) ^ s) ^ A := by
    calc (n : ℝ) ^ α ≤ (n : ℝ) ^ (A : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil α)
      _ = (n : ℝ) ^ A := Real.rpow_natCast _ _
      _ ≤ ((2 : ℝ) ^ s) ^ A := pow_le_pow_left₀ (by positivity) hnR A
  have hKb : K ≤ ((2 : ℝ) ^ s) ^ kK := by
    calc K ≤ (kK : ℝ) := Nat.le_ceil K
      _ ≤ (2 : ℝ) ^ kK := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ ((2 : ℝ) ^ s) ^ kK := pow_le_pow_left₀ (by norm_num)
          (by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hs1) kK
  have hqD : (q : ℝ) ^ (2 * r) * D ^ r ≤ (2 : ℝ) ^ (B * cR * s) := by
    have hB : (q : ℝ) ^ 2 * D ≤ (2 : ℝ) ^ B := by
      calc (q : ℝ) ^ 2 * D ≤ (q : ℝ) ^ 2 * (⌈D⌉₊ : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.le_ceil D) (by positivity)
        _ = (B : ℝ) := by simp [B]
        _ ≤ (2 : ℝ) ^ B := by exact_mod_cast (Nat.lt_two_pow_self).le
    calc (q : ℝ) ^ (2 * r) * D ^ r = ((q : ℝ) ^ 2 * D) ^ r := by rw [mul_pow, pow_mul]
      _ ≤ ((2 : ℝ) ^ B) ^ r := pow_le_pow_left₀ (by positivity) hB r
      _ = (2 : ℝ) ^ (B * r) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ (B * cR * s) := pow_le_pow_right₀ (by norm_num)
          (calc B * r ≤ B * (cR * s) := Nat.mul_le_mul_left _ hrs
            _ = B * cR * s := by ring)
  have hsaw : (sawMax Φ r : ℝ) ≤ K * (n : ℝ) ^ α * D ^ r := hw r
  have key : ((n * q ^ (2 * r) * sawMax Φ r : ℕ) : ℝ) ≤
      (((2 ^ ((1 + A + kK + B * cR) * s) : ℕ)) : ℝ) := by
    push_cast
    have hK0 : 0 ≤ K := by linarith
    calc (n : ℝ) * (q : ℝ) ^ (2 * r) * (sawMax Φ r : ℝ)
        ≤ (n : ℝ) * (q : ℝ) ^ (2 * r) * (K * (n : ℝ) ^ α * D ^ r) :=
          mul_le_mul_of_nonneg_left hsaw (by positivity)
      _ = (n : ℝ) * K * (n : ℝ) ^ α * ((q : ℝ) ^ (2 * r) * D ^ r) := by ring
      _ ≤ (2 : ℝ) ^ s * ((2 : ℝ) ^ s) ^ kK * ((2 : ℝ) ^ s) ^ A * (2 : ℝ) ^ (B * cR * s) := by
          gcongr
      _ = (2 : ℝ) ^ ((1 + A + kK + B * cR) * s) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
          congr 1; ring
  exact_mod_cast key

theorem encRat_length_pos (x : ℚ) : 1 ≤ (encRat x).length := by
  simp only [encRat, List.length_append, List.length_singleton]; omega

theorem time_ok' (C0 cK : ℕ) {n : ℕ} (hn : 1 ≤ n) (LI LR : ℕ) (hLR : 1 ≤ LR) (ε : ℚ) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ((C0 * 2 ^ (C0 * (cK * sizeParam n ε)) * ((LI + 1 + LR) + 1) ^ C0 : ℕ) : ℝ) ≤
      (((n : ℝ) + LI + LR) / (ε : ℝ)) ^ (C0 * (3 + 5 * cK) + 1) := by
  set Y : ℝ := (n : ℝ) + LI + LR with hY
  set X : ℝ := Y / (ε : ℝ) with hX
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hε1R : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ LR := by exact_mod_cast hLR
  have hY2 : 2 ≤ Y := by rw [hY]; have : (0:ℝ) ≤ LI := Nat.cast_nonneg _
                         linarith
  have hYX : Y ≤ X := by rw [hX, le_div_iff₀ hεR]; nlinarith
  have hX2 : 2 ≤ X := le_trans hY2 hYX
  have hX1 : 1 ≤ X := by linarith

  set s := sizeParam n ε with hs
  have hinv : ((invScale ε : ℕ) : ℝ) ≤ 2 / ε := by
    unfold invScale
    have hnum : 0 < ε.num := Rat.num_pos.2 hε0
    have hden : (0 : ℝ) < ε.den := by exact_mod_cast ε.den_pos
    have hnumR : (0 : ℝ) < (ε.num.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hnum.ne'
    have hdivle : ((ε.den / ε.num.natAbs : ℕ) : ℝ) ≤ (ε.den : ℝ) / ε.num.natAbs :=
      Nat.cast_div_le
    have hεeq : (ε : ℝ) = (ε.num.natAbs : ℝ) / ε.den := by
      have h1 : ((ε.num.natAbs : ℤ) : ℝ) = (ε.num : ℝ) := by
        rw [Int.natAbs_of_nonneg hnum.le]
      rw [Rat.cast_def, ← h1, Int.cast_natCast]
    have h1e : (ε.den : ℝ) / ε.num.natAbs = 1 / ε := by
      rw [hεeq]; field_simp
    push_cast
    rw [h1e] at hdivle
    have : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hεR]; linarith
    calc ((ε.den / ε.num.natAbs : ℕ) : ℝ) + 1 ≤ 1 / ε + 1 / ε := by linarith
      _ = 2 / ε := by ring
  have hpow : ((2 ^ s : ℕ) : ℝ) ≤ 16 * X := by
    have h1 := two_pow_size_le n hn
    have h2 := two_pow_size_le (invScale ε) (by unfold invScale; exact Nat.le_add_left 1 _)
    have hsplit : 2 ^ s = 2 ^ Nat.size n * 2 ^ Nat.size (invScale ε) * 2 := by
      rw [hs]; unfold sizeParam; rw [pow_add, pow_add, pow_one]
    have h3 : ((2 ^ s : ℕ) : ℝ) ≤ (2 * n : ℝ) * (2 * (invScale ε : ℝ)) * 2 := by
      rw [hsplit]; push_cast
      have h1' : (2 : ℝ) ^ Nat.size n ≤ 2 * n := by exact_mod_cast h1
      have h2' : (2 : ℝ) ^ Nat.size (invScale ε) ≤ 2 * (invScale ε : ℝ) := by exact_mod_cast h2
      gcongr
    have h4 : (2 * n : ℝ) * (2 * (invScale ε : ℝ)) * 2 ≤ (2 * n : ℝ) * (2 * (2 / ε)) * 2 := by
      gcongr
    have h5 : (2 * n : ℝ) * (2 * (2 / ε)) * 2 = 16 * ((n : ℝ) / ε) := by ring
    have h6 : (n : ℝ) / ε ≤ X := by
      rw [hX]; apply div_le_div_of_nonneg_right _ hεR.le
      have : (0:ℝ) ≤ LI := Nat.cast_nonneg _
      rw [hY]; linarith
    linarith
  have hw : (((LI + 1 + LR) + 1 : ℕ) : ℝ) ≤ 2 * X := by
    push_cast
    have : (0:ℝ) ≤ LI := Nat.cast_nonneg _
    have : LI + 1 + LR + 1 ≤ 2 * Y := by rw [hY]; linarith
    linarith
  have hC0 : (C0 : ℝ) ≤ X ^ C0 := by
    calc (C0 : ℝ) ≤ (2 : ℝ) ^ C0 := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ X ^ C0 := pow_le_pow_left₀ (by norm_num) hX2 C0
  have h16 : (16 : ℝ) ≤ X ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ X ^ 4 := pow_le_pow_left₀ (by norm_num) hX2 4
  have hA : ((2 ^ (C0 * (cK * s)) : ℕ) : ℝ) ≤ X ^ (5 * (C0 * cK)) := by
    have : (2 ^ (C0 * (cK * s)) : ℕ) = (2 ^ s) ^ (C0 * cK) := by
      rw [← pow_mul]; congr 1; ring
    rw [this]; push_cast
    calc ((2 : ℝ) ^ s) ^ (C0 * cK) ≤ (16 * X) ^ (C0 * cK) := by
          apply pow_le_pow_left₀ (by positivity); exact_mod_cast hpow
      _ ≤ (X ^ 4 * X) ^ (C0 * cK) := by
          apply pow_le_pow_left₀ (by positivity); nlinarith
      _ = X ^ (5 * (C0 * cK)) := by rw [← pow_succ, ← pow_mul]
  have hB : ((((LI + 1 + LR) + 1) ^ C0 : ℕ) : ℝ) ≤ X ^ (2 * C0) := by
    push_cast
    calc (((LI + 1 + LR) : ℝ) + 1) ^ C0 ≤ (2 * X) ^ C0 := by
          apply pow_le_pow_left₀ (by positivity); exact_mod_cast hw
      _ ≤ (X * X) ^ C0 := by apply pow_le_pow_left₀ (by positivity); nlinarith
      _ = X ^ (2 * C0) := by rw [← sq, ← pow_mul]
  calc ((C0 * 2 ^ (C0 * (cK * s)) * ((LI + 1 + LR) + 1) ^ C0 : ℕ) : ℝ)
      = (C0 : ℝ) * ((2 ^ (C0 * (cK * s)) : ℕ) : ℝ) *
          ((((LI + 1 + LR) + 1) ^ C0 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ X ^ C0 * X ^ (5 * (C0 * cK)) * X ^ (2 * C0) := by gcongr
    _ = X ^ (C0 * (3 + 5 * cK)) := by rw [← pow_add, ← pow_add]; congr 1; ring
    _ ≤ X ^ (C0 * (3 + 5 * cK) + 1) := pow_le_pow_right₀ hX1 (by omega)

theorem time_ok (C0 cK : ℕ) {n q : ℕ} (hn : 1 ≤ n) (Φ : Instance n q ℚ) (ε : ℚ) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ((C0 * 2 ^ (C0 * (cK * sizeParam n ε)) * ((inputEncoding Φ ε).length + 1) ^ C0 : ℕ) : ℝ) ≤
      (((n : ℝ) + (encInstance Φ).length + (encRat ε).length) / (ε : ℝ)) ^ (C0 * (3 + 5 * cK) + 1) := by
  have h : (inputEncoding Φ ε).length = (encInstance Φ).length + 1 + (encRat ε).length := by
    simp only [inputEncoding, List.length_append, List.length_singleton]
  rw [h]
  exact time_ok' C0 cK hn _ _ (encRat_length_pos ε) ε hε0 hε1

theorem main (q : ℕ) (hq : 3 ≤ q) (K α D : ℝ) (hK : 1 ≤ K) (hα : 0 ≤ α)
    (hD : 1 ≤ D) (cR cP : ℕ) :
    ∃ (C : ℕ) (M : BitMachine), 0 < C ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (Φ : Instance n q ℚ),
        Φ.active = Finset.univ → IsPositive Φ → WalkBound Φ n K α D →
        ∀ ε : ℚ, 0 < ε → ε < 1 →
        ∃ (Zhat : ℚ) (m : ℕ),
          (Zhat : ℝ) = zhatMath cR cP ⟨0, by omega⟩ Φ ε ∧
          (m : ℝ) ≤ (((n : ℝ) + (encInstance Φ).length + (encRat ε).length) / (ε : ℝ)) ^ C ∧
          Runs M (inputEncoding Φ ε) (encRat Zhat) m := by
  classical
  obtain ⟨parseIn, hparseP, hparse⟩ := parse_exists
  set cK := 1 + ⌈α⌉₊ + ⌈K⌉₊ + q ^ 2 * ⌈D⌉₊ * cR with hcK
  let Valid := {x : (Σ n : ℕ, Instance n q ℚ) × ℚ // 1 ≤ x.1.1 ∧ x.1.2.active = Finset.univ ∧
    IsPositive x.1.2 ∧ WalkBound x.1.2 x.1.1 K α D ∧ 0 < x.2 ∧ x.2 < 1}
  let ea : Valid → List Sym := fun a => inputEncoding a.1.1.2 a.1.2
  let κ : Valid → ℕ := fun a => cK * sizeParam a.1.1.1 a.1.2
  let out : Valid → List Sym := fun a => encRat (coreZ q cR cP (rawOf a.1.1.2 a.1.2) (2 ^ κ a))
  let kf : List Sym → ℕ := fun w => cK * sizeParam (parseIn w).2.1.length (parseIn w).2.2.2
  let g : List Sym × List Unit → List Sym := fun x => encRat (coreZ q cR cP (parseIn x.1) x.2.length)
  have hk : Poly kf := by
    have h1 : Poly (fun w : List Sym => ((parseIn w).2.1.length, (parseIn w).2.2.2)) :=
      Automatic.Poly.pair (Automatic.Poly.comp Automatic.Poly.list_length (Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd hparseP)))
        (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd hparseP)))
    have h2 := Automatic.Poly.comp poly_sizeParam h1
    exact Automatic.Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Automatic.Poly.nat_mul (Automatic.Poly.pair (Automatic.Poly.const cK) h2)
  have hg : Poly g := by
    have h1 : Poly (fun x : List Sym × List Unit => (parseIn x.1, x.2)) :=
      Automatic.Poly.pair (Automatic.Poly.comp hparseP Automatic.Poly.fst) Automatic.Poly.snd
    exact Automatic.Poly.comp encRat_poly (Automatic.Poly.comp (poly_coreZ q cR cP) h1)
  have hkf : ∀ a, kf (ea a) = κ a := by
    intro a
    simp only [kf, ea, κ, hparse _ a.2.2.1, rawOf, List.length_map, List.length_finRange]
  have hga : ∀ a, g (ea a, List.replicate (2 ^ κ a) ()) = out a := by
    intro a
    simp only [g, ea, out, hparse _ a.2.2.1, List.length_replicate]
  obtain ⟨C0, M, hM⟩ := MSCAlg.sym_fpt_of_poly ea κ out kf hk hkf g hg hga
  refine ⟨C0 * (3 + 5 * cK) + 1, M, by omega, ?_⟩
  intro n hn Φ hact hpos hwalk ε hε0 hε1
  let a : Valid := ⟨(⟨n, Φ⟩, ε), hn, hact, hpos, hwalk, hε0, hε1⟩
  refine ⟨coreZ q cR cP (rawOf Φ ε) (2 ^ κ a),
    C0 * 2 ^ (C0 * κ a) * ((ea a).length + 1) ^ C0, ?_, ?_, hM a⟩
  · exact coreZ_correct q hq cR cP hn Φ hact hpos ε _
      (pad_ok q hq K α D hK hα hD cR hn Φ hwalk ε)
  · exact time_ok C0 cK hn Φ ε hε0 hε1

end MSCAlg.GLUE

end

open MultiSpinCounting.Positive OnlineCRS.Combine in
theorem solution (q : ℕ) (hq : 3 ≤ q) (K α D : ℝ) (hK : 1 ≤ K) (hα : 0 ≤ α)
    (hD : 1 ≤ D) (cR cP : ℕ) :
    ∃ (C : ℕ) (M : BitMachine), 0 < C ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (Φ : Instance n q ℚ),
        Φ.active = Finset.univ → IsPositive Φ → WalkBound Φ n K α D →
        ∀ ε : ℚ, 0 < ε → ε < 1 →
        ∃ (Zhat : ℚ) (m : ℕ),
          (Zhat : ℝ) = zhatMath cR cP ⟨0, by omega⟩ Φ ε ∧
          (m : ℝ) ≤ (((n : ℝ) + (encInstance Φ).length + (encRat ε).length) / (ε : ℝ)) ^ C ∧
          Runs M (inputEncoding Φ ε) (encRat Zhat) m :=
  MSCAlg.GLUE.main q hq K α D hK hα hD cR cP
