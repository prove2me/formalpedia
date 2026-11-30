-- Prove2me | solution 1 for QECDecodingHardness.AllThree.surfaceCodeXYZ_threeDM_answer_decoder
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:33:15.945005+00:00
-- url     : https://prove2.me/submissions/9c6440b0-212c-4df4-b62f-7d40384d3a60

import Definitions.hex_32.hex_fc.Def_PricingWithTips_ThreeDM
import Definitions.hex_93.hex_fc.Def_QECDecodingHardness_AllThree_check_system
import Definitions.hex_55.hex_7f.Def_QECDecodingHardness_AllThree_code_capacity_models
import Definitions.hex_66.hex_a2.Def_QECDecodingHardness_AllThree_search_hardness
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

section S_Solutions_SC_Abs

namespace QECDecodingHardness.AllThree.SC

structure Kd where
  kL : Option ℕ
  kR : Option ℕ
  kB : Option ℕ
  kT : Option ℕ

def kdOf : ℕ → Kd
  | 0 => ⟨some 0, some 0, none, none⟩
  | 1 => ⟨some 1, some 1, none, none⟩
  | 2 => ⟨some 2, some 2, none, none⟩
  | 3 => ⟨some 0, some 0, some 0, none⟩
  | 4 => ⟨some 1, some 1, some 1, none⟩
  | 5 => ⟨some 2, some 2, some 2, none⟩
  | 6 => ⟨none, some 0, none, none⟩
  | 7 => ⟨none, some 1, none, none⟩
  | 8 => ⟨none, some 2, none, none⟩
  | 9 => ⟨some 0, none, none, none⟩
  | 10 => ⟨some 1, none, none, none⟩
  | 11 => ⟨some 2, none, none, none⟩
  | 12 => ⟨some 0, some 0, some 0, some 0⟩
  | 13 => ⟨some 1, some 1, some 1, some 1⟩
  | 14 => ⟨some 2, some 2, some 2, some 2⟩
  | 16 => ⟨some 0, some 0, some 1, some 1⟩
  | 17 => ⟨some 0, some 0, some 2, some 2⟩
  | 18 => ⟨some 1, some 1, some 0, some 0⟩
  | 20 => ⟨some 1, some 1, some 2, some 2⟩
  | 21 => ⟨some 2, some 2, some 0, some 0⟩
  | 22 => ⟨some 2, some 2, some 1, some 1⟩
  | 24 => ⟨none, some 0, none, some 0⟩
  | 25 => ⟨some 0, some 1, none, some 2⟩
  | 26 => ⟨some 1, none, none, some 1⟩
  | _ => ⟨none, none, none, none⟩

/-- semantic relation of each template on (left, right, bottom, top) bits -/
def semB (i : ℕ) (l r b t : Bool) : Bool :=
  if i < 3 then l == r
  else if i < 6 then (b && !l && r) || (!b && l == r)
  else if i < 9 then !r
  else if i < 12 then l
  else if i = 15 ∨ i = 19 ∨ i = 23 then true
  else if i < 24 then (l == r) && (b == t)
  else if i = 24 then r == t
  else if i = 25 then (l == r) && (r == t)
  else if i = 26 then l == t
  else true

def SemCell (i : ℕ) (l r b t : Bool) : Prop :=
  ∃ l' r' b' t', semB i l' r' b' t' = true ∧ ((kdOf i).kL.isSome → l' = l) ∧
    ((kdOf i).kR.isSome → r' = r) ∧ ((kdOf i).kB.isSome → b' = b) ∧ ((kdOf i).kT.isSome → t' = t)

theorem SemCell.congr {i : ℕ} {l r b t l2 r2 b2 t2 : Bool} (h : SemCell i l r b t)
    (hl : (kdOf i).kL.isSome → l = l2) (hr : (kdOf i).kR.isSome → r = r2)
    (hb : (kdOf i).kB.isSome → b = b2) (ht : (kdOf i).kT.isSome → t = t2) :
    SemCell i l2 r2 b2 t2 := by
  obtain ⟨l', r', b', t', hs, h1, h2, h3, h4⟩ := h
  exact ⟨l', r', b', t', hs, fun x => (h1 x).trans (hl x), fun x => (h2 x).trans (hr x),
    fun x => (h3 x).trans (hb x), fun x => (h4 x).trans (ht x)⟩

theorem semCell_of {i : ℕ} {l r b t : Bool} (h : semB i l r b t = true) : SemCell i l r b t :=
  ⟨l, r, b, t, h, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

section GridSec
variable {R C : ℕ} {τ : ℕ → ℕ → ℕ}

structure GridHyp (R C : ℕ) (τ : ℕ → ℕ → ℕ) : Prop where
  cH : ∀ r c, r < R → c + 1 < C → (kdOf (τ r c)).kR = (kdOf (τ r (c + 1))).kL
  cV : ∀ r c, r + 1 < R → c < C → (kdOf (τ r c)).kT = (kdOf (τ (r + 1) c)).kB
  bL : ∀ r < R, (kdOf (τ r 0)).kL = none
  bR : ∀ r < R, (kdOf (τ r (C - 1))).kR = none
  bB : ∀ c < C, (kdOf (τ 0 c)).kB = none
  bT : ∀ c < C, (kdOf (τ (R - 1) c)).kT = none

end GridSec

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Abs

section S_Solutions_SC_Layout

namespace QECDecodingHardness.AllThree.SC

def pcol (p : ℕ) : ℕ := if p = 0 then 0 else if p = 1 then 2 else 1

section L
variable (n N : ℕ) (pres : ℕ → Bool) (X : ℕ → ℕ → ℕ)

def colP (c : ℕ) : Prop := 1 ≤ c ∧ c ≤ 3 * N ∧ pres ((c - 1) / 3) = true

instance (c : ℕ) : Decidable (colP N pres c) := by unfold colP; infer_instance

def Fc (c : ℕ) : ℕ := pcol ((c - 1) % 3)
def rho (c : ℕ) : ℕ := 1 + Fc c * n + X (Fc c) ((c - 1) / 3)
def kap (r : ℕ) : ℕ := (r - 1) / n

def tau (r c : ℕ) : ℕ :=
  if r = 0 then (if colP N pres c then 24 + (c - 1) % 3 else 27)
  else if c = 0 then 6 + kap n r
  else if c = 3 * N + 1 then 9 + kap n r
  else if ¬ colP N pres c then kap n r
  else if r < rho n X c then (if kap n r = Fc c then 12 + kap n r else 15 + 3 * kap n r + Fc c)
  else if r = rho n X c then 3 + kap n r
  else kap n r

end L

theorem kd_row {κ : ℕ} (h : κ < 3) : kdOf κ = ⟨some κ, some κ, none, none⟩ := by
  interval_cases κ <;> rfl
theorem kd_tap {κ : ℕ} (h : κ < 3) : kdOf (3 + κ) = ⟨some κ, some κ, some κ, none⟩ := by
  interval_cases κ <;> rfl
theorem kd_start {κ : ℕ} (h : κ < 3) : kdOf (6 + κ) = ⟨none, some κ, none, none⟩ := by
  interval_cases κ <;> rfl
theorem kd_end {κ : ℕ} (h : κ < 3) : kdOf (9 + κ) = ⟨some κ, none, none, none⟩ := by
  interval_cases κ <;> rfl
theorem kd_same {κ : ℕ} (h : κ < 3) : kdOf (12 + κ) = ⟨some κ, some κ, some κ, some κ⟩ := by
  interval_cases κ <;> rfl
theorem kd_cross {κ F : ℕ} (h : κ < 3) (hF : F < 3) (hne : κ ≠ F) :
    kdOf (15 + 3 * κ + F) = ⟨some κ, some κ, some F, some F⟩ := by
  interval_cases κ <;> interval_cases F <;> first | rfl | omega
theorem kd_split {p : ℕ} (h : p < 3) : kdOf (24 + p) =
    ⟨if p = 0 then none else some (p - 1), if p = 2 then none else some p, none, some (pcol p)⟩ := by
  interval_cases p <;> rfl
theorem kd_empty : kdOf 27 = ⟨none, none, none, none⟩ := rfl

theorem pcol_lt (p : ℕ) : pcol p < 3 := by unfold pcol; split_ifs <;> omega

section L2
variable {n N : ℕ} {pres : ℕ → Bool} {X : ℕ → ℕ → ℕ}

/-- closed formulas for the kinds of the layout -/
def kLf (n N : ℕ) (pres : ℕ → Bool) (r c : ℕ) : Option ℕ :=
  if r = 0 then (if colP N pres c ∧ (c - 1) % 3 ≠ 0 then some ((c - 1) % 3 - 1) else none)
  else if c = 0 then none else some (kap n r)
def kRf (n N : ℕ) (pres : ℕ → Bool) (r c : ℕ) : Option ℕ :=
  if r = 0 then (if colP N pres c ∧ (c - 1) % 3 ≠ 2 then some ((c - 1) % 3) else none)
  else if c = 3 * N + 1 then none else some (kap n r)
def kBf (n N : ℕ) (pres : ℕ → Bool) (X : ℕ → ℕ → ℕ) (r c : ℕ) : Option ℕ :=
  if r = 0 then none
  else if c = 0 ∨ c = 3 * N + 1 ∨ ¬ colP N pres c then none
  else if r ≤ rho n X c then some (Fc c) else none
def kTf (n N : ℕ) (pres : ℕ → Bool) (X : ℕ → ℕ → ℕ) (r c : ℕ) : Option ℕ :=
  if r = 0 then (if colP N pres c then some (Fc c) else none)
  else if c = 0 ∨ c = 3 * N + 1 ∨ ¬ colP N pres c then none
  else if r < rho n X c then some (Fc c) else none

theorem kap_lt (hn : 1 ≤ n) {r : ℕ} (hr : r < 3 * n + 1) : kap n r < 3 := by
  unfold kap
  rw [Nat.div_lt_iff_lt_mul (by omega)]; omega

theorem kap_rho (hn : 1 ≤ n) (hX : ∀ F s, X F s < n) (c : ℕ) : kap n (rho n X c) = Fc c := by
  unfold kap rho
  have := hX (Fc c) ((c - 1) / 3)
  rw [show 1 + Fc c * n + X (Fc c) ((c - 1) / 3) - 1 = X (Fc c) ((c - 1) / 3) + n * Fc c by
    rw [Nat.mul_comm]; omega, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt this, zero_add]

theorem kd_tau (hn : 1 ≤ n) (hX : ∀ F s, X F s < n) {r c : ℕ} (hr : r < 3 * n + 1) (hc : c < 3 * N + 2) :
    kdOf (tau n N pres X r c) = ⟨kLf n N pres r c, kRf n N pres r c, kBf n N pres X r c,
      kTf n N pres X r c⟩ := by
  have hk := kap_lt hn hr
  have hF := pcol_lt ((c - 1) % 3)
  have hkr := kap_rho hn hX c
  unfold tau kLf kRf kBf kTf
  by_cases h0 : r = 0
  · subst h0
    simp only [if_true]
    by_cases hp : colP N pres c
    · have hc1 : 1 ≤ c := hp.1
      have hcN : c ≤ 3 * N := hp.2.1
      rw [if_pos hp, kd_split (Nat.mod_lt _ (by norm_num))]
      simp only [hp, true_and, Fc]
      congr 1 <;> split_ifs <;> first | rfl | omega
    · rw [if_neg hp, kd_empty]; simp [hp]
  · simp only [h0, if_false]
    by_cases hc0 : c = 0
    · subst hc0; rw [if_pos rfl, kd_start hk]; simp
    rw [if_neg hc0]
    by_cases hcE : c = 3 * N + 1
    · rw [if_pos hcE, kd_end hk]; simp [hc0, hcE]
    rw [if_neg hcE]
    by_cases hp : colP N pres c
    · rw [if_neg (not_not.2 hp)]
      simp only [hc0, hcE, hp, not_true, or_false, if_false, if_true]
      by_cases hlt : r < rho n X c
      · rw [if_pos hlt, if_pos hlt, if_pos (le_of_lt hlt)]
        by_cases he : kap n r = Fc c
        · rw [if_pos he, kd_same hk, he]
        · rw [if_neg he, kd_cross hk (by unfold Fc; exact hF) he]
      · rw [if_neg hlt, if_neg hlt]
        by_cases he : r = rho n X c
        · rw [if_pos he, if_pos (le_of_eq he), kd_tap hk]
          subst he; rw [hkr]
        · rw [if_neg he, if_neg (by omega), kd_row hk]
    · rw [if_pos hp, kd_row hk]; simp [hc0, hcE, hp]

theorem gridHyp_tau (hn : 1 ≤ n) (hX : ∀ F s, X F s < n) :
    GridHyp (3 * n + 1) (3 * N + 2) (tau n N pres X) := by
  have hFl : ∀ c, Fc c < 3 := fun c => pcol_lt _
  refine ⟨fun r c hr hc => ?_, fun r c hr hc => ?_, fun r hr => ?_, fun r hr => ?_,
    fun c hc => ?_, fun c hc => ?_⟩
  · rw [kd_tau hn hX hr (by omega), kd_tau hn hX hr hc]
    simp only [kLf, kRf]
    by_cases h0 : r = 0
    · simp only [h0, if_true]
      by_cases hc0 : c = 0
      · subst hc0; simp [colP]
      have e1 : c / 3 = (c - 1) / 3 ∨ c % 3 = 0 := by omega
      by_cases hm : (c - 1) % 3 = 2
      · have : c % 3 = 0 := by omega
        simp [hm, this]
      · have hd : (c + 1 - 1) / 3 = (c - 1) / 3 := by omega
        have hm' : (c + 1 - 1) % 3 ≠ 0 := by omega
        simp only [colP, hd, hm, hm', ne_eq, not_false_eq_true, and_true]
        by_cases hpr : pres ((c - 1) / 3) = true
        · simp only [hpr, and_true]
          by_cases hcN : c ≤ 3 * N
          · rw [if_pos ⟨by omega, hcN⟩, if_pos ⟨by omega, by omega⟩]; congr 1; omega
          · rw [if_neg (by omega), if_neg (by omega)]
        · simp [hpr]
    · simp only [h0, if_false, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      rw [if_neg (by omega)]
  · rw [kd_tau hn hX (by omega) hc, kd_tau hn hX hr hc]
    simp only [kTf, kBf, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
    by_cases h0 : r = 0
    · subst h0
      simp only [if_true]
      by_cases hp : colP N pres c
      · have := hp.2.1; have := hp.1
        rw [if_pos hp, if_neg (by rintro (h | h | h) <;> [omega; omega; exact h hp]), if_pos (by unfold rho; omega)]
      · rw [if_neg hp, if_pos (Or.inr (Or.inr hp))]
    · simp only [h0, if_false]
      split_ifs <;> first | rfl | omega
  · rw [kd_tau hn hX hr (by omega)]
    simp [kLf, colP]
  · rw [kd_tau hn hX hr (by omega)]
    simp only [kRf, Nat.add_sub_cancel]
    split_ifs <;> simp_all [colP]
  · rw [kd_tau hn hX (by omega) hc]
    simp [kBf]
  · rw [kd_tau hn hX (by omega) hc]
    simp only [kTf, Nat.add_sub_cancel]
    have := hX (Fc c) ((c - 1) / 3)
    have := hFl c
    have hle : rho n X c ≤ 3 * n := by
      unfold rho; nlinarith
    split_ifs <;> first | rfl | omega

end L2

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Layout

section S_Solutions_SC_Comb

namespace QECDecodingHardness.AllThree.SC

theorem semB_row {κ : ℕ} (h : κ < 3) (l r b t : Bool) : semB κ l r b t = (l == r) := by
  unfold semB; split_ifs <;> first | rfl | omega
theorem semB_tap {κ : ℕ} (h : κ < 3) (l r b t : Bool) :
    semB (3 + κ) l r b t = ((b && !l && r) || (!b && l == r)) := by
  unfold semB; split_ifs <;> first | rfl | omega
theorem semB_start {κ : ℕ} (h : κ < 3) (l r b t : Bool) : semB (6 + κ) l r b t = !r := by
  unfold semB; split_ifs <;> first | rfl | omega
theorem semB_end {κ : ℕ} (h : κ < 3) (l r b t : Bool) : semB (9 + κ) l r b t = l := by
  unfold semB; split_ifs <;> first | rfl | omega
theorem semB_same {κ : ℕ} (h : κ < 3) (l r b t : Bool) :
    semB (12 + κ) l r b t = ((l == r) && (b == t)) := by
  unfold semB; split_ifs <;> first | rfl | omega
theorem semB_cross {κ F : ℕ} (h : κ < 3) (hF : F < 3) (hne : κ ≠ F) (l r b t : Bool) :
    semB (15 + 3 * κ + F) l r b t = ((l == r) && (b == t)) := by
  unfold semB; split_ifs <;> first | rfl | omega
theorem semB_24 (l r b t : Bool) : semB 24 l r b t = (r == t) := rfl
theorem semB_25 (l r b t : Bool) : semB 25 l r b t = ((l == r) && (r == t)) := rfl
theorem semB_26 (l r b t : Bool) : semB 26 l r b t = (l == t) := rfl
theorem semB_27 (l r b t : Bool) : semB 27 l r b t = true := rfl

theorem pcol_pcol {F : ℕ} (h : F < 3) : pcol (pcol F) = F := by
  interval_cases F <;> rfl

theorem pcol_inj {p q : ℕ} (hp : p < 3) (hq : q < 3) (h : pcol p = pcol q) : p = q := by
  interval_cases p <;> interval_cases q <;> first | rfl | (simp [pcol] at h)

section T
variable {n N : ℕ} {pres : ℕ → Bool} {X : ℕ → ℕ → ℕ}

theorem tau_r0_col {c : ℕ} (h : colP N pres c) : tau n N pres X 0 c = 24 + (c - 1) % 3 := by
  simp [tau, h]
theorem tau_r0_nocol {c : ℕ} (h : ¬ colP N pres c) : tau n N pres X 0 c = 27 := by
  simp [tau, h]
theorem tau_start {r : ℕ} (hr : r ≠ 0) : tau n N pres X r 0 = 6 + kap n r := by
  simp [tau, hr]
theorem tau_end {r : ℕ} (hr : r ≠ 0) : tau n N pres X r (3 * N + 1) = 9 + kap n r := by
  simp [tau, hr]
theorem tau_nocol {r c : ℕ} (hr : r ≠ 0) (hc0 : c ≠ 0) (hcE : c ≠ 3 * N + 1) (h : ¬ colP N pres c) :
    tau n N pres X r c = kap n r := by
  simp [tau, hr, hc0, hcE, h]
theorem colP_ne {c : ℕ} (h : colP N pres c) : c ≠ 0 ∧ c ≠ 3 * N + 1 := by
  obtain ⟨h1, h2, -⟩ := h; omega
theorem tau_lt {r c : ℕ} (hr : r ≠ 0) (h : colP N pres c) (hlt : r < rho n X c) :
    tau n N pres X r c =
      if kap n r = Fc c then 12 + kap n r else 15 + 3 * kap n r + Fc c := by
  have := colP_ne h
  simp [tau, hr, this.1, this.2, h, hlt]
theorem tau_eq {r c : ℕ} (hr : r ≠ 0) (h : colP N pres c) (he : r = rho n X c) :
    tau n N pres X r c = 3 + kap n r := by
  have := colP_ne h
  unfold tau
  rw [if_neg hr, if_neg this.1, if_neg this.2, if_neg (not_not.2 h), if_neg (by omega), if_pos he]
theorem tau_gt {r c : ℕ} (hr : r ≠ 0) (h : colP N pres c) (hgt : rho n X c < r) :
    tau n N pres X r c = kap n r := by
  have := colP_ne h
  simp [tau, hr, this.1, this.2, h, Nat.not_lt.2 (le_of_lt hgt), Nat.ne_of_gt hgt]

/-- `rho` determines family and element -/
theorem rho_inj (hX : ∀ F s, X F s < n) {c : ℕ} {F e : ℕ} (he : e < n)
    (h : rho n X c = 1 + F * n + e) : Fc c = F ∧ X (Fc c) ((c - 1) / 3) = e := by
  unfold rho at h
  have hx := hX (Fc c) ((c - 1) / 3)
  have h1 : Fc c * n + X (Fc c) ((c - 1) / 3) = F * n + e := by omega
  have h2 := congrArg (· / n) h1
  have h3 := congrArg (· % n) h1
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.mul_comm F,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt he] at h2
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.mul_comm F, Nat.mul_add_mod,
    Nat.mod_eq_of_lt he] at h3
  omega

/-- monotone 0→1 sequence with taps -/
theorem seq_tap (m : ℕ) (b : ℕ → Bool) (T : ℕ → Bool) (h0 : b 0 = false) (hm : b m = true)
    (step : ∀ c, 1 ≤ c → c ≤ m →
      (T c = true → b (c - 1) = false ∧ b c = true) ∧ (T c = false → b c = b (c - 1))) :
    (∃ c, 1 ≤ c ∧ c ≤ m ∧ T c = true) ∧
      ∀ c c', 1 ≤ c → c ≤ m → 1 ≤ c' → c' ≤ m → T c = true → T c' = true → c = c' := by
  have mono : ∀ c c', c ≤ c' → c' ≤ m → b c = true → b c' = true := by
    intro c c' hle hm' hb
    induction c', hle using Nat.le_induction with
    | base => exact hb
    | succ k hk ih =>
      have ih' := ih (by omega)
      have := step (k + 1) (by omega) hm'
      cases hT : T (k + 1)
      · rw [this.2 hT]; simpa using ih'
      · exact (this.1 hT).2
  refine ⟨?_, ?_⟩
  · by_contra hno
    push_neg at hno
    have : ∀ c, c ≤ m → b c = false := by
      intro c hc
      induction c with
      | zero => exact h0
      | succ k ih =>
        have := step (k + 1) (by omega) hc
        have hT : T (k + 1) = false := by
          cases h : T (k + 1)
          · rfl
          · exact absurd h (hno (k + 1) (by omega) hc)
        rw [this.2 hT]; simpa using ih (by omega)
    rw [this m le_rfl] at hm; exact absurd hm (by decide)
  · intro c c' h1 h2 h1' h2' hT hT'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hb := (step c h1 h2).1 hT
      have := mono c (c' - 1) (by omega) (by omega) hb.2
      rw [(step c' h1' h2').1 hT' |>.1] at this; exact absurd this (by decide)
    · have hb := (step c' h1' h2').1 hT'
      have := mono c' (c - 1) (by omega) (by omega) hb.2
      rw [(step c h1 h2).1 hT |>.1] at this; exact absurd this (by decide)

end T

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Comb

section S_Solutions_SC_Comb2

namespace QECDecodingHardness.AllThree.SC

section SC
variable {l r b t : Bool}

theorem sc_row {κ : ℕ} (hk : κ < 3) (h : SemCell κ l r b t) : l = r := by
  obtain ⟨l', r', b', t', hs, h1, h2, -, -⟩ := h
  rw [kd_row hk] at h1 h2
  obtain rfl := h1 rfl; obtain rfl := h2 rfl
  rw [semB_row hk] at hs; simpa using hs

theorem sc_tap {κ : ℕ} (hk : κ < 3) (h : SemCell (3 + κ) l r b t) :
    ((b && !l && r) || (!b && l == r)) = true := by
  obtain ⟨l', r', b', t', hs, h1, h2, h3, -⟩ := h
  rw [kd_tap hk] at h1 h2 h3
  obtain rfl := h1 rfl; obtain rfl := h2 rfl; obtain rfl := h3 rfl
  rwa [semB_tap hk] at hs

theorem sc_start {κ : ℕ} (hk : κ < 3) (h : SemCell (6 + κ) l r b t) : r = false := by
  obtain ⟨l', r', b', t', hs, -, h2, -, -⟩ := h
  rw [kd_start hk] at h2
  obtain rfl := h2 rfl
  rw [semB_start hk] at hs; simpa using hs

theorem sc_end {κ : ℕ} (hk : κ < 3) (h : SemCell (9 + κ) l r b t) : l = true := by
  obtain ⟨l', r', b', t', hs, h1, -, -, -⟩ := h
  rw [kd_end hk] at h1
  obtain rfl := h1 rfl
  rwa [semB_end hk] at hs

theorem sc_lt {κ F : ℕ} (hk : κ < 3) (hF : F < 3)
    (h : SemCell (if κ = F then 12 + κ else 15 + 3 * κ + F) l r b t) : l = r ∧ b = t := by
  obtain ⟨l', r', b', t', hs, h1, h2, h3, h4⟩ := h
  split_ifs at h1 h2 h3 h4 hs with he
  · rw [kd_same hk] at h1 h2 h3 h4
    obtain rfl := h1 rfl; obtain rfl := h2 rfl; obtain rfl := h3 rfl; obtain rfl := h4 rfl
    rw [semB_same hk] at hs; simpa using hs
  · rw [kd_cross hk hF he] at h1 h2 h3 h4
    obtain rfl := h1 rfl; obtain rfl := h2 rfl; obtain rfl := h3 rfl; obtain rfl := h4 rfl
    rw [semB_cross hk hF he] at hs; simpa using hs

theorem sc_24 (h : SemCell 24 l r b t) : r = t := by
  obtain ⟨l', r', b', t', hs, -, h2, -, h4⟩ := h
  obtain rfl := h2 rfl; obtain rfl := h4 rfl
  rw [semB_24] at hs; simpa using hs

theorem sc_25 (h : SemCell 25 l r b t) : l = r ∧ r = t := by
  obtain ⟨l', r', b', t', hs, h1, h2, -, h4⟩ := h
  obtain rfl := h1 rfl; obtain rfl := h2 rfl; obtain rfl := h4 rfl
  rw [semB_25] at hs; simpa using hs

theorem sc_26 (h : SemCell 26 l r b t) : l = t := by
  obtain ⟨l', r', b', t', hs, h1, -, -, h4⟩ := h
  obtain rfl := h1 rfl; obtain rfl := h4 rfl
  rw [semB_26] at hs; simpa using hs

end SC

section F
variable {n N : ℕ} {pres : ℕ → Bool} {X : ℕ → ℕ → ℕ}

theorem rho_le (hX : ∀ F s, X F s < n) (c : ℕ) : rho n X c ≤ 3 * n := by
  have := hX (Fc c) ((c - 1) / 3)
  have := pcol_lt ((c - 1) % 3)
  unfold rho Fc at *; nlinarith

theorem colP_slot {s p : ℕ} (hs : s < N) (hp : p < 3) (hpr : pres s = true) :
    colP N pres (3 * s + 1 + p) := by
  refine ⟨by omega, by omega, ?_⟩
  rw [show (3 * s + 1 + p - 1) / 3 = s by omega]; exact hpr

theorem comb_fwd (hn : 1 ≤ n) (hX : ∀ F s, X F s < n) (hb vb : ℕ → ℕ → Bool)
    (H : ∀ r < 3 * n + 1, ∀ c < 3 * N + 2,
      SemCell (tau n N pres X r c) (hb r (c - 1)) (hb r c) (vb (r - 1) c) (vb r c)) :
    (∀ F < 3, ∀ e < n, ∃ s, s < N ∧ pres s = true ∧ vb 0 (3 * s + 1) = true ∧ X F s = e) ∧
    (∀ F < 3, ∀ s s', s < N → pres s = true → vb 0 (3 * s + 1) = true →
      s' < N → pres s' = true → vb 0 (3 * s' + 1) = true → X F s = X F s' → s = s') := by
  -- Fact A
  have hA : ∀ s p, s < N → p < 3 → pres s = true → vb 0 (3 * s + 1 + p) = vb 0 (3 * s + 1) := by
    intro s p hs hp hpr
    have c1 := H 0 (by omega) (3 * s + 1) (by omega)
    rw [tau_r0_col (by simpa using colP_slot (p := 0) hs (by norm_num) hpr),
      show (3 * s + 1 - 1) % 3 = 0 by omega] at c1
    have c2 := H 0 (by omega) (3 * s + 1 + 1) (by omega)
    rw [tau_r0_col (colP_slot hs (by norm_num) hpr), show (3 * s + 1 + 1 - 1) % 3 = 1 by omega,
      show 3 * s + 1 + 1 - 1 = 3 * s + 1 by omega] at c2
    have c3 := H 0 (by omega) (3 * s + 1 + 2) (by omega)
    rw [tau_r0_col (colP_slot hs (by norm_num) hpr), show (3 * s + 1 + 2 - 1) % 3 = 2 by omega,
      show 3 * s + 1 + 2 - 1 = 3 * s + 1 + 1 by omega] at c3
    have e1 := sc_24 c1
    have e2 := sc_25 c2
    have e3 := sc_26 c3
    interval_cases p
    · rfl
    · rw [← e2.2, ← e2.1, e1]
    · rw [← e3, ← e2.1, e1]
  -- Fact B
  have hB : ∀ c, colP N pres c → ∀ r, r < rho n X c → vb r c = vb 0 c := by
    intro c hc r hr
    induction r with
    | zero => rfl
    | succ k ih =>
      have hle := rho_le hX c
      have hcl := hc.2.1
      have := H (k + 1) (by omega) c (by omega)
      rw [tau_lt (by omega) hc hr] at this
      have := sc_lt (kap_lt hn (by omega)) (pcol_lt _) this
      rw [← this.2, Nat.add_sub_cancel]; exact ih (by omega)
  -- Fact C
  have hC : ∀ r, 1 ≤ r → r ≤ 3 * n →
      (∃ c, 1 ≤ c ∧ c ≤ 3 * N ∧ (decide (colP N pres c ∧ rho n X c = r) && vb 0 c) = true) ∧
      ∀ c c', 1 ≤ c → c ≤ 3 * N → 1 ≤ c' → c' ≤ 3 * N →
        (decide (colP N pres c ∧ rho n X c = r) && vb 0 c) = true →
        (decide (colP N pres c' ∧ rho n X c' = r) && vb 0 c') = true → c = c' := by
    intro r hr1 hr2
    have hk := kap_lt hn (show r < 3 * n + 1 by omega)
    apply seq_tap (3 * N) (hb r)
    · have := H r (by omega) 0 (by omega)
      rw [tau_start (by omega)] at this
      exact sc_start hk this
    · have := H r (by omega) (3 * N + 1) (by omega)
      rw [tau_end (by omega)] at this
      exact sc_end hk this
    · intro c hc1 hc2
      have Hc := H r (by omega) c (by omega)
      by_cases hp : colP N pres c
      · rcases lt_trichotomy r (rho n X c) with hlt | heq | hgt
        · rw [tau_lt (by omega) hp hlt] at Hc
          have := (sc_lt hk (pcol_lt _) Hc).1
          have hT : (decide (colP N pres c ∧ rho n X c = r) && vb 0 c) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; rintro ⟨-, h⟩; omega
          beta_reduce
          exact ⟨fun h => absurd (h.symm.trans hT) (by decide), fun _ => this.symm⟩
        · rw [tau_eq (by omega) hp heq] at Hc
          have hb' : vb (r - 1) c = vb 0 c := hB c hp (r - 1) (by omega)
          have := sc_tap hk Hc
          rw [hb'] at this
          beta_reduce
          simp only [hp, heq, and_self, decide_true, Bool.true_and]
          cases hv : vb 0 c <;> cases h1 : hb r (c - 1) <;> cases h2 : hb r c <;>
            simp_all
        · rw [tau_gt (by omega) hp hgt] at Hc
          have := sc_row hk Hc
          have hT : (decide (colP N pres c ∧ rho n X c = r) && vb 0 c) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; rintro ⟨-, h⟩; omega
          beta_reduce
          exact ⟨fun h => absurd (h.symm.trans hT) (by decide), fun _ => this.symm⟩
      · rw [tau_nocol (by omega) (by omega) (by omega) hp] at Hc
        have := sc_row hk Hc
        have hT : (decide (colP N pres c ∧ rho n X c = r) && vb 0 c) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; rintro ⟨h, -⟩; exact hp h
        beta_reduce
        exact ⟨fun h => absurd (h.symm.trans hT) (by decide), fun _ => this.symm⟩
  -- slot columns
  have hcol : ∀ F < 3, ∀ s, s < N → pres s = true →
      colP N pres (3 * s + 1 + pcol F) ∧ (3 * s + 1 + pcol F - 1) / 3 = s ∧ Fc (3 * s + 1 + pcol F) = F := by
    intro F hF s hs hpr
    have hp := pcol_lt F
    refine ⟨colP_slot hs hp hpr, by omega, ?_⟩
    unfold Fc; rw [show (3 * s + 1 + pcol F - 1) % 3 = pcol F by omega, pcol_pcol hF]
  refine ⟨fun F hF e he => ?_, fun F hF s s' hs hps hvs hs' hps' hvs' hX' => ?_⟩
  · obtain ⟨⟨c, hc1, hc2, hT⟩, -⟩ := hC (1 + F * n + e) (by omega) (by nlinarith)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
    obtain ⟨⟨hp, hrho⟩, hv⟩ := hT
    obtain ⟨hFc, hXe⟩ := rho_inj hX he hrho
    refine ⟨(c - 1) / 3, by omega, hp.2.2, ?_, by rw [← hFc]; exact hXe⟩
    have := hA ((c - 1) / 3) ((c - 1) % 3) (by omega) (Nat.mod_lt _ (by norm_num)) hp.2.2
    rw [show 3 * ((c - 1) / 3) + 1 + (c - 1) % 3 = c by omega] at this
    rw [← this]; exact hv
  · have he := hX F s
    obtain ⟨-, huniq⟩ := hC (1 + F * n + X F s) (by omega) (by nlinarith)
    obtain ⟨p1, p2, p3⟩ := hcol F hF s hs hps
    obtain ⟨q1, q2, q3⟩ := hcol F hF s' hs' hps'
    have hp := pcol_lt F
    have := huniq (3 * s + 1 + pcol F) (3 * s' + 1 + pcol F) (by omega) (by omega) (by omega) (by omega)
      (by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨p1, by unfold rho; rw [p2, p3]⟩, ?_⟩
        rw [hA s _ hs hp hps]; exact hvs)
      (by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨q1, by unfold rho; rw [q2, q3, hX']⟩, ?_⟩
        rw [hA s' _ hs' hp hps']; exact hvs')
    omega

def Tp (n N : ℕ) (pres : ℕ → Bool) (X : ℕ → ℕ → ℕ) (Y : ℕ → Bool) (r c : ℕ) : Bool :=
  decide (colP N pres c ∧ rho n X c = r) && Y ((c - 1) / 3)

def hbB (n N : ℕ) (pres : ℕ → Bool) (X : ℕ → ℕ → ℕ) (Y : ℕ → Bool) (r c : ℕ) : Bool :=
  if r = 0 then Y ((c - 1) / 3) else (List.range (c + 1)).any (fun c' => Tp n N pres X Y r c')

theorem hbB_succ (Y : ℕ → Bool) {r c : ℕ} (hr : r ≠ 0) (hc : 1 ≤ c) :
    hbB n N pres X Y r c = (hbB n N pres X Y r (c - 1) || Tp n N pres X Y r c) := by
  unfold hbB
  rw [if_neg hr, if_neg hr, Nat.sub_add_cancel hc, List.range_succ, List.any_append]
  simp

theorem comb_bwd (hn : 1 ≤ n) (hX : ∀ F s, X F s < n) (Y : ℕ → Bool)
    (hY : ∀ s, Y s = true → s < N ∧ pres s = true)
    (cov : ∀ F < 3, ∀ e < n, ∃ s, Y s = true ∧ X F s = e)
    (uniq : ∀ F < 3, ∀ s s', Y s = true → Y s' = true → X F s = X F s' → s = s') :
    ∀ r < 3 * n + 1, ∀ c < 3 * N + 2,
      semB (tau n N pres X r c) (hbB n N pres X Y r (c - 1)) (hbB n N pres X Y r c)
        (Y ((c - 1) / 3)) (Y ((c - 1) / 3)) = true := by
  intro r hr c hc
  have hcol : ∀ F < 3, ∀ s, s < N → pres s = true →
      colP N pres (3 * s + 1 + pcol F) ∧ (3 * s + 1 + pcol F - 1) / 3 = s ∧ Fc (3 * s + 1 + pcol F) = F := by
    intro F hF s hs hpr
    have hp := pcol_lt F
    refine ⟨colP_slot hs hp hpr, by omega, ?_⟩
    unfold Fc; rw [show (3 * s + 1 + pcol F - 1) % 3 = pcol F by omega, pcol_pcol hF]
  by_cases h0 : r = 0
  · subst h0
    by_cases hp : colP N pres c
    · rw [tau_r0_col hp]
      have h1 := hp.1
      unfold hbB; simp only [if_true]
      have hm : (c - 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
      interval_cases hm' : (c - 1) % 3
      · simp [semB_24]
      · rw [semB_25, show (c - 1 - 1) / 3 = (c - 1) / 3 by omega]; simp
      · rw [semB_26, show (c - 1 - 1) / 3 = (c - 1) / 3 by omega]; simp
    · rw [tau_r0_nocol hp]; rfl
  have hk := kap_lt hn hr
  have hTfalse : ∀ c, ¬ (colP N pres c ∧ rho n X c = r) → Tp n N pres X Y r c = false := by
    intro c h; unfold Tp; simp [h]
  by_cases hc0 : c = 0
  · subst hc0
    rw [tau_start h0, semB_start hk]
    unfold hbB; rw [if_neg h0]
    simp only [zero_add, List.range_one, List.any_cons, List.any_nil, Bool.or_false]
    rw [hTfalse 0 (fun h => by have := h.1.1; omega)]; simp
  by_cases hcE : c = 3 * N + 1
  · subst hcE
    rw [tau_end h0, semB_end hk]
    obtain ⟨s, hYs, hXs⟩ := cov (kap n r) hk ((r - 1) % n) (Nat.mod_lt _ (by omega))
    obtain ⟨hs, hps⟩ := hY s hYs
    obtain ⟨p1, p2, p3⟩ := hcol _ hk s hs hps
    unfold hbB; rw [if_neg h0]
    simp only [Nat.add_sub_cancel, List.any_eq_true, List.mem_range]
    refine ⟨3 * s + 1 + pcol (kap n r), by have := pcol_lt (kap n r); omega, ?_⟩
    unfold Tp
    simp only [Bool.and_eq_true, decide_eq_true_iff]
    refine ⟨⟨p1, ?_⟩, by rw [p2]; exact hYs⟩
    unfold rho; rw [p3, p2, hXs]
    unfold kap
    have := Nat.div_add_mod (r - 1) n
    rw [Nat.mul_comm] at this; omega
  have hsucc := hbB_succ (n := n) (N := N) (pres := pres) (X := X) Y h0 (show 1 ≤ c by omega)
  by_cases hp : colP N pres c
  · rcases lt_trichotomy r (rho n X c) with hlt | heq | hgt
    · rw [tau_lt h0 hp hlt, hsucc, hTfalse c (fun h => by omega)]
      split_ifs with he
      · rw [semB_same hk]; simp
      · rw [semB_cross (F := Fc c) hk (pcol_lt _) he]; simp
    · rw [tau_eq h0 hp heq, semB_tap hk, hsucc]
      unfold Tp
      simp only [hp, heq.symm, and_self, decide_true, Bool.true_and]
      cases hYc : Y ((c - 1) / 3)
      · simp
      · -- no earlier tap in this row
        have hl : hbB n N pres X Y r (c - 1) = false := by
          unfold hbB; rw [if_neg h0]
          simp only [List.any_eq_false, List.mem_range, Bool.not_eq_true]
          intro c' hc'
          by_contra hT'
          have hT : Tp n N pres X Y r c' = true := by simpa using hT'
          unfold Tp at hT
          simp only [Bool.and_eq_true, decide_eq_true_iff] at hT
          obtain ⟨⟨hp', hr'⟩, hY'⟩ := hT
          obtain ⟨hF', hX'⟩ := rho_inj (c := c') hX (F := Fc c) (e := X (Fc c) ((c - 1) / 3))
            (hX _ _) (by rw [hr', heq]; rfl)
          have hss := uniq (Fc c) (pcol_lt _) _ _ hY' hYc (by rw [hF'] at hX'; exact hX')
          have hpp := pcol_inj (Nat.mod_lt (c' - 1) (by norm_num)) (Nat.mod_lt (c - 1) (by norm_num)) hF'
          have := hp'.1
          omega
        rw [hl]; simp
    · rw [tau_gt h0 hp hgt, semB_row hk, hsucc, hTfalse c (fun h => by omega)]; simp
  · rw [tau_nocol h0 hc0 hcE hp, semB_row hk, hsucc, hTfalse c (fun h => hp h.1)]; simp

end F

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Comb2

section S_Solutions_SC_Inst3

namespace QECDecodingHardness.AllThree.SC

open Finset PricingWithTips

inductive Fam | A | B | C
  deriving DecidableEq

abbrev Slot := ℕ × ℕ × ℕ × ℕ

def elem : Fam → Slot → ℕ
  | .A, p => p.2.1
  | .B, p => p.2.2.1
  | .C, p => p.2.2.2

structure ExactCover (n : ℕ) (P U : Finset Slot) : Prop where
  sub : U ⊆ P
  cov : ∀ F, ∀ e < n, ∃ p ∈ U, elem F p = e
  uniq : ∀ F, ∀ p ∈ U, ∀ p' ∈ U, elem F p = elem F p' → p = p'

def slotIdx (n a s d : ℕ) : ℕ := a * n ^ 2 + s * n + d

theorem slotIdx_digits (n a s d : ℕ) (hs : s < n) (hd : d < n) :
    slotIdx n a s d % n = d ∧ slotIdx n a s d / n % n = s ∧ slotIdx n a s d / n / n = a := by
  have hn : 0 < n := by omega
  have e1 : slotIdx n a s d = d + n * (s + n * a) := by simp only [slotIdx]; ring
  have h1 : slotIdx n a s d % n = d := by
    rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
  have h2 : slotIdx n a s d / n = s + n * a := by
    rw [e1, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hd, zero_add]
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  · rw [h2, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hs, zero_add]

theorem slotIdx_lt (n a s d : ℕ) (ha : a < n) (hs : s < n) (hd : d < n) :
    slotIdx n a s d < n ^ 3 := by
  have e1 : slotIdx n a s d = (a * n + s) * n + d := by simp only [slotIdx]; ring
  have h1 : a * n + s + 1 ≤ n * n := by nlinarith
  have h2 : (a * n + s) * n + d + 1 ≤ n * n * n := by nlinarith
  rw [e1]; nlinarith

def slotsOf (I : ThreeDMInstance) : Finset Slot :=
  (univ.filter (fun t : Fin I.1 × Fin I.1 × Fin I.1 => I.2 t.1 t.2.1 t.2.2 = true)).image
    (fun t => (slotIdx I.1 t.1 t.2.1 t.2.2, t.1.val, t.2.1.val, t.2.2.val))

theorem mem_slotsOf (I : ThreeDMInstance) (p : Slot) :
    p ∈ slotsOf I ↔ ∃ (a s d : Fin I.1), I.2 a s d = true ∧
      p = (slotIdx I.1 a s d, a.val, s.val, d.val) := by
  simp only [slotsOf, mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, s, d, h, rfl⟩; exact ⟨a, s, d, h, rfl⟩
  · rintro ⟨a, s, d, h, rfl⟩; exact ⟨a, s, d, h, rfl⟩

theorem ec_iff_3dm (I : ThreeDMInstance) :
    (∃ U, ExactCover I.1 (slotsOf I) U) ↔ ThreeDMYes I := by
  classical
  obtain ⟨n, E⟩ := I
  simp only [ThreeDMYes, HasPerfect3DMatching]
  constructor
  · rintro ⟨U, EC⟩
    -- the unique slot of each buyer
    have hA : ∀ b : Fin n, ∃ p ∈ U, elem .A p = b := fun b => EC.cov .A b b.2
    choose pA hpA hpAe using hA
    have hbnd : ∀ b, (pA b).2.2.1 < n ∧ (pA b).2.2.2 < n := by
      intro b
      obtain ⟨a, s, d, -, h⟩ := (mem_slotsOf ⟨n, E⟩ _).1 (EC.sub (hpA b))
      rw [h]; exact ⟨s.2, d.2⟩
    refine ⟨⟨fun b => some (⟨(pA b).2.2.1, (hbnd b).1⟩, ⟨(pA b).2.2.2, (hbnd b).2⟩), ?_, ?_⟩, ?_, ?_⟩
    · intro b₁ b₂ s d₁ d₂ h₁ h₂
      simp only [Option.some.injEq, Prod.mk.injEq] at h₁ h₂
      have : pA b₁ = pA b₂ := EC.uniq .B _ (hpA b₁) _ (hpA b₂)
        (by simp only [elem]; have := congrArg Fin.val h₁.1; have := congrArg Fin.val h₂.1; simp_all)
      ext; rw [← hpAe b₁, ← hpAe b₂, this]
    · intro b₁ b₂ s₁ s₂ d h₁ h₂
      simp only [Option.some.injEq, Prod.mk.injEq] at h₁ h₂
      have : pA b₁ = pA b₂ := EC.uniq .C _ (hpA b₁) _ (hpA b₂)
        (by simp only [elem]; have := congrArg Fin.val h₁.2; have := congrArg Fin.val h₂.2; simp_all)
      ext; rw [← hpAe b₁, ← hpAe b₂, this]
    · intro b; exact ⟨_, _, rfl⟩
    · intro b s d h
      simp only [Allocation.Trades, Option.some.injEq, Prod.mk.injEq] at h
      have hs := congrArg Fin.val h.1
      have hd := congrArg Fin.val h.2
      simp only at hs hd
      obtain ⟨a', s', d', he, hp⟩ := (mem_slotsOf ⟨n, E⟩ _).1 (EC.sub (hpA b))
      have hb := hpAe b
      have c1 := congrArg (fun p : Slot => p.2.1) hp
      have c2 := congrArg (fun p : Slot => p.2.2.1) hp
      have c3 := congrArg (fun p : Slot => p.2.2.2) hp
      simp only [elem] at hb c1 c2 c3
      have e1 : a' = b := Fin.ext (by omega)
      have e2 : s' = s := Fin.ext (by omega)
      have e3 : d' = d := Fin.ext (by omega)
      subst e1 e2 e3; exact he
  · rintro ⟨A, hperf, hedge⟩
    choose sOf dOf hsd using hperf
    let U : Finset Slot := univ.image (fun b : Fin n =>
      (slotIdx n b (sOf b) (dOf b), b.val, (sOf b).val, (dOf b).val))
    have hsinj : Function.Injective sOf := by
      intro b₁ b₂ h
      exact A.store_unique (hsd b₁) (h ▸ hsd b₂)
    have hdinj : Function.Injective dOf := by
      intro b₁ b₂ h
      exact A.courier_unique (hsd b₁) (h ▸ hsd b₂)
    have hssurj := (Finite.injective_iff_surjective.1 hsinj)
    have hdsurj := (Finite.injective_iff_surjective.1 hdinj)
    refine ⟨U, ⟨?_, ?_, ?_⟩⟩
    · intro p hp
      obtain ⟨b, -, rfl⟩ := mem_image.1 hp
      exact (mem_slotsOf ⟨n, E⟩ _).2 ⟨b, sOf b, dOf b, hedge _ _ _ (hsd b), rfl⟩
    · intro F e he
      cases F
      · exact ⟨_, mem_image.2 ⟨⟨e, he⟩, mem_univ _, rfl⟩, rfl⟩
      · obtain ⟨b, hb⟩ := hssurj ⟨e, he⟩
        exact ⟨_, mem_image.2 ⟨b, mem_univ _, rfl⟩, by simp [elem, hb]⟩
      · obtain ⟨b, hb⟩ := hdsurj ⟨e, he⟩
        exact ⟨_, mem_image.2 ⟨b, mem_univ _, rfl⟩, by simp [elem, hb]⟩
    · intro F p hp p' hp' h
      obtain ⟨b, -, rfl⟩ := mem_image.1 hp
      obtain ⟨b', -, rfl⟩ := mem_image.1 hp'
      have : b = b' := by
        cases F
        · exact Fin.ext h
        · exact hsinj (Fin.ext h)
        · exact hdinj (Fin.ext h)
      rw [this]

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Inst3

section S_Solutions_SC_Chk

namespace QECDecodingHardness.AllThree.SC

/-! Key space: a cell-local D-coordinate point `(x,y)` (0 ≤ x,y < 128) is encoded as `x*128 + y`. -/

def ALL : ℕ := 2 ^ 16384 - 1

/-- the 8 neighbour keys at offsets (±2,0),(0,±2),(±1,±1) -/
def nbN (d : ℕ) : ℕ → ℕ
  | 0 => d + 256 | 1 => d + 2 | 2 => d - 256 | 3 => d - 2
  | 4 => d + 129 | 5 => d + 127 | 6 => d - 127 | _ => d - 129

def nb (d : ℕ) (o : Fin 8) : ℕ := nbN d o.val

theorem nbN_0 (d : ℕ) : nbN d 0 = d + 256 := rfl
theorem nbN_1 (d : ℕ) : nbN d 1 = d + 2 := rfl
theorem nbN_2 (d : ℕ) : nbN d 2 = d - 256 := rfl
theorem nbN_3 (d : ℕ) : nbN d 3 = d - 2 := rfl
theorem nbN_4 (d : ℕ) : nbN d 4 = d + 129 := rfl
theorem nbN_5 (d : ℕ) : nbN d 5 = d + 127 := rfl
theorem nbN_6 (d : ℕ) : nbN d 6 = d - 127 := rfl
theorem nbN_7 (d : ℕ) : nbN d 7 = d - 129 := rfl


def nbs (d : ℕ) : List ℕ := [d + 256, d + 2, d - 256, d - 2, d + 129, d + 127, d - 127, d - 129]

/-- flip sets of the 8 options: direction `o/2`, diag (`o` even) or Y (`o` odd) -/
def flN (d : ℕ) : ℕ → List ℕ
  | 0 => [d + 256] | 1 => [d + 256, d + 129, d + 127]
  | 2 => [d + 2] | 3 => [d + 2, d + 129, d - 127]
  | 4 => [d - 256] | 5 => [d - 256, d - 129, d - 127]
  | 6 => [d - 2] | _ => [d - 2, d + 127, d - 129]

def fl (d : ℕ) (o : Fin 8) : List ℕ := flN d o.val

theorem flN_0 (d : ℕ) : flN d 0 = [d + 256] := rfl
theorem flN_1 (d : ℕ) : flN d 1 = [d + 256, d + 129, d + 127] := rfl
theorem flN_2 (d : ℕ) : flN d 2 = [d + 2] := rfl
theorem flN_3 (d : ℕ) : flN d 3 = [d + 2, d + 129, d - 127] := rfl
theorem flN_4 (d : ℕ) : flN d 4 = [d - 256] := rfl
theorem flN_5 (d : ℕ) : flN d 5 = [d - 256, d - 129, d - 127] := rfl
theorem flN_6 (d : ℕ) : flN d 6 = [d - 2] := rfl
theorem flN_7 (d : ℕ) : flN d 7 = [d - 2, d + 127, d - 129] := rfl

def pmask : List ℕ → ℕ
  | [] => 0
  | u :: l => 2 ^ u ||| pmask l

def mk (d : ℕ) (o : Fin 8) : ℕ := pmask (fl d o)

def masks8 (d : ℕ) : List ℕ := [mk d 0, mk d 1, mk d 2, mk d 3, mk d 4, mk d 5, mk d 6, mk d 7]

def inEK (u d : ℕ) (o : Fin 8) : Bool := (fl d o).contains u

def cntK (ds : List ℕ) (ch : ℕ → Fin 8) (u : ℕ) : ℕ := ds.countP (fun d => inEK u d (ch d))

def LOK (ds ports : List ℕ) (ch : ℕ → Fin 8) (s : ℕ → Bool) : Prop :=
  ∀ u, (cntK ds ch u % 2 == 1) = (ports.contains u && s u)

structure Tm where
  defs : List ℕ
  ports : List ℕ
  ach : List (List Bool)

def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => a ||| orL l

def futOf : List ℕ → ℕ
  | [] => 0
  | d :: ds => orL (masks8 d) ||| futOf ds

def tab (PM : ℕ) : List ℕ → List (List ℕ × ℕ)
  | [] => []
  | d :: ds => (masks8 d, (futOf ds ||| PM) ^^^ ALL) :: tab PM ds

def dfs : List (List ℕ × ℕ) → ℕ → List ℕ
  | [], m => [m]
  | (os, p) :: rest, m =>
      os.flatMap (fun o => match (m ^^^ o) &&& p == 0 with
        | true => dfs rest (m ^^^ o)
        | false => [])

/-! ### de-duplicating breadth-first version -/

def mergeF : ℕ → List ℕ → List ℕ → List ℕ
  | 0, a, b => a ++ b
  | _ + 1, [], b => b
  | _ + 1, a, [] => a
  | f + 1, x :: a, y :: b =>
      if Nat.blt x y then x :: mergeF f a (y :: b)
      else if Nat.beq x y then x :: mergeF f a b
      else y :: mergeF f (x :: a) b

def mergePairs (f : ℕ) : List (List ℕ) → List (List ℕ)
  | a :: b :: rest => mergeF f a b :: mergePairs f rest
  | l => l

def mergeAll (f : ℕ) : ℕ → List (List ℕ) → List ℕ
  | 0, l => l.flatten
  | _ + 1, [] => []
  | _ + 1, [a] => a
  | r + 1, l => mergeAll f r (mergePairs f l)

def dedupS (l : List ℕ) : List ℕ := mergeAll (2 * l.length + 2) 40 (l.map (fun x => [x]))

def stepS (os : List ℕ) (p : ℕ) (S : List ℕ) : List ℕ :=
  dedupS (S.flatMap (fun m => os.filterMap (fun o => if (m ^^^ o) &&& p == 0 then some (m ^^^ o) else none)))

def dpRun : List (List ℕ × ℕ) → List ℕ → List ℕ
  | [], S => S
  | (os, p) :: rest, S => dpRun rest (stepS os p S)

def eqBL : List Bool → List Bool → Bool
  | [], [] => true
  | a :: l, b :: l' => (a == b) && eqBL l l'
  | _, _ => false

def memBL (a : List Bool) : List (List Bool) → Bool
  | [] => false
  | b :: l => eqBL a b || memBL a l

def ndAux : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, m => !(m.testBit d) && ndAux ds (m ||| 2 ^ d)

def validB (d : ℕ) : Bool :=
  Nat.ble 2 (d / 128) && Nat.ble (d / 128) 125 && Nat.ble 2 (d % 128) && Nat.ble (d % 128) 125

def achOf (T : Tm) : List (List Bool) :=
  ((dpRun (tab (pmask T.ports) T.defs) [0]).filter
    (fun m => m &&& (ALL ^^^ pmask T.ports) == 0)).map (fun m => T.ports.map (fun u => m.testBit u))

def checkT (T : Tm) : Bool :=
  T.defs.all validB && T.ports.all (fun u => Nat.blt u 16384) && ndAux T.defs 0 &&
  (let A := achOf T; A.all (fun a => memBL a T.ach) && T.ach.all (fun a => memBL a A))

/-! ### membership lemmas for the de-duplicating version -/

theorem mem_mergeF : ∀ (f : ℕ) (a b : List ℕ) (x : ℕ), x ∈ mergeF f a b ↔ x ∈ a ∨ x ∈ b
  | 0, a, b, x => by simp [mergeF]
  | _ + 1, [], b, x => by simp [mergeF]
  | _ + 1, _ :: _, [], x => by simp [mergeF]
  | f + 1, y :: a, z :: b, x => by
    unfold mergeF
    split_ifs with h1 h2
    · simp only [List.mem_cons, mem_mergeF f a (z :: b) x]; tauto
    · have : y = z := Nat.eq_of_beq_eq_true h2
      subst this
      simp only [List.mem_cons, mem_mergeF f a b x]; tauto
    · simp only [List.mem_cons, mem_mergeF f (y :: a) b x]; tauto

theorem mem_mergePairs (f : ℕ) : ∀ (l : List (List ℕ)) (x : ℕ),
    (∃ a ∈ mergePairs f l, x ∈ a) ↔ ∃ a ∈ l, x ∈ a
  | a :: b :: rest, x => by
    simp only [mergePairs, List.mem_cons, exists_eq_or_imp, mem_mergeF, mem_mergePairs f rest x]
    tauto
  | [], x => by simp [mergePairs]
  | [a], x => by simp [mergePairs]

theorem mem_mergeAll (f : ℕ) : ∀ (r : ℕ) (l : List (List ℕ)) (x : ℕ),
    x ∈ mergeAll f r l ↔ ∃ a ∈ l, x ∈ a
  | 0, l, x => by simp [mergeAll]
  | _ + 1, [], x => by simp [mergeAll]
  | _ + 1, [a], x => by simp [mergeAll]
  | r + 1, a :: b :: rest, x => by
    show x ∈ mergeAll f r (mergePairs f (a :: b :: rest)) ↔ _
    rw [mem_mergeAll f r, mem_mergePairs]

theorem mem_dedupS (l : List ℕ) (x : ℕ) : x ∈ dedupS l ↔ x ∈ l := by
  unfold dedupS
  rw [mem_mergeAll]
  simp

theorem mem_dfs_cons (os : List ℕ) (p : ℕ) (rest : List (List ℕ × ℕ)) (m x : ℕ) :
    x ∈ dfs ((os, p) :: rest) m ↔ ∃ o ∈ os, (m ^^^ o) &&& p = 0 ∧ x ∈ dfs rest (m ^^^ o) := by
  simp only [dfs, List.mem_flatMap]
  constructor
  · rintro ⟨o, ho, h⟩
    split at h
    · rename_i hb
      exact ⟨o, ho, by simpa using hb, h⟩
    · simp at h
  · rintro ⟨o, ho, h1, h2⟩
    refine ⟨o, ho, ?_⟩
    split
    · exact h2
    · rename_i hb; simp [h1] at hb

theorem mem_dpRun : ∀ (tb : List (List ℕ × ℕ)) (S : List ℕ) (x : ℕ),
    x ∈ dpRun tb S ↔ ∃ m ∈ S, x ∈ dfs tb m
  | [], S, x => by simp [dpRun, dfs]
  | (os, p) :: rest, S, x => by
    rw [dpRun, mem_dpRun rest]
    simp only [stepS, mem_dedupS, List.mem_flatMap, List.mem_filterMap, mem_dfs_cons]
    constructor
    · rintro ⟨m', ⟨m, hm, o, ho, h⟩, hx⟩
      split at h
      · rename_i hb
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨m, hm, o, ho, by simpa using hb, hx⟩
      · simp at h
    · rintro ⟨m, hm, o, ho, h1, hx⟩
      exact ⟨m ^^^ o, ⟨m, hm, o, ho, by simp [h1]⟩, hx⟩

/-! ### Bit lemmas -/

theorem beq_eq_decide' (a b : ℕ) : (a == b) = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp

set_option exponentiation.threshold 20000 in
theorem testBit_ALL (i : ℕ) : ALL.testBit i = decide (i < 16384) := by
  rw [ALL]; exact Nat.testBit_two_pow_sub_one 16384 i

theorem testBit_pmask (l : List ℕ) (u : ℕ) : (pmask l).testBit u = l.contains u := by
  induction l with
  | nil => simp [pmask]
  | cons a l ih =>
    simp only [pmask, Nat.testBit_or, Nat.testBit_two_pow, ih, List.contains_cons, beq_eq_decide']
    by_cases h : u = a
    · subst h; simp
    · have h' : ¬ a = u := fun e => h e.symm
      simp [h, h']

def Valid (d : ℕ) : Prop := 2 ≤ d / 128 ∧ d / 128 ≤ 125 ∧ 2 ≤ d % 128 ∧ d % 128 ≤ 125

theorem validB_iff (d : ℕ) : validB d = true ↔ Valid d := by
  simp [validB, Valid, Nat.ble_eq, and_assoc]

theorem fl_sub_nbs (d : ℕ) (o : Fin 8) (u : ℕ) (h : u ∈ fl d o) : u ∈ nbs d := by
  obtain ⟨o, ho⟩ := o
  simp only [fl] at h
  simp only [nbs, List.mem_cons, List.not_mem_nil, or_false]
  interval_cases o <;> simp only [flN_0, flN_1, flN_2, flN_3, flN_4, flN_5, flN_6, flN_7, List.mem_cons, List.not_mem_nil, or_false] at h <;> omega

theorem mem_nbs (d k : ℕ) : k ∈ nbs d ↔ ∃ o, k = nb d o := by
  constructor
  · intro h
    simp only [nbs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩, ⟨5, h⟩, ⟨6, h⟩, ⟨7, h⟩]
  · rintro ⟨⟨o, ho⟩, rfl⟩
    simp only [nb, nbs, List.mem_cons, List.not_mem_nil, or_false]
    interval_cases o <;> simp [nbN_0, nbN_1, nbN_2, nbN_3, nbN_4, nbN_5, nbN_6, nbN_7]

theorem fl_sub {d : ℕ} (o : Fin 8) (u : ℕ) (h : u ∈ fl d o) : ∃ o', u = nb d o' :=
  (mem_nbs d u).1 (fl_sub_nbs d o u h)

theorem nb_lt {d : ℕ} (hd : Valid d) (o : Fin 8) : nb d o < 16384 := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  have := Nat.div_add_mod d 128
  obtain ⟨o, ho⟩ := o
  simp only [nb]
  interval_cases o <;> simp only [nbN_0, nbN_1, nbN_2, nbN_3, nbN_4, nbN_5, nbN_6, nbN_7] <;> omega

theorem testBit_mk (d u : ℕ) (o : Fin 8) : (mk d o).testBit u = inEK u d o := by
  simp only [mk, inEK, testBit_pmask]

theorem masks8_eq (d : ℕ) : masks8 d = [mk d 0, mk d 1, mk d 2, mk d 3, mk d 4, mk d 5, mk d 6, mk d 7] :=
  rfl

theorem mem_masks8 (d m : ℕ) : m ∈ masks8 d ↔ ∃ o, m = mk d o := by
  rw [masks8_eq]
  constructor
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩, ⟨5, h⟩, ⟨6, h⟩, ⟨7, h⟩]
  · rintro ⟨o, rfl⟩
    fin_cases o <;> simp

theorem testBit_orL (l : List ℕ) (i : ℕ) : (orL l).testBit i = l.any (fun m => m.testBit i) := by
  induction l with
  | nil => simp [orL]
  | cons a l ih => simp [orL, Nat.testBit_or, ih]

def xorL : List ℕ → ℕ
  | [] => 0
  | a :: l => a ^^^ xorL l

def Fch (ds : List ℕ) (ch : ℕ → Fin 8) : ℕ := xorL (ds.map (fun d => mk d (ch d)))

theorem parity_succ (c : ℕ) : ((c + 1) % 2 == 1) = !(c % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h, Nat.add_mod]

theorem testBit_Fch (ds : List ℕ) (ch : ℕ → Fin 8) (u : ℕ) :
    (Fch ds ch).testBit u = (cntK ds ch u % 2 == 1) := by
  induction ds with
  | nil => simp [Fch, xorL, cntK]
  | cons d ds ih =>
    simp only [Fch, List.map_cons, xorL] at ih ⊢
    rw [Nat.testBit_xor, ih, testBit_mk]
    simp only [cntK, List.countP_cons]
    cases inEK u d (ch d)
    · simp
    · simp only [if_true, Bool.true_xor, parity_succ]

theorem testBit_orL_masks8 (d i : ℕ) :
    (orL (masks8 d)).testBit i = true ↔ ∃ o, (mk d o).testBit i = true := by
  rw [testBit_orL, List.any_eq_true]
  constructor
  · rintro ⟨m, hm, h⟩
    obtain ⟨o, rfl⟩ := (mem_masks8 d m).1 hm
    exact ⟨o, h⟩
  · rintro ⟨o, h⟩
    exact ⟨_, (mem_masks8 d _).2 ⟨o, rfl⟩, h⟩

theorem testBit_futOf (ds : List ℕ) (i : ℕ) :
    (futOf ds).testBit i = true ↔ ∃ d ∈ ds, ∃ o, (mk d o).testBit i = true := by
  induction ds with
  | nil => simp [futOf]
  | cons d ds ih =>
    simp only [futOf, Nat.testBit_or, Bool.or_eq_true, ih, testBit_orL_masks8,
      List.mem_cons, exists_eq_or_imp]

theorem Fch_sub_fut (ds : List ℕ) (ch : ℕ → Fin 8) (i : ℕ) (h : (Fch ds ch).testBit i = true) :
    (futOf ds).testBit i = true := by
  induction ds with
  | nil => simp [Fch, xorL] at h
  | cons d ds ih =>
    simp only [Fch, List.map_cons, xorL, Nat.testBit_xor] at h
    rw [testBit_futOf]
    rcases Bool.eq_false_or_eq_true ((mk d (ch d)).testBit i) with h1 | h1
    · exact ⟨d, List.mem_cons_self, ch d, h1⟩
    · rw [h1, Bool.false_xor] at h
      obtain ⟨d', hd', o, ho⟩ := (testBit_futOf ds i).1 (ih h)
      exact ⟨d', List.mem_cons_of_mem _ hd', o, ho⟩

def Low (n : ℕ) : Prop := ∀ i, n.testBit i = true → i < 16384

theorem low_mk {d : ℕ} (hd : Valid d) (o : Fin 8) : Low (mk d o) := by
  intro i h
  rw [testBit_mk, inEK, List.contains_iff_mem] at h
  obtain ⟨o', rfl⟩ := fl_sub o i h
  exact nb_lt hd o'

theorem low_futOf {ds : List ℕ} (hd : ∀ d ∈ ds, Valid d) : Low (futOf ds) := by
  intro i h
  obtain ⟨d, hdm, o, ho⟩ := (testBit_futOf ds i).1 h
  exact low_mk (hd d hdm) o i ho

theorem low_Fch {ds : List ℕ} (hd : ∀ d ∈ ds, Valid d) (ch : ℕ → Fin 8) : Low (Fch ds ch) :=
  fun i h => low_futOf hd i (Fch_sub_fut ds ch i h)

theorem Fch_cons (d : ℕ) (ds : List ℕ) (ch : ℕ → Fin 8) :
    Fch (d :: ds) ch = mk d (ch d) ^^^ Fch ds ch := rfl

theorem Fch_congr (ds : List ℕ) (ch ch' : ℕ → Fin 8) (h : ∀ d ∈ ds, ch d = ch' d) :
    Fch ds ch = Fch ds ch' := by
  unfold Fch; rw [List.map_congr_left (fun d hd => by rw [h d hd])]

theorem dfs_spec (PM : ℕ) (hPM : Low PM) : ∀ (ds : List ℕ), ds.Nodup → (∀ d ∈ ds, Valid d) →
    ∀ m x : ℕ, (x ∈ dfs (tab PM ds) m ∧ x &&& (ALL ^^^ PM) = 0) ↔
      ((∃ ch, x = m ^^^ Fch ds ch) ∧ x &&& (ALL ^^^ PM) = 0) := by
  intro ds
  induction ds with
  | nil =>
    intro _ _ m x
    simp only [tab, dfs, List.mem_singleton, Fch, List.map_nil, xorL, Nat.xor_zero]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨fun _ => 0, h1⟩, h2⟩
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
  | cons d ds ih =>
    intro hnd hval m x
    have hd : d ∉ ds := (List.nodup_cons.1 hnd).1
    have hnd' := (List.nodup_cons.1 hnd).2
    have hval' : ∀ d' ∈ ds, Valid d' := fun d' h => hval d' (List.mem_cons_of_mem _ h)
    simp only [tab, mem_dfs_cons]
    constructor
    · rintro ⟨⟨o, ho, -, hx⟩, hN⟩
      obtain ⟨⟨ch', hx'⟩, -⟩ := (ih hnd' hval' (m ^^^ o) x).1 ⟨hx, hN⟩
      obtain ⟨j, rfl⟩ := (mem_masks8 d o).1 ho
      refine ⟨⟨Function.update ch' d j, ?_⟩, hN⟩
      rw [Fch_cons, Function.update_self,
        Fch_congr ds _ ch' (fun d' hd' => Function.update_of_ne (by rintro rfl; exact hd hd') _ _), hx',
        Nat.xor_assoc]
    · rintro ⟨⟨ch, hx⟩, hN⟩
      refine ⟨⟨mk d (ch d), (mem_masks8 d _).2 ⟨ch d, rfl⟩, ?_, ?_⟩, hN⟩
      · apply Nat.eq_of_testBit_eq
        intro i
        have hxi := congrArg (fun n => n.testBit i) hx
        have hNi := congrArg (fun n => n.testBit i) hN
        simp only [Nat.testBit_and, Nat.testBit_xor, Fch_cons, Nat.zero_testBit] at hxi hNi ⊢
        simp only [Nat.testBit_or, testBit_ALL]
        have hF := Fch_sub_fut ds ch i
        have hfl := low_futOf hval' i
        have hpl := hPM i
        rw [testBit_ALL] at hNi
        cases hfut : (futOf ds).testBit i <;> cases hpm : PM.testBit i <;>
          cases hF' : (Fch ds ch).testBit i <;> simp_all
      · exact ((ih hnd' hval' (m ^^^ mk d (ch d)) x).2
          ⟨⟨ch, by rw [hx, Fch_cons, Nat.xor_assoc]⟩, hN⟩).1

theorem eqBL_iff (a b : List Bool) : eqBL a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [eqBL]
  | cons x a ih => cases b <;> simp [eqBL, ih]

theorem memBL_iff (a : List Bool) (L : List (List Bool)) : memBL a L = true ↔ a ∈ L := by
  induction L with
  | nil => simp [memBL]
  | cons b L ih => simp [memBL, eqBL_iff, ih]

theorem ndAux_spec : ∀ (ds : List ℕ) (m : ℕ), ndAux ds m = true →
    ds.Nodup ∧ ∀ d ∈ ds, m.testBit d = false := by
  intro ds
  induction ds with
  | nil => simp
  | cons d ds ih =>
    intro m h
    simp only [ndAux, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := ih _ h.2
    have hd : ∀ d' ∈ ds, d' ≠ d := by
      intro d' hd' e
      have := h2 d' hd'
      rw [Nat.testBit_or, e, Nat.testBit_two_pow_self, Bool.or_true] at this
      exact absurd this (by decide)
    refine ⟨List.nodup_cons.2 ⟨fun hm => hd d hm rfl, h1⟩, ?_⟩
    intro d' hd'
    rcases List.mem_cons.1 hd' with rfl | hd'
    · exact h.1
    · have := h2 d' hd'
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
      exact this.1

theorem lok_iff (ds ports : List ℕ) (ch : ℕ → Fin 8) (s : ℕ → Bool) (hF : Low (Fch ds ch))
    (hp : ∀ u ∈ ports, u < 16384) :
    LOK ds ports ch s ↔ (Fch ds ch &&& (ALL ^^^ pmask ports) = 0 ∧
      ports.map (fun u => (Fch ds ch).testBit u) = ports.map s) := by
  constructor
  · intro h
    refine ⟨?_, List.map_congr_left (fun u hu => ?_)⟩
    · apply Nat.eq_of_testBit_eq
      intro i
      have hi := h i
      rw [← testBit_Fch] at hi
      simp only [Nat.testBit_and, Nat.testBit_xor, testBit_ALL, testBit_pmask, Nat.zero_testBit]
      by_cases hc : ports.contains i = true
      · have : i < 16384 := hp i (by simpa using hc)
        rw [hc, decide_eq_true this]
        simp
      · simp only [Bool.not_eq_true] at hc
        rw [hc, Bool.false_and] at hi
        rw [hi, Bool.false_and]
    · have hu' := h u
      rw [← testBit_Fch] at hu'
      rw [hu']
      have : ports.contains u = true := by simpa using hu
      rw [this, Bool.true_and]
  · rintro ⟨h1, h2⟩ u
    rw [← testBit_Fch]
    by_cases hc : ports.contains u = true
    · have hu : u ∈ ports := by simpa using hc
      have := (List.map_inj_left.1 h2) u hu
      rw [this, hc, Bool.true_and]
    · simp only [Bool.not_eq_true] at hc
      rw [hc, Bool.false_and]
      by_cases hl : u < 16384
      · have := congrArg (fun n => n.testBit u) h1
        simp only [Nat.testBit_and, Nat.testBit_xor, testBit_ALL, testBit_pmask, hc,
          Nat.zero_testBit] at this
        simpa [hl] using this
      · rcases Bool.eq_false_or_eq_true ((Fch ds ch).testBit u) with h | h
        · exact absurd (hF u h) hl
        · exact h

theorem checkT_iff (T : Tm) (h : checkT T = true) (s : ℕ → Bool) :
    (∃ ch, LOK T.defs T.ports ch s) ↔ T.ports.map s ∈ T.ach := by
  simp only [checkT, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hv, hp⟩, hnd⟩, hA1, hA2⟩ := h
  have hv' : ∀ d ∈ T.defs, Valid d := fun d hd => (validB_iff d).1 (hv d hd)
  have hp' : ∀ u ∈ T.ports, u < 16384 := fun u hu => by simpa [Nat.blt_eq] using hp u hu
  have hnd' := (ndAux_spec _ _ hnd).1
  have hPM : Low (pmask T.ports) := by
    intro i hi
    rw [testBit_pmask] at hi
    exact hp' i (by simpa using hi)
  constructor
  · rintro ⟨ch, hch⟩
    obtain ⟨h1, h2⟩ := (lok_iff _ _ ch s (low_Fch hv' ch) hp').1 hch
    have hmem := ((dfs_spec _ hPM T.defs hnd' hv' 0 (Fch T.defs ch)).2
      ⟨⟨ch, by rw [Nat.zero_xor]⟩, h1⟩).1
    have hmem' : Fch T.defs ch ∈ dpRun (tab (pmask T.ports) T.defs) [0] :=
      (mem_dpRun _ _ _).2 ⟨0, List.mem_singleton_self _, hmem⟩
    have : T.ports.map (fun u => (Fch T.defs ch).testBit u) ∈ achOf T := by
      unfold achOf
      exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hmem', by simpa using h1⟩, rfl⟩
    rw [← h2]
    exact (memBL_iff _ _).1 (hA1 _ this)
  · intro ha
    have ha' := (memBL_iff _ _).1 (hA2 _ ha)
    unfold achOf at ha'
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 ha'
    obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
    have hx2' : x &&& (ALL ^^^ pmask T.ports) = 0 := by simpa using hx2
    obtain ⟨m, hm, hx1'⟩ := (mem_dpRun _ _ _).1 hx1
    rw [List.mem_singleton] at hm
    subst hm
    obtain ⟨⟨ch, rfl⟩, -⟩ := (dfs_spec _ hPM T.defs hnd' hv' 0 x).1 ⟨hx1', hx2'⟩
    rw [Nat.zero_xor] at hxe hx2'
    exact ⟨ch, (lok_iff _ _ ch s (low_Fch hv' ch) hp').2 ⟨hx2', hxe⟩⟩

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Chk

section S_Solutions_SC_Tmpl

namespace QECDecodingHardness.AllThree.SC

def T_row0 : Tm := ⟨[282, 794, 1306, 1818, 2330, 2842, 3354, 3866, 4378, 4890, 5402, 5914, 6426, 6938, 7450, 7962, 8474, 8986, 9498, 10010, 10522, 11034, 11546, 12058],
  [26, 12314],
  [[false, false], [true, true]]⟩

def T_row1 : Tm := ⟨[282, 794, 1306, 1818, 2330, 2842, 3354, 3866, 4378, 4890, 5402, 5914, 6426, 6938, 7450, 7962, 8474, 8986, 9498, 10010, 10522, 11034, 11546, 12058, 455, 967, 1479, 1991, 2503, 3015, 3527, 4039, 4551, 5063, 5575, 6087, 6599, 7111, 7623, 8135, 8647, 9159, 9671, 10183, 10695, 11207, 11719, 12231],
  [26, 199, 12314, 12487],
  [[false, false, false, false], [false, true, false, true], [true, false, true, false], [true, true, true, true]]⟩

def T_row2 : Tm := ⟨[455, 967, 1479, 1991, 2503, 3015, 3527, 4039, 4551, 5063, 5575, 6087, 6599, 7111, 7623, 8135, 8647, 9159, 9671, 10183, 10695, 11207, 11719, 12231],
  [199, 12487],
  [[false, false], [true, true]]⟩

def T_tap0 : Tm := ⟨[12058, 11546, 11292, 10780, 10522, 10010, 9498, 10776, 11030, 8986, 8474, 7962, 7450, 6938, 8982, 8978, 8974, 8970, 8966, 8962, 6426, 6172, 5660, 5402, 4890, 4378, 3866, 3354, 2842, 2330, 1818, 1306, 794, 282, 5656, 5910],
  [26, 12314, 8960],
  [[false, false, false], [false, true, true], [true, true, false]]⟩

def T_tap1 : Tm := ⟨[282, 794, 1306, 1818, 2330, 2842, 2838, 2846, 3100, 3225, 3350, 3483, 3475, 3733, 3471, 3467, 3463, 3459, 3991, 3737, 3995, 4378, 3741, 3999, 3487, 3491, 4890, 3495, 3499, 5402, 5660, 5656, 5910, 6172, 6426, 6938, 7450, 7962, 8474, 8986, 8982, 8978, 8974, 8970, 8966, 8962, 9498, 10010, 3503, 3249, 3761, 4019, 3253, 3511, 3515, 3519, 3523, 3527, 3015, 2503, 1991, 1479, 967, 455, 4039, 4551, 5063, 5575, 6087, 6599, 7111, 7623, 8135, 8647, 9159, 9671, 10183, 10695, 11207, 11719, 12231, 10522, 10780, 10776, 11030, 11292, 11546, 12058],
  [26, 199, 12314, 12487, 8960, 3457],
  [[false, false, false, false, false, false], [false, false, false, true, false, true], [false, false, true, false, true, false], [false, false, true, true, true, true], [false, true, false, true, false, false], [false, true, true, true, true, false], [true, false, true, false, false, false], [true, false, true, true, false, true], [true, true, true, true, false, false]]⟩

def T_tap2 : Tm := ⟨[3459, 3463, 3467, 3471, 3475, 3479, 3483, 3487, 3491, 3495, 3499, 3503, 3249, 3761, 4019, 3253, 3511, 3515, 3519, 3523, 3527, 3015, 2503, 1991, 1479, 967, 455, 4039, 4551, 5063, 5575, 6087, 6599, 7111, 7623, 8135, 8647, 9159, 9671, 10183, 10695, 11207, 11719, 12231],
  [199, 12487, 3457],
  [[false, false, false], [false, true, true], [true, true, false]]⟩

def T_start0 : Tm := ⟨[11546, 12058],
  [12314],
  [[false]]⟩

def T_start1 : Tm := ⟨[11546, 12058, 11719, 12231],
  [12314, 12487],
  [[false, false]]⟩

def T_start2 : Tm := ⟨[11719, 12231],
  [12487],
  [[false]]⟩

def T_end0 : Tm := ⟨[282],
  [26],
  [[true]]⟩

def T_end1 : Tm := ⟨[282, 455],
  [26, 199],
  [[true, true]]⟩

def T_end2 : Tm := ⟨[455],
  [199],
  [[true]]⟩

def T_same0 : Tm := ⟨[282, 794, 1306, 1818, 2330, 2842, 3354, 3866, 4378, 4890, 5402, 5660, 5656, 5910, 6172, 6426, 6938, 7450, 7962, 8220, 8478, 8216, 8470, 8601, 8859, 8853, 8984, 9242, 8978, 9236, 8974, 8970, 8966, 8962, 9367, 9621, 9625, 9879, 9500, 9883, 10137, 10141, 10522, 11034, 11546, 12058, 9246, 8992, 9504, 9379, 8867, 8998, 9002, 9006, 9010, 9014, 9018, 9022, 9026, 9030, 9034, 9038, 9042, 9046, 9050, 9054],
  [26, 12314, 8960, 9056],
  [[false, false, false, false], [false, false, true, true], [true, true, false, false], [true, true, true, true]]⟩

def T_same1 : Tm := ⟨[282, 794, 1306, 1818, 2330, 2842, 2838, 2846, 3100, 3225, 3350, 3483, 3475, 3733, 3471, 3467, 3463, 3459, 3991, 3737, 3995, 4378, 3741, 3999, 3487, 3491, 4890, 3495, 3499, 3503, 3507, 3511, 3515, 3519, 3777, 3394, 3011, 2757, 2503, 1991, 1479, 967, 455, 2761, 3019, 3142, 3400, 3525, 3783, 3908, 4162, 4166, 4420, 4041, 4424, 4678, 4682, 5063, 5575, 3787, 3533, 4045, 3920, 3408, 3539, 3543, 3547, 3551, 5402, 5660, 5656, 5910, 6172, 6426, 6938, 7450, 7962, 8220, 8478, 8216, 8470, 8601, 8859, 8853, 8984, 9242, 8978, 9236, 8974, 8970, 8966, 8962, 9367, 9621, 9625, 9879, 9500, 9883, 10137, 10141, 10522, 11034, 11546, 12058, 9246, 8992, 9504, 9379, 8867, 8998, 9002, 9006, 9010, 9014, 9018, 9022, 9026, 8772, 8389, 8135, 8393, 7623, 7111, 6857, 6345, 6087, 6341, 6595, 8776, 9030, 9034, 9038, 9042, 9046, 9050, 9054, 9413, 9417, 9671, 10183, 10695, 11207, 11719, 12231],
  [26, 199, 12314, 12487, 8960, 3457, 9056, 3553],
  [[false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, true], [false, false, false, false, true, false, true, false], [false, false, false, false, true, true, true, true], [false, true, false, true, false, false, false, false], [false, true, false, true, false, true, false, true], [false, true, false, true, true, false, true, false], [false, true, false, true, true, true, true, true], [true, false, true, false, false, false, false, false], [true, false, true, false, false, true, false, true], [true, false, true, false, true, false, true, false], [true, false, true, false, true, true, true, true], [true, true, true, true, false, false, false, false], [true, true, true, true, false, true, false, true], [true, true, true, true, true, false, true, false], [true, true, true, true, true, true, true, true]]⟩

def T_same2 : Tm := ⟨[455, 967, 1479, 1991, 2503, 2761, 3019, 2757, 3011, 3142, 3400, 3394, 3525, 3783, 3519, 3777, 3515, 3511, 3507, 3503, 3499, 3495, 3491, 3487, 3483, 3479, 3475, 3471, 3467, 3463, 3459, 3908, 4162, 4166, 4420, 4041, 4424, 4678, 4682, 5063, 5575, 3787, 3533, 4045, 3920, 3408, 3539, 3543, 3547, 3551, 6087, 6345, 6341, 6595, 6857, 7111, 7623, 8135, 8647, 9159, 9671, 10183, 10695, 11207, 11719, 12231],
  [199, 12487, 3457, 3553],
  [[false, false, false, false], [false, false, true, true], [true, true, false, false], [true, true, true, true]]⟩

def T_cross01 : Tm := ⟨[8962, 8966, 8970, 8974, 8978, 9236, 8853, 8470, 8216, 7962, 7450, 6938, 8220, 8478, 8601, 8859, 8984, 9242, 9367, 9621, 6426, 6172, 5660, 5402, 4890, 5656, 5910, 4378, 9625, 9879, 9500, 9883, 10137, 10141, 10522, 11034, 11546, 12058, 9246, 8992, 9504, 9379, 8867, 8998, 9002, 9006, 9010, 9014, 9018, 9022, 9026, 9030, 9034, 9038, 9042, 9046, 9050, 9054, 3995, 3999, 3741, 3487, 3491, 3495, 3499, 3503, 3507, 3511, 3515, 3519, 3523, 3527, 3531, 3535, 3539, 3543, 3547, 3551, 3483, 3737, 3991, 3733, 3475, 3471, 3467, 3463, 3459, 3350, 3225, 2838, 2842, 3100, 2846, 2330, 1818, 1306, 794, 282],
  [26, 12314, 8960, 3457, 9056, 3553],
  [[false, false, false, false, false, false], [false, false, false, true, false, true], [false, false, true, false, true, false], [false, false, true, true, true, true], [true, true, false, false, false, false], [true, true, false, true, false, true], [true, true, true, false, true, false], [true, true, true, true, true, true]]⟩

def T_cross02 : Tm := ⟨[282, 794, 1306, 1818, 2330, 2842, 2838, 2846, 3100, 3225, 3350, 3483, 3475, 3733, 3471, 3467, 3463, 3459, 3991, 3737, 3995, 4378, 3741, 3999, 3487, 3491, 4890, 3495, 5402, 3499, 5914, 3503, 6426, 3507, 6938, 3511, 7450, 3515, 7962, 3519, 8474, 3523, 8986, 3527, 9498, 3531, 10010, 3535, 10522, 3539, 11034, 3543, 11546, 12058, 3547, 3551],
  [26, 12314, 3457, 3553],
  [[false, false, false, false], [false, false, true, true], [true, true, false, false], [true, true, true, true]]⟩

def T_cross10 : Tm := ⟨[282, 794, 1306, 1818, 2330, 2842, 3354, 3866, 4378, 4890, 5402, 5660, 5656, 5910, 6172, 6426, 6938, 7450, 7962, 8220, 8478, 8216, 8470, 8601, 8859, 8853, 8984, 9242, 8978, 9236, 8974, 8970, 8966, 8962, 9367, 9621, 9625, 9879, 9500, 9883, 10137, 10141, 10522, 11034, 11546, 12058, 9246, 8992, 9504, 9379, 8867, 8998, 9002, 9006, 9010, 9014, 9018, 9022, 9026, 8772, 8389, 8135, 8393, 7623, 7111, 6599, 6087, 5575, 5063, 4551, 4039, 3527, 3015, 2503, 1991, 1479, 967, 455, 8776, 9030, 9034, 9038, 9042, 9046, 9050, 9054, 9413, 9417, 9671, 10183, 10695, 11207, 11719, 12231],
  [26, 199, 12314, 12487, 8960, 9056],
  [[false, false, false, false, false, false], [false, false, false, false, true, true], [false, true, false, true, false, false], [false, true, false, true, true, true], [true, false, true, false, false, false], [true, false, true, false, true, true], [true, true, true, true, false, false], [true, true, true, true, true, true]]⟩

def T_cross12 : Tm := ⟨[12231, 11719, 11207, 10695, 10183, 9671, 9159, 8647, 8135, 7623, 7111, 6857, 6345, 6087, 5575, 6341, 6595, 5063, 4678, 4420, 4162, 4682, 4424, 4166, 3908, 3777, 3519, 3515, 3511, 3507, 3503, 3499, 3495, 3491, 3394, 3525, 3783, 4041, 3400, 3142, 3011, 2757, 2503, 1991, 1479, 967, 455, 2761, 3019, 3487, 3999, 3741, 3995, 4378, 4890, 5402, 5914, 6426, 6938, 7450, 7962, 8474, 8986, 9498, 10010, 10522, 11034, 11546, 12058, 3787, 3533, 4045, 3920, 3408, 3539, 3543, 3547, 3551, 3483, 3737, 3991, 3733, 3475, 3471, 3467, 3463, 3459, 3350, 3225, 2838, 2842, 3100, 2846, 2330, 1818, 1306, 794, 282],
  [26, 199, 12314, 12487, 3457, 3553],
  [[false, false, false, false, false, false], [false, false, false, false, true, true], [false, true, false, true, false, false], [false, true, false, true, true, true], [true, false, true, false, false, false], [true, false, true, false, true, true], [true, true, true, true, false, false], [true, true, true, true, true, true]]⟩

def T_cross20 : Tm := ⟨[12231, 11719, 11207, 10695, 10183, 9671, 9413, 9417, 9034, 9038, 9042, 9046, 9050, 9054, 8776, 9030, 8393, 8135, 8389, 8772, 9026, 7623, 7111, 6599, 6087, 5575, 5063, 4551, 4039, 3527, 3015, 2503, 1991, 1479, 967, 455, 9022, 9018, 9014, 9010, 9006, 9002, 8998, 8994, 8990, 8986, 8982, 8978, 8974, 8970, 8966, 8962],
  [199, 12487, 8960, 9056],
  [[false, false, false, false], [false, false, true, true], [true, true, false, false], [true, true, true, true]]⟩

def T_cross21 : Tm := ⟨[455, 967, 1479, 1991, 2503, 2761, 3019, 2757, 3011, 3142, 3400, 3394, 3525, 3783, 3519, 3777, 3515, 3511, 3507, 3503, 3499, 3495, 3491, 3487, 3483, 3479, 3475, 3471, 3467, 3463, 3459, 3908, 4162, 4166, 4420, 4041, 4424, 4678, 4682, 5063, 5575, 3787, 3533, 4045, 3920, 3408, 3539, 3543, 3547, 3551, 6087, 6345, 6341, 6595, 6857, 7111, 7623, 8135, 8389, 8393, 8772, 9026, 9022, 9018, 9014, 9010, 9006, 9002, 8998, 8994, 8990, 8986, 8982, 8978, 8974, 8970, 8966, 8962, 8776, 9030, 9034, 9038, 9042, 9046, 9050, 9054, 9413, 9417, 9671, 10183, 10695, 11207, 11719, 12231],
  [199, 12487, 8960, 3457, 9056, 3553],
  [[false, false, false, false, false, false], [false, false, false, true, false, true], [false, false, true, false, true, false], [false, false, true, true, true, true], [true, true, false, false, false, false], [true, true, false, true, false, true], [true, true, true, false, true, false], [true, true, true, true, true, true]]⟩

def T_splitA : Tm := ⟨[8986, 8990, 9498, 8994, 10010, 8998, 10522, 9002, 11034, 9006, 11546, 12058, 9010, 9014, 9018, 9022, 9026, 9030, 9034, 9038, 9042, 9046, 9050, 9054],
  [12314, 9056],
  [[false, false], [true, true]]⟩

def T_splitCore : Tm := ⟨[4628, 4632, 4890, 5402, 5914, 6426, 6938, 7450, 7962, 8474, 8986, 9498, 10010, 10522, 11034, 11546, 12058, 4765, 4511, 4253, 4378, 4247, 4515, 4519, 4523, 4527, 4531, 4535, 4539, 4543, 4547, 4551, 5063, 5575, 6087, 6599, 7111, 7623, 8135, 8647, 9159, 9671, 10183, 10695, 11207, 11719, 12231, 3862, 3608, 3866, 3225, 2842, 3483, 2330, 1818, 1306, 794, 282, 3229, 3614, 3872, 3360, 3491, 3495, 3499, 3503, 3507, 3511, 3515, 3519, 3523, 3527, 3531, 3535, 3539, 3543, 3547, 3551],
  [26, 12314, 12487, 3553],
  [[false, false, false, false], [true, true, true, true]]⟩

def T_splitB : Tm := ⟨[9522, 9264, 9006, 8752, 9002, 8998, 8994, 8990, 8986, 8474, 7962, 7450, 6938, 6426, 5914, 5402, 4890, 4378, 3866, 3354, 2842, 2330, 1818, 1306, 794, 282, 8756, 9014, 9018, 9022, 9026, 9030, 9034, 9038, 9042, 9046, 9050, 9054, 455, 967, 1225, 1221, 1475, 1737, 1991, 2503, 3015, 3527, 3531, 3535, 3539, 3543, 3547, 3551],
  [26, 199, 9056, 3553],
  [[false, false, false, false], [false, true, false, true], [true, false, true, false], [true, true, true, true]]⟩

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Tmpl

section S_Solutions_SC_Geo

namespace QECDecodingHardness.AllThree.SC

open Finset

/-! D-coordinates: vertex `(x,y) ↦ (2x,2y)`, face `(x,y) ↦ (2x+1,2y+1)`,
horizontal edge `(x,y) ↦ (2x+1,2y)`, vertical edge `(x,y) ↦ (2x,2y+1)`. -/

/-- neighbour offsets, same order as `SC.nb` on keys -/
def rB : Fin 8 → ℤ × ℤ
  | 0 => (2, 0) | 1 => (0, 2) | 2 => (-2, 0) | 3 => (0, -2)
  | 4 => (1, 1) | 5 => (1, -1) | 6 => (-1, 1) | 7 => (-1, -1)

def nbP (d : Point) (o : Fin 8) : Point := (d.1 + (rB o).1, d.2 + (rB o).2)

/-- direction of option `o` (unit step to the chosen qubit) -/
def dirO (o : Fin 8) : ℤ × ℤ :=
  if o.val / 2 = 0 then (1, 0) else if o.val / 2 = 1 then (0, 1) else if o.val / 2 = 2 then (-1, 0)
  else (0, -1)

/-- qubit chosen by option `o` -/
def qOf (d : Point) (o : Fin 8) : Point := (d.1 + (dirO o).1, d.2 + (dirO o).2)

/-- is option `o` a Y-option -/
def isY (o : Fin 8) : Bool := o.val % 2 == 1

/-- flipped sites of option `o` (besides the defect itself) -/
def inE (u d : Point) (o : Fin 8) : Prop :=
  u = (d.1 + 2 * (dirO o).1, d.2 + 2 * (dirO o).2) ∨
  (isY o = true ∧ (u = (d.1 + (dirO o).1 - (dirO o).2, d.2 + (dirO o).2 + (dirO o).1) ∨
    u = (d.1 + (dirO o).1 + (dirO o).2, d.2 + (dirO o).2 - (dirO o).1)))

instance (u d : Point) (o : Fin 8) : Decidable (inE u d o) := by unfold inE; infer_instance

def Iso (D : Finset Point) : Prop := ∀ d ∈ D, ∀ o, nbP d o ∉ D

/-- the four axis neighbours -/
def axisNb (p u : Point) : Prop :=
  (u.1 = p.1 + 1 ∧ u.2 = p.2) ∨ (u.1 = p.1 - 1 ∧ u.2 = p.2) ∨
  (u.1 = p.1 ∧ u.2 = p.2 + 1) ∨ (u.1 = p.1 ∧ u.2 = p.2 - 1)

instance (p u : Point) : Decidable (axisNb p u) := by unfold axisNb; infer_instance

theorem dirO_cases (o : Fin 8) :
    dirO o = (1, 0) ∨ dirO o = (0, 1) ∨ dirO o = (-1, 0) ∨ dirO o = (0, -1) := by
  unfold dirO; split_ifs <;> simp

theorem inE_nb (u d : Point) (o : Fin 8) (h : inE u d o) : ∃ o', u = nbP d o' := by
  obtain ⟨u1, u2⟩ := u
  unfold inE at h
  rcases dirO_cases o with e | e | e | e <;> rw [e] at h <;>
    simp only [Prod.mk.injEq] at h <;>
    rcases h with ⟨h1, h2⟩ | ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
    first
    | exact ⟨0, by simp only [nbP, rB, Prod.mk.injEq]; omega⟩
    | exact ⟨1, by simp only [nbP, rB, Prod.mk.injEq]; omega⟩
    | exact ⟨2, by simp only [nbP, rB, Prod.mk.injEq]; omega⟩
    | exact ⟨3, by simp only [nbP, rB, Prod.mk.injEq]; omega⟩
    | exact ⟨4, by simp only [nbP, rB, Prod.mk.injEq]; omega⟩
    | exact ⟨5, by simp only [nbP, rB, Prod.mk.injEq]; omega⟩
    | exact ⟨6, by simp only [nbP, rB, Prod.mk.injEq]; omega⟩
    | exact ⟨7, by simp only [nbP, rB, Prod.mk.injEq]; omega⟩

theorem inE_self (d : Point) (o : Fin 8) : ¬ inE d d o := by
  obtain ⟨d1, d2⟩ := d
  unfold inE
  rcases dirO_cases o with e | e | e | e <;> rw [e] <;> simp only [Prod.mk.injEq] <;> omega

/-- the qubit chosen by `d` is adjacent to `u` (≠ d) iff ... ; the key local identity -/
def bitO (d u : Point) (o : Fin 8) : Bit :=
  if (u.1 - d.1) % 2 = 0 then 1 else if isY o then 1 else 0

theorem local_aux (d1 d2 u1 u2 a b : ℤ) (y : Bool)
    (hab : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = -1)) :
    (if ((u1 = d1 + a + 1 ∧ u2 = d2 + b) ∨ (u1 = d1 + a - 1 ∧ u2 = d2 + b) ∨
        (u1 = d1 + a ∧ u2 = d2 + b + 1) ∨ (u1 = d1 + a ∧ u2 = d2 + b - 1)) then
      (if (u1 - d1) % 2 = 0 then (1 : Bit) else if y then 1 else 0) else 0) =
    (if (u1 = d1 ∧ u2 = d2) then 1 else 0) +
      (if ((u1 = d1 + 2 * a ∧ u2 = d2 + 2 * b) ∨ (y = true ∧ ((u1 = d1 + a - b ∧ u2 = d2 + b + a) ∨
        (u1 = d1 + a + b ∧ u2 = d2 + b - a)))) then 1 else 0) := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases y <;>
    simp only [Bool.false_eq_true, false_and, or_false, true_and, if_false, if_true] <;>
    split_ifs <;> first | rfl | decide | (exfalso; omega)

theorem local_id (d u : Point) (o : Fin 8) :
    (if axisNb (qOf d o) u then bitO d u o else 0) =
      (if u = d then 1 else 0) + (if inE u d o then 1 else 0) := by
  obtain ⟨d1, d2⟩ := d
  obtain ⟨u1, u2⟩ := u
  have hab : ((dirO o).1 = 1 ∧ (dirO o).2 = 0) ∨ ((dirO o).1 = 0 ∧ (dirO o).2 = 1) ∨
      ((dirO o).1 = -1 ∧ (dirO o).2 = 0) ∨ ((dirO o).1 = 0 ∧ (dirO o).2 = -1) := by
    rcases dirO_cases o with e | e | e | e <;> rw [e] <;> simp
  have := local_aux d1 d2 u1 u2 (dirO o).1 (dirO o).2 (isY o) hab
  have e1 : axisNb (qOf (d1, d2) o) (u1, u2) ↔ ((u1 = d1 + (dirO o).1 + 1 ∧ u2 = d2 + (dirO o).2) ∨
      (u1 = d1 + (dirO o).1 - 1 ∧ u2 = d2 + (dirO o).2) ∨
      (u1 = d1 + (dirO o).1 ∧ u2 = d2 + (dirO o).2 + 1) ∨
      (u1 = d1 + (dirO o).1 ∧ u2 = d2 + (dirO o).2 - 1)) := by
    simp only [axisNb, qOf]
  have e2 : (u1, u2) = (d1, d2) ↔ (u1 = d1 ∧ u2 = d2) := Prod.mk.injEq _ _ _ _ ▸ Iff.rfl
  have e3 : inE (u1, u2) (d1, d2) o ↔ ((u1 = d1 + 2 * (dirO o).1 ∧ u2 = d2 + 2 * (dirO o).2) ∨
      (isY o = true ∧ ((u1 = d1 + (dirO o).1 - (dirO o).2 ∧ u2 = d2 + (dirO o).2 + (dirO o).1) ∨
        (u1 = d1 + (dirO o).1 + (dirO o).2 ∧ u2 = d2 + (dirO o).2 - (dirO o).1)))) := by
    simp only [inE, Prod.mk.injEq]
  simp only [bitO]
  rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl, if_congr e3 rfl rfl]
  exact this

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Geo

section S_Solutions_QEC_ZBridge

namespace QECDecodingHardness.AllThree

open Finset

theorem bit_ne_one {b : Bit} (h : b ≠ 1) : b = 0 := by
  revert b h; decide

/-- error supported on a set `F` of `Q`-labels (Z part only). -/
noncomputable def zErrorOf {Q C : Type} [DecidableEq Q] (qs : List Q) (cs : List C)
    (hz : C → Q → Bit) (F : Finset Q) :
    Error (systemOfLists qs cs false (fun _ _ => 0) hz) :=
  fun q => (0, if qs.get q ∈ F then 1 else 0)

theorem sum_image_get {Q : Type} [DecidableEq Q] {M : Type} [AddCommMonoid M]
    (qs : List Q) (hq : qs.Nodup) (G : Finset (Fin qs.length)) (φ : Q → M) :
    ∑ f ∈ G.image (fun q => qs.get q), φ f = ∑ q ∈ G, φ (qs.get q) :=
  sum_image (fun _ _ _ _ h => (List.Nodup.get_inj_iff hq).1 h)

theorem errorWeight_sol {Q C : Type} (qs : List Q) (cs : List C) (ax : Bool)
    (hx hz : C → Q → Bit) (e : Fin qs.length → LocalFault) :
    errorWeight (S := systemOfLists qs cs ax hx hz) e =
      (univ.filter (fun q : Fin qs.length => e q ≠ 0)).card := rfl

theorem zonly_exists_iff {Q C : Type} [DecidableEq Q] (qs : List Q) (cs : List C)
    (hq : qs.Nodup) (hz : C → Q → Bit) (σ : Fin cs.length → Bit) (w : ℕ) :
    (∃ e : Error (systemOfLists qs cs false (fun _ _ => 0) hz),
        Allowed _ e ∧ syndrome _ e = σ ∧ errorWeight e ≤ w) ↔
    (∃ F : Finset Q, (∀ f ∈ F, f ∈ qs) ∧ F.card ≤ w ∧
        ∀ c : Fin cs.length, (∑ f ∈ F, hz (cs.get c) f) = σ c) := by
  have hinj : Function.Injective (fun q : Fin qs.length => qs.get q) := by
    intro a b h; exact (List.Nodup.get_inj_iff hq).1 h
  constructor
  · rintro ⟨e, he, hs, hw⟩
    have hx : ∀ q : Fin qs.length, (e q).1 = 0 := by
      rcases he with h | h
      · simp [systemOfLists] at h
      · exact h
    let G : Finset (Fin qs.length) := univ.filter (fun q => (e q).2 = 1)
    refine ⟨G.image (fun q => qs.get q), ?_, ?_, ?_⟩
    · intro f hf
      obtain ⟨q, -, rfl⟩ := mem_image.1 hf
      exact List.get_mem _ _
    · rw [card_image_of_injective _ hinj]
      let e' : Fin qs.length → LocalFault := e
      have hw2 : (univ.filter (fun q : Fin qs.length => e' q ≠ 0)).card ≤ w := hw
      refine le_trans (card_le_card ?_) hw2
      intro q hq'
      simp only [G, mem_filter, mem_univ, true_and] at hq'
      have : e q ≠ 0 := by intro h0; rw [h0] at hq'; simp at hq'
      exact mem_filter.2 ⟨mem_univ _, this⟩
    · intro c
      rw [← hs, sum_image_get qs hq]
      have key : ∀ q : Fin qs.length,
          (0 * (e q).1 + hz (cs.get c) (qs.get q) * (e q).2) =
            if q ∈ G then hz (cs.get c) (qs.get q) else 0 := by
        intro q
        simp only [G, mem_filter, mem_univ, true_and, zero_mul, zero_add]
        split_ifs with h
        · rw [h, mul_one]
        · rw [bit_ne_one h, mul_zero]
      change _ = ∑ q : Fin qs.length, (0 * (e q).1 + hz (cs.get c) (qs.get q) * (e q).2)
      simp_rw [key]
      rw [sum_ite_mem, univ_inter]
  · rintro ⟨F, hF, hw, hs⟩
    let G : Finset (Fin qs.length) := univ.filter (fun q => qs.get q ∈ F)
    have hGF : G.image (fun q => qs.get q) = F := by
      ext f; constructor
      · intro h; obtain ⟨q, hq', rfl⟩ := mem_image.1 h; simpa [G] using hq'
      · intro h
        obtain ⟨q, hq'⟩ := List.get_of_mem (hF f h)
        exact mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, hq' ▸ h⟩, hq'⟩
    refine ⟨zErrorOf qs cs hz F, Or.inr (fun q => rfl), ?_, ?_⟩
    · funext c
      rw [← hs c, show (∑ f ∈ F, hz (cs.get c) f) = ∑ q ∈ G, hz (cs.get c) (qs.get q) by
        rw [← sum_image_get qs hq, hGF]]
      change ∑ q : Fin qs.length, (0 * (0 : Bit) +
        hz (cs.get c) (qs.get q) * (if qs.get q ∈ F then 1 else 0)) = _
      simp only [mul_zero, zero_add, mul_ite, mul_one]
      rw [← sum_filter]
    · refine le_trans ?_ hw
      have h1 : errorWeight (zErrorOf qs cs hz F) ≤ G.card := by
        let e' : Fin qs.length → LocalFault := zErrorOf qs cs hz F
        show (univ.filter (fun q : Fin qs.length => e' q ≠ 0)).card ≤ G.card
        apply card_le_card
        intro q hq'
        have hq'' : zErrorOf qs cs hz F q ≠ 0 := (mem_filter.1 hq').2
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        by_contra h; apply hq''
        show ((0 : Bit), if qs.get q ∈ F then (1 : Bit) else 0) = 0
        rw [if_neg h]; rfl
      refine le_trans h1 ?_
      rw [← card_image_of_injective G hinj, hGF]

end QECDecodingHardness.AllThree

end S_Solutions_QEC_ZBridge

section S_Solutions_SC_XZBridge

namespace QECDecodingHardness.AllThree

open Finset

theorem xz_exists_iff {Q C : Type} [DecidableEq Q] (qs : List Q) (cs : List C)
    (hq : qs.Nodup) (hx hz : C → Q → Bit) (σ : Fin cs.length → Bit) (w : ℕ) :
    (∃ e : Error (systemOfLists qs cs true hx hz),
        Allowed _ e ∧ syndrome _ e = σ ∧ errorWeight e ≤ w) ↔
    (∃ (F : Finset Q) (a b : Q → Bit), (∀ f ∈ F, f ∈ qs) ∧ F.card ≤ w ∧
        ∀ c : Fin cs.length, (∑ f ∈ F, (hx (cs.get c) f * a f + hz (cs.get c) f * b f)) = σ c) := by
  have hinj : Function.Injective (fun q : Fin qs.length => qs.get q) := by
    intro a b h; exact (List.Nodup.get_inj_iff hq).1 h
  constructor
  · rintro ⟨e0, -, hs, hw0⟩
    let e : Fin qs.length → LocalFault := e0
    have hw : (univ.filter (fun q : Fin qs.length => e q ≠ 0)).card ≤ w := hw0
    let G : Finset (Fin qs.length) := univ.filter (fun q => e q ≠ 0)
    let ef : Q → LocalFault := fun f => ∑ q : Fin qs.length, if qs.get q = f then e q else 0
    have hef : ∀ q, ef (qs.get q) = e q := by
      intro q
      simp only [ef]
      rw [Finset.sum_eq_single q]
      · simp
      · intro b _ hb; rw [if_neg (fun h => hb (hinj h))]
      · simp
    refine ⟨G.image (fun q => qs.get q), fun f => (ef f).1, fun f => (ef f).2, ?_, ?_, ?_⟩
    · intro f hf
      obtain ⟨q, -, rfl⟩ := mem_image.1 hf
      exact List.get_mem _ _
    · rw [card_image_of_injective _ hinj]; exact hw
    · intro c
      rw [← hs, sum_image_get qs hq]
      change _ = ∑ q : Fin qs.length, (hx (cs.get c) (qs.get q) * (e q).1 +
        hz (cs.get c) (qs.get q) * (e q).2)
      simp only [hef]
      rw [← Finset.sum_subset (Finset.subset_univ G)]
      intro q _ hq'
      simp only [G, mem_filter, mem_univ, true_and, not_not] at hq'
      simp [hq']
  · rintro ⟨F, a, b, hF, hw, hs⟩
    let G : Finset (Fin qs.length) := univ.filter (fun q => qs.get q ∈ F)
    have hGF : G.image (fun q => qs.get q) = F := by
      ext f; constructor
      · intro h; obtain ⟨q, hq', rfl⟩ := mem_image.1 h; simpa [G] using hq'
      · intro h
        obtain ⟨q, hq'⟩ := List.get_of_mem (hF f h)
        exact mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, hq' ▸ h⟩, hq'⟩
    let e : Error (systemOfLists qs cs true hx hz) :=
      fun q => if qs.get q ∈ F then (a (qs.get q), b (qs.get q)) else 0
    refine ⟨e, Or.inl rfl, ?_, ?_⟩
    · funext c
      rw [← hs c, ← hGF, sum_image_get qs hq]
      change ∑ q : Fin qs.length, (hx (cs.get c) (qs.get q) * (e q).1 +
        hz (cs.get c) (qs.get q) * (e q).2) = _
      rw [← Finset.sum_subset (Finset.subset_univ G)]
      · apply Finset.sum_congr rfl
        intro q hq'
        simp only [G, mem_filter, mem_univ, true_and] at hq'
        simp only [e, if_pos hq']
      · intro q _ hq'
        simp only [G, mem_filter, mem_univ, true_and] at hq'
        simp only [e, if_neg hq']; simp
    · refine le_trans ?_ hw
      have h1 : errorWeight e ≤ G.card := by
        show (univ.filter (fun q : Fin qs.length => e q ≠ 0)).card ≤ G.card
        apply card_le_card
        intro q hq'
        have hq'' : e q ≠ 0 := (mem_filter.1 hq').2
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        by_contra h; apply hq''
        simp only [e, if_neg h]
      refine le_trans h1 ?_
      rw [← card_image_of_injective G hinj, hGF]

end QECDecodingHardness.AllThree

end S_Solutions_SC_XZBridge

section S_Solutions_SC_Bridge

namespace QECDecodingHardness.AllThree.SC

open Finset

def edgeD (e : SquareEdge) : Point :=
  if e.1 then (2 * (e.2.1 : ℤ), 2 * (e.2.2 : ℤ) + 1) else (2 * (e.2.1 : ℤ) + 1, 2 * (e.2.2 : ℤ))

def chkD : SquareVertex ⊕ SquareFace → Point
  | .inl v => (2 * (v.1 : ℤ), 2 * (v.2 : ℤ))
  | .inr f => (2 * (f.1 : ℤ) + 1, 2 * (f.2 : ℤ) + 1)

def scChecks (L : ℕ) : List (SquareVertex ⊕ SquareFace) :=
  (surfaceXChecks L).map Sum.inl ++ (surfaceZChecks L).map Sum.inr

def synSC (L : ℕ) (D : Finset Point) : Fin (scChecks L).length → Bit :=
  fun c => if chkD ((scChecks L).get c) ∈ D then 1 else 0

theorem edgeD_inj : Function.Injective edgeD := by
  rintro ⟨b, x, y⟩ ⟨b', x', y'⟩ h
  cases b <;> cases b' <;> simp only [edgeD, Bool.false_eq_true, if_false, if_true,
    Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h
  · have : x = x' := by omega
    have : y = y' := by omega
    subst x y; rfl
  · exfalso; omega
  · exfalso; omega
  · have : x = x' := by omega
    have : y = y' := by omega
    subst x y; rfl

theorem chkD_par (c : SquareVertex ⊕ SquareFace) : (chkD c).1 % 2 = (chkD c).2 % 2 := by
  cases c <;> simp only [chkD] <;> omega

theorem term_eq (c : SquareVertex ⊕ SquareFace) (e : SquareEdge) (a b : Bit) :
    (match c with | .inl _ => (0 : Bit) | .inr f => if edgeAtFace f e then 1 else 0) * a +
      (match c with | .inl v => if edgeAtVertex v e then (1 : Bit) else 0 | .inr _ => 0) * b =
    if axisNb (edgeD e) (chkD c) then (if (chkD c).1 % 2 = 0 then b else a) else 0 := by
  have hV : ∀ v, edgeAtVertex v e ↔ axisNb (edgeD e) (chkD (.inl v)) := by
    rintro ⟨v1, v2⟩
    obtain ⟨eb, x, y⟩ := e
    cases eb <;> simp only [edgeAtVertex, edgeD, chkD, axisNb, Bool.false_eq_true, if_false, if_true,
      Prod.mk.injEq] <;> omega
  have hF : ∀ f, edgeAtFace f e ↔ axisNb (edgeD e) (chkD (.inr f)) := by
    rintro ⟨f1, f2⟩
    obtain ⟨eb, x, y⟩ := e
    cases eb <;> simp only [edgeAtFace, edgeD, chkD, axisNb, Bool.false_eq_true, if_false, if_true,
      Prod.mk.injEq] <;> omega
  have pV : ∀ v, (chkD (.inl v)).1 % 2 = 0 := by intro v; simp only [chkD]; omega
  have pF : ∀ f, ¬ (chkD (.inr f)).1 % 2 = 0 := by intro f; simp only [chkD]; omega
  cases c with
  | inl v =>
    simp only [zero_mul, zero_add]
    rw [if_pos (pV v)]
    by_cases h : edgeAtVertex v e
    · rw [if_pos h, if_pos ((hV v).1 h), one_mul]
    · rw [if_neg h, if_neg (fun h' => h ((hV v).2 h')), zero_mul]
  | inr f =>
    simp only [mul_zero, add_zero]
    rw [if_neg (pF f)]
    by_cases h : edgeAtFace f e
    · rw [if_pos h, if_pos ((hF f).1 h), one_mul, zero_mul, add_zero]
    · rw [if_neg h, if_neg (fun h' => h ((hF f).2 h')), zero_mul, zero_mul, add_zero]

theorem dir_diff (o o' : Fin 8) :
    (dirO o' = dirO o) ∨ ∃ o'', ((dirO o).1 - (dirO o').1, (dirO o).2 - (dirO o').2) = rB o'' := by
  rcases dirO_cases o with e | e | e | e <;> rcases dirO_cases o' with e' | e' | e' | e' <;>
    rw [e, e'] <;> first
    | (left; rfl)
    | (right; exact ⟨0, rfl⟩) | (right; exact ⟨1, rfl⟩) | (right; exact ⟨2, rfl⟩)
    | (right; exact ⟨3, rfl⟩) | (right; exact ⟨4, rfl⟩) | (right; exact ⟨5, rfl⟩)
    | (right; exact ⟨6, rfl⟩) | (right; exact ⟨7, rfl⟩)

theorem qOf_inj {D : Finset Point} (hiso : Iso D) {d d' : Point} (hd : d ∈ D) (hd' : d' ∈ D)
    {o o' : Fin 8} (h : qOf d o = qOf d' o') : d = d' := by
  obtain ⟨d1, d2⟩ := d
  obtain ⟨e1, e2⟩ := d'
  simp only [qOf, Prod.mk.injEq] at h
  rcases dir_diff o o' with hh | ⟨o'', ho⟩
  · rw [hh] at h; simp only [Prod.mk.injEq]; omega
  · exfalso
    apply hiso _ hd o''
    have : nbP (d1, d2) o'' = (e1, e2) := by
      simp only [nbP, ← ho, Prod.mk.injEq]; omega
    rw [this]; exact hd'


theorem qOf_0 (d : Point) : qOf d 0 = (d.1 + 1, d.2) := by simp [qOf, dirO]
theorem qOf_1 (d : Point) : qOf d 1 = (d.1 + 1, d.2) := by simp [qOf, dirO]
theorem qOf_2 (d : Point) : qOf d 2 = (d.1, d.2 + 1) := by simp [qOf, dirO]
theorem qOf_3 (d : Point) : qOf d 3 = (d.1, d.2 + 1) := by simp [qOf, dirO]
theorem qOf_4 (d : Point) : qOf d 4 = (d.1 - 1, d.2) := by simp [qOf, dirO]; ring
theorem qOf_5 (d : Point) : qOf d 5 = (d.1 - 1, d.2) := by simp [qOf, dirO]; ring
theorem qOf_6 (d : Point) : qOf d 6 = (d.1, d.2 - 1) := by simp [qOf, dirO]; ring
theorem qOf_7 (d : Point) : qOf d 7 = (d.1, d.2 - 1) := by simp [qOf, dirO]; ring

theorem opt_of_adj (d p : Point) (h : axisNb p d) (y : Bool) : ∃ o, qOf d o = p ∧ isY o = y := by
  obtain ⟨d1, d2⟩ := d
  obtain ⟨p1, p2⟩ := p
  simp only [axisNb] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases y
  · exact ⟨4, by rw [qOf_4]; simp only [Prod.mk.injEq]; omega, rfl⟩
  · exact ⟨5, by rw [qOf_5]; simp only [Prod.mk.injEq]; omega, rfl⟩
  · exact ⟨0, by rw [qOf_0]; simp only [Prod.mk.injEq]; omega, rfl⟩
  · exact ⟨1, by rw [qOf_1]; simp only [Prod.mk.injEq]; omega, rfl⟩
  · exact ⟨6, by rw [qOf_6]; simp only [Prod.mk.injEq]; omega, rfl⟩
  · exact ⟨7, by rw [qOf_7]; simp only [Prod.mk.injEq]; omega, rfl⟩
  · exact ⟨2, by rw [qOf_2]; simp only [Prod.mk.injEq]; omega, rfl⟩
  · exact ⟨3, by rw [qOf_3]; simp only [Prod.mk.injEq]; omega, rfl⟩

/-- per-defect sum identity -/
theorem sum_local (D : Finset Point) (ch : Point → Fin 8) (u : Point) :
    (∑ d ∈ D, (if axisNb (qOf d (ch d)) u then bitO d u (ch d) else 0)) =
      (if u ∈ D then 1 else 0) + (((D.filter (fun d => inE u d (ch d))).card : ℕ) : Bit) := by
  rw [Finset.sum_congr rfl (fun d _ => local_id d u (ch d)), Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_boole]


/-- selected bit of an edge fault at a check of the parity class of `u` -/
def sel (a b : Bit) (u : Point) : Bit := if u.1 % 2 = 0 then b else a

def hxS (c : SquareVertex ⊕ SquareFace) (e : SquareEdge) : Bit :=
  match c with | .inl _ => 0 | .inr f => if edgeAtFace f e then 1 else 0
def hzS (c : SquareVertex ⊕ SquareFace) (e : SquareEdge) : Bit :=
  match c with | .inl v => if edgeAtVertex v e then 1 else 0 | .inr _ => 0

theorem sum_term (L : ℕ) (F : Finset SquareEdge) (a b : SquareEdge → Bit) (c : SquareVertex ⊕ SquareFace) :
    (∑ f ∈ F, (hxS c f * a f + hzS c f * b f)) =
    ∑ f ∈ F, (if axisNb (edgeD f) (chkD c) then sel (a f) (b f) (chkD c) else 0) :=
  Finset.sum_congr rfl (fun f _ => term_eq c f (a f) (b f))

theorem bit01 (x : Bit) : x = 0 ∨ x = 1 := by revert x; decide

theorem sel_bitO (x y : Bit) (d u : Point) (o : Fin 8) (h1 : sel x y d = 1)
    (h2 : isY o = decide (sel x y (d.1 + 1, d.2) = 1)) : sel x y u = bitO d u o := by
  unfold sel bitO at *
  simp only at h2
  by_cases hp : (u.1 - d.1) % 2 = 0
  · rw [if_pos hp]
    by_cases hu : u.1 % 2 = 0
    · rw [if_pos hu]; rwa [if_pos (by omega)] at h1
    · rw [if_neg hu]; rwa [if_neg (by omega)] at h1
  · rw [if_neg hp, h2]
    by_cases hu : u.1 % 2 = 0
    · rw [if_pos hu, if_pos (show (d.1 + 1) % 2 = 0 by omega)]
      rcases bit01 y with h | h <;> simp [h]
    · rw [if_neg hu, if_neg (show ¬ (d.1 + 1) % 2 = 0 by omega)]
      rcases bit01 x with h | h <;> simp [h]

theorem sel_ab (d u : Point) (o : Fin 8) :
    sel (if d.1 % 2 = 0 then (if isY o then 1 else 0) else 1)
      (if d.1 % 2 = 0 then 1 else (if isY o then 1 else 0)) u = bitO d u o := by
  unfold sel bitO
  by_cases hp : (u.1 - d.1) % 2 = 0 <;> by_cases hu : u.1 % 2 = 0 <;> by_cases hd : d.1 % 2 = 0 <;>
    simp only [hp, hu, hd, if_true, if_false] <;> omega

theorem sc_bridge (L : ℕ) (D : Finset Point) (hiso : Iso D)
    (hC : ∀ d ∈ D, ∃ c ∈ scChecks L, chkD c = d)
    (hQ : ∀ d ∈ D, ∀ o, ∃ e ∈ surfaceQubits L, edgeD e = qOf d o)
    (hN : ∀ d ∈ D, ∀ o, ∃ c ∈ scChecks L, chkD c = nbP d o)
    (hqn : (surfaceQubits L).Nodup) :
    (∃ e : Error (surfaceCodeXYZ L), Allowed _ e ∧ syndrome _ e = synSC L D ∧
      errorWeight e ≤ D.card) ↔
    ∃ ch : Point → Fin 8, ∀ u, Even (D.filter (fun d => inE u d (ch d))).card := by
  classical
  change (∃ e : Error (systemOfLists (surfaceQubits L) (scChecks L) true hxS hzS),
    Allowed _ e ∧ syndrome _ e = synSC L D ∧ errorWeight e ≤ D.card) ↔ _
  rw [xz_exists_iff _ _ hqn]
  -- counts vanish at defects and outside the check set
  have hin : ∀ (ch : Point → Fin 8) u, u ∈ D → (D.filter (fun d => inE u d (ch d))).card = 0 := by
    intro ch u hu
    rw [card_eq_zero, filter_eq_empty_iff]
    intro d hd h
    obtain ⟨o', rfl⟩ := inE_nb _ _ _ h
    exact hiso d hd o' hu
  have hout : ∀ (ch : Point → Fin 8) u, (∀ c ∈ scChecks L, chkD c ≠ u) →
      (D.filter (fun d => inE u d (ch d))).card = 0 := by
    intro ch u hu
    rw [card_eq_zero, filter_eq_empty_iff]
    intro d hd h
    obtain ⟨o', rfl⟩ := inE_nb _ _ _ h
    obtain ⟨c, hc, he⟩ := hN d hd o'
    exact hu c hc he
  have hidx : ∀ c ∈ scChecks L, ∃ i : Fin (scChecks L).length, (scChecks L).get i = c := by
    intro c hc; exact List.get_of_mem hc
  constructor
  · rintro ⟨F, a, b, hF, hcard, hs⟩
    have hs' : ∀ i : Fin (scChecks L).length, (∑ f ∈ F, (if axisNb (edgeD f) (chkD ((scChecks L).get i))
        then sel (a f) (b f) (chkD ((scChecks L).get i)) else 0)) = synSC L D i := by
      intro i; rw [← sum_term L F a b]; exact hs i
    -- each defect sees a fault
    have hex : ∀ d ∈ D, ∃ f ∈ F, axisNb (edgeD f) d ∧ sel (a f) (b f) d = 1 := by
      intro d hd
      obtain ⟨c, hc, rfl⟩ := hC d hd
      obtain ⟨i, rfl⟩ := hidx c hc
      have h1 := hs' i
      simp only [synSC, if_pos hd] at h1
      by_contra hno
      push_neg at hno
      rw [Finset.sum_eq_zero] at h1
      · exact absurd h1 (by decide)
      · intro f hf
        split_ifs with hA
        · rcases bit01 (sel (a f) (b f) (chkD ((scChecks L).get i))) with h0 | h0
          · exact h0
          · exact absurd h0 (hno f hf hA)
        · rfl
    choose! τ hτF hτA hτS using hex
    have hch : ∀ d ∈ D, ∃ o, qOf d o = edgeD (τ d) ∧
        isY o = decide (sel (a (τ d)) (b (τ d)) (d.1 + 1, d.2) = 1) :=
      fun d hd => opt_of_adj d _ (hτA d hd) _
    choose! ch hchq hchy using hch
    have hτinj : Set.InjOn τ D := by
      intro d hd d' hd' h
      have : qOf d (ch d) = qOf d' (ch d') := by rw [hchq d hd, hchq d' hd', h]
      exact qOf_inj hiso hd hd' this
    have himg : D.image τ = F := by
      apply eq_of_subset_of_card_le
      · intro f hf; obtain ⟨d, hd, rfl⟩ := mem_image.1 hf; exact hτF d hd
      · rw [card_image_of_injOn hτinj]; exact hcard
    refine ⟨ch, fun u => ?_⟩
    by_cases huD : u ∈ D
    · rw [hin ch u huD]; exact ⟨0, rfl⟩
    by_cases hu : ∃ c ∈ scChecks L, chkD c = u
    swap
    · push_neg at hu; rw [hout ch u hu]; exact ⟨0, rfl⟩
    obtain ⟨c, hc, rfl⟩ := hu
    obtain ⟨i, rfl⟩ := hidx c hc
    have h1 := hs' i
    simp only [synSC, if_neg huD] at h1
    rw [← himg, Finset.sum_image hτinj] at h1
    have h2 : (∑ d ∈ D, (if axisNb (edgeD (τ d)) (chkD ((scChecks L).get i))
        then sel (a (τ d)) (b (τ d)) (chkD ((scChecks L).get i)) else 0)) =
        ∑ d ∈ D, (if axisNb (qOf d (ch d)) (chkD ((scChecks L).get i))
          then bitO d (chkD ((scChecks L).get i)) (ch d) else 0) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [hchq d hd]
      split_ifs with hA
      · exact sel_bitO _ _ d _ _ (hτS d hd) (hchy d hd)
      · rfl
    rw [h2, sum_local, if_neg huD, zero_add] at h1
    exact (ZMod.natCast_eq_zero_iff_even).1 h1
  · rintro ⟨ch, hev⟩
    choose! τ0 hτ0m hτ0e using hQ
    let τ : Point → SquareEdge := fun d => τ0 d (ch d)
    have hτinj : Set.InjOn τ D := fun d hd d' hd' h =>
      qOf_inj hiso hd hd' (by rw [← hτ0e d hd, ← hτ0e d' hd']; exact congrArg edgeD h)
    let abit : Point → Bit := fun d => if d.1 % 2 = 0 then (if isY (ch d) then 1 else 0) else 1
    let bbit : Point → Bit := fun d => if d.1 % 2 = 0 then 1 else (if isY (ch d) then 1 else 0)
    let a : SquareEdge → Bit := fun f => ∑ d ∈ D, if τ d = f then abit d else 0
    let b : SquareEdge → Bit := fun f => ∑ d ∈ D, if τ d = f then bbit d else 0
    have huniq : ∀ (g : Point → Bit), ∀ d ∈ D, (∑ d' ∈ D, if τ d' = τ d then g d' else 0) = g d := by
      intro g d hd
      rw [Finset.sum_eq_single d]
      · simp
      · intro d' hd' hne; rw [if_neg (fun h => hne (hτinj hd' hd h))]
      · intro h; exact absurd hd h
    refine ⟨D.image τ, a, b, ?_, card_image_le, ?_⟩
    · intro f hf; obtain ⟨d, hd, rfl⟩ := mem_image.1 hf; exact hτ0m d hd (ch d)
    · intro i
      rw [sum_term L, Finset.sum_image hτinj]
      have h2 : (∑ d ∈ D, (if axisNb (edgeD (τ d)) (chkD ((scChecks L).get i))
          then sel (a (τ d)) (b (τ d)) (chkD ((scChecks L).get i)) else 0)) =
          ∑ d ∈ D, (if axisNb (qOf d (ch d)) (chkD ((scChecks L).get i))
            then bitO d (chkD ((scChecks L).get i)) (ch d) else 0) := by
        apply Finset.sum_congr rfl
        intro d hd
        have e1 : edgeD (τ d) = qOf d (ch d) := hτ0e d hd (ch d)
        have e2 : a (τ d) = abit d := huniq abit d hd
        have e3 : b (τ d) = bbit d := huniq bbit d hd
        rw [e1, e2, e3, sel_ab]
      rw [h2, sum_local]
      simp only [synSC]
      by_cases hu : chkD ((scChecks L).get i) ∈ D
      · rw [if_pos hu, hin ch _ hu]; simp
      · rw [if_neg hu, zero_add, ZMod.natCast_eq_zero_iff_even]
        exact hev _

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Bridge

section S_Solutions_SC_Glue

namespace QECDecodingHardness.AllThree.SC

open Finset

section Glue
variable {J : Type} [DecidableEq J] (cells : Finset J) (Dc Pc : J → Finset Point)

def Seen (j : J) (u : Point) : Prop := u ∈ Dc j ∨ ∃ d ∈ Dc j, ∃ o, u = nbP d o

def cntj (ch : Point → Fin 8) (j : J) (u : Point) : ℕ := ((Dc j).filter (fun d => inE u d (ch d))).card

def LOKj (ch : Point → Fin 8) (j : J) (s : Point → Bool) : Prop :=
  ∀ u, Odd (cntj Dc ch j u) ↔ (u ∈ Pc j ∧ s u = true)

structure GlueHyp : Prop where
  overlap : ∀ j ∈ cells, ∀ j' ∈ cells, j ≠ j' → ∀ u, Seen Dc j u → Seen Dc j' u → u ∈ Pc j ∧ u ∈ Pc j'
  pnd : ∀ j ∈ cells, ∀ u ∈ Pc j, u ∉ Dc j
  pair : ∀ j ∈ cells, ∀ u ∈ Pc j, ∃ j' ∈ cells, j' ≠ j ∧ u ∈ Pc j' ∧
    ∀ i ∈ cells, u ∈ Pc i → i = j ∨ i = j'

variable {cells Dc Pc}

theorem GlueHyp.disj (G : GlueHyp cells Dc Pc) {j j' : J} (hj : j ∈ cells) (hj' : j' ∈ cells)
    (hne : j ≠ j') {d : Point} (h : d ∈ Dc j) (h' : d ∈ Dc j') : False :=
  G.pnd j hj d (G.overlap j hj j' hj' hne d (Or.inl h) (Or.inl h')).1 h

theorem cnt_ne_seen {ch : Point → Fin 8} {j : J} {u : Point} (h : cntj Dc ch j u ≠ 0) :
    Seen Dc j u := by
  obtain ⟨d, hd⟩ := card_ne_zero.1 h
  rw [mem_filter] at hd
  obtain ⟨o', ho⟩ := inE_nb _ _ _ hd.2
  exact Or.inr ⟨d, hd.1, o', ho⟩

theorem cnt_sum (G : GlueHyp cells Dc Pc) (ch : Point → Fin 8) (u : Point) :
    ((cells.biUnion Dc).filter (fun d => inE u d (ch d))).card = ∑ j ∈ cells, cntj Dc ch j u := by
  rw [filter_biUnion, card_biUnion]
  · rfl
  · intro j hj j' hj' hne
    rw [Function.onFun, disjoint_left]
    intro d h h'
    rw [mem_filter] at h h'
    exact G.disj hj hj' hne h.1 h'.1

theorem GlueHyp.iso (G : GlueHyp cells Dc Pc) (hloc : ∀ j ∈ cells, Iso (Dc j)) :
    Iso (cells.biUnion Dc) := by
  intro d hd o hn
  rw [mem_biUnion] at hd hn
  obtain ⟨j, hj, hdj⟩ := hd
  obtain ⟨j', hj', hdj'⟩ := hn
  by_cases hjj : j = j'
  · subst hjj; exact hloc j hj d hdj o hdj'
  · have := (G.overlap j hj j' hj' hjj _ (Or.inr ⟨d, hdj, o, rfl⟩) (Or.inl hdj')).2
    exact G.pnd j' hj' _ this hdj'

theorem odd_iff_zmod (a : ℕ) : Odd a ↔ (a : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).symm

theorem glue (G : GlueHyp cells Dc Pc) :
    (∃ ch : Point → Fin 8, ∀ u, Even ((cells.biUnion Dc).filter (fun d => inE u d (ch d))).card) ↔
    ∃ s : J → Point → Bool, (∀ j ∈ cells, ∃ ch, LOKj Dc Pc ch j (s j)) ∧
      (∀ j ∈ cells, ∀ j' ∈ cells, ∀ u ∈ Pc j, u ∈ Pc j' → s j u = s j' u) := by
  classical
  constructor
  · rintro ⟨ch, hev⟩
    -- the only cell seeing a non-port point
    have hsingle : ∀ j ∈ cells, ∀ u, u ∉ Pc j → Seen Dc j u →
        ((cells.biUnion Dc).filter (fun d => inE u d (ch d))).card = cntj Dc ch j u := by
      intro j hj u hu hs
      rw [cnt_sum G]
      refine sum_eq_single j (fun i hi hij => ?_) (fun h => absurd hj h)
      by_contra hc
      exact hu (G.overlap j hj i hi (Ne.symm hij) u hs (cnt_ne_seen hc)).1
    refine ⟨fun j u => decide (Odd (cntj Dc ch j u)), fun j hj => ⟨ch, fun u => ?_⟩, ?_⟩
    · by_cases hu : u ∈ Pc j
      · simp [hu]
      · simp only [hu, false_and, iff_false]
        intro hodd
        have hs : Seen Dc j u := cnt_ne_seen (by intro h; rw [h] at hodd; exact absurd hodd (by decide))
        rw [← hsingle j hj u hu hs] at hodd
        exact (Nat.not_odd_iff_even.2 (hev u)) hodd
    · intro j hj j' hj' u hu hu'
      by_cases hjj : j = j'
      · rw [hjj]
      obtain ⟨j₂, hj₂, -, -, huniq⟩ := G.pair j hj u hu
      -- cells with nonzero count
      by_cases hone : ∃ i ∈ cells, i ≠ j ∧ i ≠ j' ∧ cntj Dc ch i u ≠ 0
      · obtain ⟨i, hi, hij, hij', hc⟩ := hone
        have hsi := cnt_ne_seen hc
        -- no other cell sees u
        have hz : ∀ i' ∈ cells, i' ≠ i → cntj Dc ch i' u = 0 := by
          intro i' hi' hne
          by_contra hc'
          have := (G.overlap i hi i' hi' (Ne.symm hne) u hsi (cnt_ne_seen hc')).1
          rcases huniq i hi this with h | h
          · exact hij h
          · -- i = j₂; then j' ∈ {j, j₂} so j' = j₂ = i
            rcases huniq j' hj' hu' with h' | h'
            · exact hjj h'.symm
            · exact hij' (h.trans h'.symm)
        simp only [hz j hj (Ne.symm hij), hz j' hj' (Ne.symm hij')]
      · push_neg at hone
        have hsum : ((cells.biUnion Dc).filter (fun d => inE u d (ch d))).card =
            cntj Dc ch j u + cntj Dc ch j' u := by
          rw [cnt_sum G, ← sum_pair (f := fun i => cntj Dc ch i u) hjj]
          refine (sum_subset (by
            intro x hx; rw [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption) ?_).symm
          intro i hi hni
          rw [mem_insert, mem_singleton, not_or] at hni
          exact hone i hi hni.1 hni.2
        have := hev u
        rw [hsum] at this
        simp only [decide_eq_decide]
        rw [Nat.even_add] at this
        rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, this]
  · rintro ⟨s, hloc, hcons⟩
    choose! chj hchj using hloc
    let ch : Point → Fin 8 := fun d =>
      if h : ∃ j ∈ cells, d ∈ Dc j then chj h.choose d else 0
    have hch : ∀ j ∈ cells, ∀ d ∈ Dc j, ch d = chj j d := by
      intro j hj d hd
      have h : ∃ j ∈ cells, d ∈ Dc j := ⟨j, hj, hd⟩
      simp only [ch, dif_pos h]
      have := h.choose_spec
      by_cases e : h.choose = j
      · rw [e]
      · exact (G.disj this.1 hj e this.2 hd).elim
    refine ⟨ch, fun u => ?_⟩
    rw [cnt_sum G, ← Nat.not_odd_iff_even, odd_iff_zmod]
    push_cast
    have e1 : ∀ j ∈ cells, ((cntj Dc ch j u : ℕ) : ZMod 2) =
        if (u ∈ Pc j ∧ s j u = true) then 1 else 0 := by
      intro j hj
      have hc : cntj Dc ch j u = cntj Dc (chj j) j u := by
        unfold cntj; congr 1
        exact filter_congr (fun d hd => by rw [hch j hj d hd])
      rw [hc]
      have := hchj j hj u
      split_ifs with h
      · exact (odd_iff_zmod _).1 (this.2 h)
      · have : ¬ Odd (cntj Dc (chj j) j u) := fun h' => h (this.1 h')
        rw [Nat.not_odd_iff_even] at this
        exact (ZMod.natCast_eq_zero_iff_even).2 this
    rw [sum_congr rfl e1, sum_boole]
    intro h1
    have hne : (cells.filter (fun j => u ∈ Pc j ∧ s j u = true)).Nonempty := by
      by_contra h0
      rw [not_nonempty_iff_eq_empty] at h0
      rw [h0] at h1; simp at h1
    obtain ⟨j, hj⟩ := hne
    rw [mem_filter] at hj
    obtain ⟨j', hj', hne', hu', huniq⟩ := G.pair j hj.1 u hj.2.1
    have : cells.filter (fun j => u ∈ Pc j ∧ s j u = true) = {j, j'} := by
      ext i
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hi, hui, -⟩; exact huniq i hi hui
      · rintro (rfl | rfl)
        · exact hj
        · exact ⟨hj', hu', (hcons j hj.1 i hj' u hj.2.1 hu').symm.trans hj.2.2⟩
    rw [this, card_pair (Ne.symm hne')] at h1
    exact absurd h1 (by decide)

end Glue

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Glue

section S_Solutions_SC_BandData

namespace QECDecodingHardness.AllThree.SC

def lportsK : ℕ → List ℕ
  | 0 => [26]
  | 1 => [26, 199]
  | 2 => [199]
  | _ => []

def rportsK : ℕ → List ℕ
  | 0 => [12314]
  | 1 => [12314, 12487]
  | 2 => [12487]
  | _ => []

def bportsK : ℕ → List ℕ
  | 0 => [8960]
  | 1 => [8960, 3457]
  | 2 => [3457]
  | _ => []

def tportsK : ℕ → List ℕ
  | 0 => [9056]
  | 1 => [9056, 3553]
  | 2 => [3553]
  | _ => []

def SRK : ℕ → List ℕ
  | 0 => [11802, 11929, 11931, 12056, 12058, 12060, 12185, 12187, 12314]
  | 1 => [11802, 11846, 11848, 11929, 11931, 11975, 12056, 12058, 12060, 12102, 12104, 12185, 12187, 12229, 12231, 12233, 12314, 12358, 12360, 12487]
  | 2 => [11846, 11848, 11975, 12102, 12104, 12229, 12231, 12233, 12358, 12360, 12487]
  | _ => []

def SLK : ℕ → List ℕ
  | 0 => [26, 153, 155, 280, 282, 284, 409, 411, 538]
  | 1 => [26, 153, 155, 199, 280, 282, 284, 326, 328, 409, 411, 453, 455, 457, 538, 582, 584]
  | 2 => [199, 326, 328, 453, 455, 457, 582, 584]
  | _ => []

def STK : ℕ → List ℕ
  | 0 => [8798, 8925, 8927, 9052, 9054, 9056, 9181, 9183, 9310]
  | 1 => [3295, 3420, 3422, 3424, 3549, 3551, 3553, 3676, 3678, 3680, 3807, 8798, 8925, 8927, 9052, 9054, 9056, 9181, 9183, 9310]
  | 2 => [3295, 3420, 3422, 3424, 3549, 3551, 3553, 3676, 3678, 3680, 3807]
  | _ => []

def SBK : ℕ → List ℕ
  | 0 => [8706, 8833, 8835, 8960, 8962, 8964, 9089, 9091, 9218]
  | 1 => [3203, 3330, 3332, 3457, 3459, 3586, 3588, 3715, 8706, 8833, 8835, 8960, 8962, 8964, 9089, 9091, 9218]
  | 2 => [3203, 3330, 3332, 3457, 3459, 3586, 3588, 3715]
  | _ => []

def tmOf : ℕ → Tm
  | 0 => T_row0
  | 1 => T_row1
  | 2 => T_row2
  | 3 => T_tap0
  | 4 => T_tap1
  | 5 => T_tap2
  | 6 => T_start0
  | 7 => T_start1
  | 8 => T_start2
  | 9 => T_end0
  | 10 => T_end1
  | 11 => T_end2
  | 12 => T_same0
  | 13 => T_same1
  | 14 => T_same2
  | 16 => T_cross01
  | 17 => T_cross02
  | 18 => T_cross10
  | 20 => T_cross12
  | 21 => T_cross20
  | 22 => T_cross21
  | 24 => T_splitA
  | 25 => T_splitCore
  | 26 => T_splitB
  | _ => ⟨[], [], [[]]⟩

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_BandData

section S_Solutions_SC_Band

namespace QECDecodingHardness.AllThree.SC

def memN (u : ℕ) : List ℕ → Bool
  | [] => false
  | a :: l => Nat.beq u a || memN u l

theorem memN_iff (u : ℕ) (l : List ℕ) : memN u l = true ↔ u ∈ l := by
  induction l with
  | nil => simp [memN]
  | cons a l ih => simp [memN, ih, Nat.beq_eq]

def eqNL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: l' => Nat.beq a b && eqNL l l'
  | _, _ => false

theorem eqNL_iff (a b : List ℕ) : eqNL a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [eqNL]
  | cons x a ih => cases b <;> simp [eqNL, ih, Nat.beq_eq]

def hN (k : ℕ) : ℕ := k / 128
def vN (k : ℕ) : ℕ := k % 128

def optMem (o : Option ℕ) (S : ℕ → List ℕ) (k : ℕ) : Bool :=
  match o with
  | none => false
  | some κ => memN k (S κ)

def NK (T : Tm) : List ℕ := T.defs ++ T.defs.flatMap nbs

def bandPt (kd : Kd) (k : ℕ) : Bool :=
  Nat.ble (hN k) 97 && Nat.ble (vN k) 97 &&
  (!(Nat.ble 92 (hN k)) || optMem kd.kR SRK k) && (!(Nat.ble (hN k) 4) || optMem kd.kL SLK k) &&
  (!(Nat.ble 92 (vN k)) || optMem kd.kT STK k) && (!(Nat.ble (vN k) 4) || optMem kd.kB SBK k)

def defIn (k : ℕ) : Bool :=
  Nat.ble 2 (hN k) && Nat.ble (hN k) 95 && Nat.ble 2 (vN k) && Nat.ble (vN k) 95

def portsOf (kd : Kd) : List ℕ :=
  (kd.kL.map lportsK).getD [] ++ (kd.kR.map rportsK).getD [] ++
    (kd.kB.map bportsK).getD [] ++ (kd.kT.map tportsK).getD []

def isoB (T : Tm) : Bool :=
  T.defs.all (fun d => (nbs d).all (fun u => !(pmask T.defs).testBit u)) &&
    T.ports.all (fun u => !(pmask T.defs).testBit u)

def bandT (T : Tm) (kd : Kd) : Bool :=
  T.defs.all defIn && (NK T).all (bandPt kd) && eqNL T.ports (portsOf kd) && isoB T &&
    T.ports.all (fun u => memN u (NK T))

def kindB (κ : ℕ) : Bool :=
  (SRK κ ++ SLK κ).all (fun k => Nat.ble 8 (vN k) && Nat.ble (vN k) 88) &&
  (STK κ ++ SBK κ).all (fun k => Nat.ble 8 (hN k) && Nat.ble (hN k) 88) &&
  (SRK κ).all (fun k => !(Nat.ble 12288 k && memN (k - 12288) (SLK κ)) || memN k (rportsK κ)) &&
  eqNL ((lportsK κ).map (· + 12288)) (rportsK κ) &&
  (STK κ).all (fun k => !(Nat.ble 96 k && memN (k - 96) (SBK κ)) || memN k (tportsK κ)) &&
  eqNL ((bportsK κ).map (· + 96)) (tportsK κ) &&
  (lportsK κ).all (fun k => Nat.ble (hN k) 4) && (rportsK κ).all (fun k => Nat.ble 92 (hN k)) &&
  (bportsK κ).all (fun k => Nat.ble (vN k) 4) && (tportsK κ).all (fun k => Nat.ble 92 (vN k)) &&
  (lportsK κ ++ rportsK κ).all (fun k => Nat.ble 8 (vN k) && Nat.ble (vN k) 88) &&
  (bportsK κ ++ tportsK κ).all (fun k => Nat.ble 8 (hN k) && Nat.ble (hN k) 88)

theorem kind_0 : kindB 0 = true := by decide +kernel
theorem kind_1 : kindB 1 = true := by decide +kernel
theorem kind_2 : kindB 2 = true := by decide +kernel
theorem kind_big (i : ℕ) : kindB (i + 3) = true := rfl
theorem kind_all : ∀ i, kindB i = true
  | 0 => kind_0 | 1 => kind_1 | 2 => kind_2 | i + 3 => kind_big i

theorem band_0 : bandT (tmOf 0) (kdOf 0) = true := by decide +kernel
theorem band_1 : bandT (tmOf 1) (kdOf 1) = true := by decide +kernel
theorem band_2 : bandT (tmOf 2) (kdOf 2) = true := by decide +kernel
theorem band_3 : bandT (tmOf 3) (kdOf 3) = true := by decide +kernel
theorem band_4 : bandT (tmOf 4) (kdOf 4) = true := by decide +kernel
theorem band_5 : bandT (tmOf 5) (kdOf 5) = true := by decide +kernel
theorem band_6 : bandT (tmOf 6) (kdOf 6) = true := by decide +kernel
theorem band_7 : bandT (tmOf 7) (kdOf 7) = true := by decide +kernel
theorem band_8 : bandT (tmOf 8) (kdOf 8) = true := by decide +kernel
theorem band_9 : bandT (tmOf 9) (kdOf 9) = true := by decide +kernel
theorem band_10 : bandT (tmOf 10) (kdOf 10) = true := by decide +kernel
theorem band_11 : bandT (tmOf 11) (kdOf 11) = true := by decide +kernel
theorem band_12 : bandT (tmOf 12) (kdOf 12) = true := by decide +kernel
theorem band_13 : bandT (tmOf 13) (kdOf 13) = true := by decide +kernel
theorem band_14 : bandT (tmOf 14) (kdOf 14) = true := by decide +kernel
theorem band_15 : bandT (tmOf 15) (kdOf 15) = true := by decide +kernel
theorem band_16 : bandT (tmOf 16) (kdOf 16) = true := by decide +kernel
theorem band_17 : bandT (tmOf 17) (kdOf 17) = true := by decide +kernel
theorem band_18 : bandT (tmOf 18) (kdOf 18) = true := by decide +kernel
theorem band_19 : bandT (tmOf 19) (kdOf 19) = true := by decide +kernel
theorem band_20 : bandT (tmOf 20) (kdOf 20) = true := by decide +kernel
theorem band_21 : bandT (tmOf 21) (kdOf 21) = true := by decide +kernel
theorem band_22 : bandT (tmOf 22) (kdOf 22) = true := by decide +kernel
theorem band_23 : bandT (tmOf 23) (kdOf 23) = true := by decide +kernel
theorem band_24 : bandT (tmOf 24) (kdOf 24) = true := by decide +kernel
theorem band_25 : bandT (tmOf 25) (kdOf 25) = true := by decide +kernel
theorem band_26 : bandT (tmOf 26) (kdOf 26) = true := by decide +kernel

theorem band_big (i : ℕ) : bandT (tmOf (i + 27)) (kdOf (i + 27)) = true := by
  rfl

theorem band_all : ∀ i, bandT (tmOf i) (kdOf i) = true
  | 0 => band_0
  | 1 => band_1
  | 2 => band_2
  | 3 => band_3
  | 4 => band_4
  | 5 => band_5
  | 6 => band_6
  | 7 => band_7
  | 8 => band_8
  | 9 => band_9
  | 10 => band_10
  | 11 => band_11
  | 12 => band_12
  | 13 => band_13
  | 14 => band_14
  | 15 => band_15
  | 16 => band_16
  | 17 => band_17
  | 18 => band_18
  | 19 => band_19
  | 20 => band_20
  | 21 => band_21
  | 22 => band_22
  | 23 => band_23
  | 24 => band_24
  | 25 => band_25
  | 26 => band_26
  | i + 27 => band_big i
set_option maxRecDepth 100000 in
theorem chk_row0 : checkT T_row0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_row1 : checkT T_row1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_row2 : checkT T_row2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_tap0 : checkT T_tap0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_tap1 : checkT T_tap1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_tap2 : checkT T_tap2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_start0 : checkT T_start0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_start1 : checkT T_start1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_start2 : checkT T_start2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_end0 : checkT T_end0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_end1 : checkT T_end1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_end2 : checkT T_end2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_same0 : checkT T_same0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_same1 : checkT T_same1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_same2 : checkT T_same2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_cross01 : checkT T_cross01 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_cross02 : checkT T_cross02 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_cross10 : checkT T_cross10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_cross12 : checkT T_cross12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_cross20 : checkT T_cross20 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_cross21 : checkT T_cross21 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_splitA : checkT T_splitA = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_splitCore : checkT T_splitCore = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk_splitB : checkT T_splitB = true := by decide +kernel
theorem chk_empty : checkT ⟨[], [], [[]]⟩ = true := by decide +kernel
theorem chk_big (i : ℕ) : checkT (tmOf (i + 27)) = true := by
  have : tmOf (i + 27) = ⟨[], [], [[]]⟩ := rfl
  rw [this]; exact chk_empty
theorem chk_emptyAt (i : ℕ) (h : tmOf i = ⟨[], [], [[]]⟩) : checkT (tmOf i) = true := by
  rw [h]; exact chk_empty
theorem chk_all : ∀ i, checkT (tmOf i) = true
  | 0 => chk_row0
  | 1 => chk_row1
  | 2 => chk_row2
  | 3 => chk_tap0
  | 4 => chk_tap1
  | 5 => chk_tap2
  | 6 => chk_start0
  | 7 => chk_start1
  | 8 => chk_start2
  | 9 => chk_end0
  | 10 => chk_end1
  | 11 => chk_end2
  | 12 => chk_same0
  | 13 => chk_same1
  | 14 => chk_same2
  | 15 => chk_emptyAt 15 rfl
  | 16 => chk_cross01
  | 17 => chk_cross02
  | 18 => chk_cross10
  | 19 => chk_emptyAt 19 rfl
  | 20 => chk_cross12
  | 21 => chk_cross20
  | 22 => chk_cross21
  | 23 => chk_emptyAt 23 rfl
  | 24 => chk_splitA
  | 25 => chk_splitCore
  | 26 => chk_splitB
  | i + 27 => chk_big i

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Band

section S_Solutions_SC_Grid

namespace QECDecodingHardness.AllThree.SC

open Finset

def emb (r c k : ℕ) : Point :=
  (((k / 128 : ℕ) : ℤ) + 96 * (c : ℤ) + 4, ((k % 128 : ℕ) : ℤ) + 96 * (r : ℤ) + 4)

theorem emb_hv {r c k r' c' k' : ℕ} (h : emb r c k = emb r' c' k') :
    hN k + 96 * c = hN k' + 96 * c' ∧ vN k + 96 * r = vN k' + 96 * r' := by
  simp only [emb, Prod.mk.injEq] at h
  unfold hN vN
  omega

theorem emb_inj {r c k k' : ℕ} (h : emb r c k = emb r c k') : k = k' := by
  have := emb_hv h
  unfold hN vN at this
  have h1 := Nat.div_add_mod k 128; have h2 := Nat.div_add_mod k' 128
  omega

theorem emb_nb {d : ℕ} (hd : Valid d) (r c : ℕ) (o : Fin 8) : emb r c (nb d o) = nbP (emb r c d) o := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  have := Nat.div_add_mod d 128
  obtain ⟨o, ho⟩ := o
  simp only [nb, nbP, emb, Prod.mk.injEq]
  interval_cases o <;> simp only [nbN_0, nbN_1, nbN_2, nbN_3, nbN_4, nbN_5, nbN_6, nbN_7, rB] <;>
    constructor <;> push_cast <;> omega

theorem chk_facts {T : Tm} (h : checkT T = true) : (∀ d ∈ T.defs, Valid d) ∧ T.defs.Nodup := by
  simp only [checkT, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hv, -⟩, hnd⟩, -, -⟩ := h
  exact ⟨fun d hd => (validB_iff d).1 (hv d hd), (ndAux_spec _ _ hnd).1⟩

theorem optMem_iff (o : Option ℕ) (S : ℕ → List ℕ) (k : ℕ) :
    optMem o S k = true ↔ ∃ κ, o = some κ ∧ k ∈ S κ := by
  cases o <;> simp [optMem, memN_iff]

structure BandF (T : Tm) (kd : Kd) : Prop where
  defIn : ∀ d ∈ T.defs, 2 ≤ hN d ∧ hN d ≤ 95 ∧ 2 ≤ vN d ∧ vN d ≤ 95
  pt : ∀ k ∈ NK T, hN k ≤ 97 ∧ vN k ≤ 97 ∧
     (92 ≤ hN k → ∃ κ, kd.kR = some κ ∧ k ∈ SRK κ) ∧ (hN k ≤ 4 → ∃ κ, kd.kL = some κ ∧ k ∈ SLK κ) ∧
     (92 ≤ vN k → ∃ κ, kd.kT = some κ ∧ k ∈ STK κ) ∧ (vN k ≤ 4 → ∃ κ, kd.kB = some κ ∧ k ∈ SBK κ)
  ports : T.ports = portsOf kd
  iso : ∀ d ∈ T.defs, ∀ u ∈ nbs d, u ∉ T.defs
  pnd : ∀ u ∈ T.ports, u ∉ T.defs
  pseen : ∀ u ∈ T.ports, u ∈ NK T

theorem bandF_of {T : Tm} {kd : Kd} (h : bandT T kd = true) : BandF T kd := by
  simp only [bandT, isoB, Bool.and_eq_true, List.all_eq_true, eqNL_iff, memN_iff,
    Bool.not_eq_true', testBit_pmask, List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩, h6⟩ := h
  refine ⟨fun d hd => ?_, fun k hk => ?_, h3, h4, h5, h6⟩
  · have := h1 d hd
    simp only [defIn, Bool.and_eq_true, Nat.ble_eq] at this
    omega
  · have := h2 k hk
    simp only [bandPt, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Bool.not_eq_true',
      optMem_iff] at this
    obtain ⟨⟨⟨⟨⟨a1, a2⟩, a5⟩, a6⟩, a7⟩, a8⟩ := this
    refine ⟨a1, a2, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases a5 with a | a
      · exact absurd (Nat.ble_eq ▸ h : _ = true) (by rw [a]; decide)
      · exact a
    · rcases a6 with a | a
      · exact absurd (Nat.ble_eq ▸ h : _ = true) (by rw [a]; decide)
      · exact a
    · rcases a7 with a | a
      · exact absurd (Nat.ble_eq ▸ h : _ = true) (by rw [a]; decide)
      · exact a
    · rcases a8 with a | a
      · exact absurd (Nat.ble_eq ▸ h : _ = true) (by rw [a]; decide)
      · exact a

structure KindF (κ : ℕ) : Prop where
  srl : ∀ k ∈ SRK κ ++ SLK κ, 8 ≤ vN k ∧ vN k ≤ 88
  stb : ∀ k ∈ STK κ ++ SBK κ, 8 ≤ hN k ∧ hN k ≤ 88
  sr : ∀ k ∈ SRK κ, 12288 ≤ k → k - 12288 ∈ SLK κ → k ∈ rportsK κ
  lr : (lportsK κ).map (· + 12288) = rportsK κ
  st : ∀ k ∈ STK κ, 96 ≤ k → k - 96 ∈ SBK κ → k ∈ tportsK κ
  bt : (bportsK κ).map (· + 96) = tportsK κ
  lh : ∀ k ∈ lportsK κ, hN k ≤ 4
  rh : ∀ k ∈ rportsK κ, 92 ≤ hN k
  bv : ∀ k ∈ bportsK κ, vN k ≤ 4
  tv : ∀ k ∈ tportsK κ, 92 ≤ vN k
  lrv : ∀ k ∈ lportsK κ ++ rportsK κ, 8 ≤ vN k ∧ vN k ≤ 88
  bth : ∀ k ∈ bportsK κ ++ tportsK κ, 8 ≤ hN k ∧ hN k ≤ 88

theorem kindF (κ : ℕ) : KindF κ := by
  have h := kind_all κ
  simp only [kindB, Bool.and_eq_true, List.all_eq_true, eqNL_iff, memN_iff, Bool.or_eq_true,
    Bool.not_eq_true', Nat.ble_eq, decide_eq_true_eq, Bool.and_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  refine ⟨h1, h2, fun k hk a b => ?_, h4, fun k hk a b => ?_, h6, h7, h8, h9, h10, h11, h12⟩
  · rcases h3 k hk with c | c
    · rcases c with c | c
      · exact absurd (Nat.ble_eq ▸ a : _ = true) (by rw [c]; decide)
      · exact absurd ((memN_iff _ _).2 b) (by rw [c]; decide)
    · exact c
  · rcases h5 k hk with c | c
    · rcases c with c | c
      · exact absurd (Nat.ble_eq ▸ a : _ = true) (by rw [c]; decide)
      · exact absurd ((memN_iff _ _).2 b) (by rw [c]; decide)
    · exact c

theorem mem_portsOf (kd : Kd) (k : ℕ) : k ∈ portsOf kd ↔
    (∃ κ, kd.kL = some κ ∧ k ∈ lportsK κ) ∨ (∃ κ, kd.kR = some κ ∧ k ∈ rportsK κ) ∨
    (∃ κ, kd.kB = some κ ∧ k ∈ bportsK κ) ∨ (∃ κ, kd.kT = some κ ∧ k ∈ tportsK κ) := by
  obtain ⟨a, b, c, d⟩ := kd
  cases a <;> cases b <;> cases c <;> cases d <;> simp [portsOf, or_assoc]

section GridSec
variable {R C : ℕ} {τ : ℕ → ℕ → ℕ}

abbrev TT (τ : ℕ → ℕ → ℕ) (r c : ℕ) : Tm := tmOf (τ r c)
abbrev KK (τ : ℕ → ℕ → ℕ) (r c : ℕ) : Kd := kdOf (τ r c)

theorem bandF' (τ : ℕ → ℕ → ℕ) (r c : ℕ) : BandF (TT τ r c) (KK τ r c) := bandF_of (band_all _)

theorem key_eq (k : ℕ) : k = 128 * hN k + vN k := by unfold hN vN; omega

/-- horizontal overlap: `c < c'` -/
theorem overlapR (G : GridHyp R C τ) {r c r' c' k k' : ℕ} (hr : r < R) (hc' : c' < C)
    (hk : k ∈ NK (TT τ r c)) (hk' : k' ∈ NK (TT τ r' c')) (he : emb r c k = emb r' c' k')
    (hlt : c < c') :
    c' = c + 1 ∧ r' = r ∧ k = k' + 12288 ∧ ∃ κ, (KK τ r c).kR = some κ ∧ (KK τ r' c').kL = some κ ∧
      k ∈ rportsK κ ∧ k' ∈ lportsK κ := by
  obtain ⟨e1, e2⟩ := emb_hv he
  obtain ⟨a1, a2, aR, -, -, -⟩ := (bandF' τ r c).pt k hk
  obtain ⟨b1, b2, -, bL, -, -⟩ := (bandF' τ r' c').pt k' hk'
  have hc1 : c' = c + 1 := by omega
  obtain ⟨κ, hκ, hkS⟩ := aR (by omega)
  obtain ⟨κ', hκ', hkS'⟩ := bL (by omega)
  have KF := kindF κ
  have hv := KF.srl k (List.mem_append_left _ hkS)
  have hrr : r' = r := by omega
  subst hc1 hrr
  have : κ' = κ := by
    have := G.cH r' c hr hc'
    simp only [KK] at hκ hκ'
    rw [hκ, hκ'] at this; exact (Option.some.inj this).symm
  subst this
  have hkk : k = k' + 12288 := by
    have q1 := key_eq k; have q2 := key_eq k'
    omega
  refine ⟨rfl, rfl, hkk, κ', hκ, hκ', ?_⟩
  have hrp : k ∈ rportsK κ' := KF.sr k hkS (by omega) (by rw [hkk, Nat.add_sub_cancel]; exact hkS')
  refine ⟨hrp, ?_⟩
  have : k ∈ (lportsK κ').map (· + 12288) := by rw [KF.lr]; exact hrp
  obtain ⟨l, hl, hle⟩ := List.mem_map.1 this
  have : l = k' := by omega
  rwa [← this]

/-- vertical overlap: `c = c'`, `r < r'` -/
theorem overlapT (G : GridHyp R C τ) {r c r' c' k k' : ℕ} (hr' : r' < R) (hc : c < C)
    (hk : k ∈ NK (TT τ r c)) (hk' : k' ∈ NK (TT τ r' c')) (he : emb r c k = emb r' c' k')
    (hcc : c = c') (hlt : r < r') :
    r' = r + 1 ∧ k = k' + 96 ∧ ∃ κ, (KK τ r c).kT = some κ ∧ (KK τ r' c').kB = some κ ∧
      k ∈ tportsK κ ∧ k' ∈ bportsK κ := by
  subst hcc
  obtain ⟨e1, e2⟩ := emb_hv he
  obtain ⟨a1, a2, -, -, aT, -⟩ := (bandF' τ r c).pt k hk
  obtain ⟨b1, b2, -, -, -, bB⟩ := (bandF' τ r' c).pt k' hk'
  have hr1 : r' = r + 1 := by omega
  obtain ⟨κ, hκ, hkS⟩ := aT (by omega)
  obtain ⟨κ', hκ', hkS'⟩ := bB (by omega)
  have KF := kindF κ
  subst hr1
  have : κ' = κ := by
    have := G.cV r c hr' hc
    simp only [KK] at hκ hκ'
    rw [hκ, hκ'] at this; exact (Option.some.inj this).symm
  subst this
  have hkk : k = k' + 96 := by
    have q1 := key_eq k; have q2 := key_eq k'
    omega
  refine ⟨rfl, hkk, κ', hκ, hκ', ?_⟩
  have htp : k ∈ tportsK κ' := KF.st k hkS (by omega) (by rw [hkk, Nat.add_sub_cancel]; exact hkS')
  refine ⟨htp, ?_⟩
  have : k ∈ (bportsK κ').map (· + 96) := by rw [KF.bt]; exact htp
  obtain ⟨l, hl, hle⟩ := List.mem_map.1 this
  have : l = k' := by omega
  rwa [← this]

end GridSec

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Grid

section S_Solutions_SC_Grid2

namespace QECDecodingHardness.AllThree.SC

open Finset

theorem card_filter_map_toFinset {α β : Type} [DecidableEq β] (l : List α) (f : α → β)
    (hf : Function.Injective f) (hl : l.Nodup) (P : β → Prop) [DecidablePred P] :
    ((l.map f).toFinset.filter P).card = l.countP (fun a => decide (P (f a))) := by
  rw [List.filter_toFinset, List.toFinset_card_of_nodup ((hl.map hf).filter _),
    ← List.countP_eq_length_filter, List.countP_map]
  rfl

def flI : Fin 8 → List (Fin 8)
  | 0 => [0] | 1 => [0, 4, 5] | 2 => [1] | 3 => [1, 4, 6]
  | 4 => [2] | 5 => [2, 7, 6] | 6 => [3] | 7 => [3, 5, 7]

theorem fl_eq (d : ℕ) (o : Fin 8) : fl d o = (flI o).map (nb d) := by
  obtain ⟨o, ho⟩ := o
  interval_cases o <;> rfl

theorem inE_iff (x y : Point) (o : Fin 8) : inE x y o ↔ x ∈ (flI o).map (nbP y) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  obtain ⟨o, ho⟩ := o
  interval_cases o <;>
    simp [inE, dirO, isY, flI, nbP, rB, Prod.mk.injEq] <;> omega

theorem inE_emb {d : ℕ} (hd : Valid d) (r c u : ℕ) (o : Fin 8) :
    inE (emb r c u) (emb r c d) o ↔ inEK u d o = true := by
  rw [inE_iff, inEK, fl_eq, List.contains_iff_mem, List.mem_map, List.mem_map]
  constructor
  · rintro ⟨j, hj, he⟩
    rw [← emb_nb hd] at he
    exact ⟨j, hj, emb_inj he⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, (emb_nb hd r c j).symm⟩

section GridSec2
variable {R C : ℕ} {τ : ℕ → ℕ → ℕ}

def cellsG (R C : ℕ) : Finset (ℕ × ℕ) := range R ×ˢ range C
def DcG (τ : ℕ → ℕ → ℕ) (j : ℕ × ℕ) : Finset Point := ((TT τ j.1 j.2).defs.map (emb j.1 j.2)).toFinset
def PcG (τ : ℕ → ℕ → ℕ) (j : ℕ × ℕ) : Finset Point := ((TT τ j.1 j.2).ports.map (emb j.1 j.2)).toFinset

theorem chkF (τ : ℕ → ℕ → ℕ) (r c : ℕ) : (∀ d ∈ (TT τ r c).defs, Valid d) ∧ (TT τ r c).defs.Nodup :=
  chk_facts (chk_all _)

theorem seenG (τ : ℕ → ℕ → ℕ) (r c : ℕ) (u : Point) :
    Seen (DcG τ) (r, c) u ↔ ∃ k ∈ NK (TT τ r c), u = emb r c k := by
  have hv := (chkF τ r c).1
  simp only [Seen, DcG, List.mem_toFinset, List.mem_map, NK, List.mem_append, List.mem_flatMap,
    mem_nbs]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨_, ⟨d, hd, rfl⟩, o, rfl⟩)
    · exact ⟨k, Or.inl hk, rfl⟩
    · exact ⟨nb d o, Or.inr ⟨d, hd, o, rfl⟩, (emb_nb (hv d hd) r c o).symm⟩
  · rintro ⟨k, hk | ⟨d, hd, o, rfl⟩, rfl⟩
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr ⟨_, ⟨d, hd, rfl⟩, o, emb_nb (hv d hd) r c o⟩

theorem memPcG (τ : ℕ → ℕ → ℕ) (r c : ℕ) (u : Point) :
    u ∈ PcG τ (r, c) ↔ ∃ k ∈ (TT τ r c).ports, u = emb r c k := by
  simp only [PcG, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

theorem port_of (τ : ℕ → ℕ → ℕ) (r c k : ℕ)
    (h : (∃ κ, (KK τ r c).kL = some κ ∧ k ∈ lportsK κ) ∨ (∃ κ, (KK τ r c).kR = some κ ∧ k ∈ rportsK κ) ∨
      (∃ κ, (KK τ r c).kB = some κ ∧ k ∈ bportsK κ) ∨ (∃ κ, (KK τ r c).kT = some κ ∧ k ∈ tportsK κ)) :
    emb r c k ∈ PcG τ (r, c) := by
  rw [memPcG]
  refine ⟨k, ?_, rfl⟩
  rw [(bandF' τ r c).ports, mem_portsOf]
  exact h

theorem glueHyp (G : GridHyp R C τ) : GlueHyp (cellsG R C) (DcG τ) (PcG τ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, c⟩ hj ⟨r', c'⟩ hj' hne u hs hs'
    simp only [cellsG, mem_product, mem_range] at hj hj'
    obtain ⟨k, hk, rfl⟩ := (seenG τ r c u).1 hs
    obtain ⟨k', hk', he⟩ := (seenG τ r' c' _).1 hs'
    rcases lt_trichotomy c c' with hlt | heq | hgt
    · obtain ⟨-, rfl, -, κ, h1, h2, h3, h4⟩ := overlapR G hj.1 hj'.2 hk hk' he hlt
      refine ⟨port_of τ _ _ _ (Or.inr (Or.inl ⟨κ, h1, h3⟩)), ?_⟩
      rw [he]; exact port_of τ _ _ _ (Or.inl ⟨κ, h2, h4⟩)
    · rcases lt_trichotomy r r' with hr | hr | hr
      · obtain ⟨-, -, κ, h1, h2, h3, h4⟩ := overlapT G hj'.1 hj.2 hk hk' he heq hr
        refine ⟨port_of τ _ _ _ (Or.inr (Or.inr (Or.inr ⟨κ, h1, h3⟩))), ?_⟩
        rw [he]; exact port_of τ _ _ _ (Or.inr (Or.inr (Or.inl ⟨κ, h2, h4⟩)))
      · exact absurd (by rw [hr, heq]) hne
      · obtain ⟨-, -, κ, h1, h2, h3, h4⟩ := overlapT G hj.1 hj'.2 hk' hk he.symm heq.symm hr
        refine ⟨port_of τ _ _ _ (Or.inr (Or.inr (Or.inl ⟨κ, h2, h4⟩))), ?_⟩
        rw [he]; exact port_of τ _ _ _ (Or.inr (Or.inr (Or.inr ⟨κ, h1, h3⟩)))
    · obtain ⟨-, rfl, -, κ, h1, h2, h3, h4⟩ := overlapR G hj'.1 hj.2 hk' hk he.symm hgt
      refine ⟨port_of τ _ _ _ (Or.inl ⟨κ, h2, h4⟩), ?_⟩
      rw [he]; exact port_of τ _ _ _ (Or.inr (Or.inl ⟨κ, h1, h3⟩))
  · rintro ⟨r, c⟩ - u hu hd
    obtain ⟨k, hk, rfl⟩ := (memPcG τ r c u).1 hu
    simp only [DcG, List.mem_toFinset, List.mem_map] at hd
    obtain ⟨d, hd, he⟩ := hd
    rw [emb_inj he] at hd
    exact (bandF' τ r c).pnd k hk hd
  · rintro ⟨r, c⟩ hj u hu
    simp only [cellsG, mem_product, mem_range] at hj
    obtain ⟨k, hk, rfl⟩ := (memPcG τ r c u).1 hu
    have BF := bandF' τ r c
    obtain ⟨a1, a2, -⟩ := BF.pt k (BF.pseen k hk)
    -- uniqueness helper: any cell having this port is within distance one
    have huq : ∀ i ∈ cellsG R C, emb r c k ∈ PcG τ i →
        ∃ k'', hN k + 96 * c = hN k'' + 96 * i.2 ∧ vN k + 96 * r = vN k'' + 96 * i.1 ∧
          hN k'' ≤ 97 ∧ vN k'' ≤ 97 := by
      rintro ⟨ri, ci⟩ - hi
      obtain ⟨k'', hk'', he⟩ := (memPcG τ ri ci _).1 hi
      obtain ⟨b1, b2, -⟩ := (bandF' τ ri ci).pt k'' ((bandF' τ ri ci).pseen k'' hk'')
      obtain ⟨e1, e2⟩ := emb_hv he
      exact ⟨k'', e1, e2, b1, b2⟩
    rw [BF.ports, mem_portsOf] at hk
    rcases hk with ⟨κ, hκ, hkp⟩ | ⟨κ, hκ, hkp⟩ | ⟨κ, hκ, hkp⟩ | ⟨κ, hκ, hkp⟩
    · -- left port
      have KF := kindF κ
      obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := by
        rcases c with _ | c0
        · rw [G.bL r hj.1] at hκ; exact absurd hκ (by simp)
        · exact ⟨c0, rfl⟩
      have hR : (KK τ r c0).kR = some κ := by rw [G.cH r c0 hj.1 hj.2]; exact hκ
      have hmem : k + 12288 ∈ rportsK κ := by
        rw [← KF.lr]; exact List.mem_map.2 ⟨k, hkp, rfl⟩
      have hlh := KF.lh k hkp
      have hlv := KF.lrv k (List.mem_append_left _ hkp)
      have heq : emb r (c0 + 1) k = emb r c0 (k + 12288) := by
        simp only [emb, Prod.mk.injEq]; constructor <;> omega
      refine ⟨(r, c0), by simp [cellsG]; omega, by simp, ?_, ?_⟩
      · rw [heq]; exact port_of τ _ _ _ (Or.inr (Or.inl ⟨κ, hR, hmem⟩))
      · intro i hi hpi
        obtain ⟨k'', e1, e2, b1, b2⟩ := huq i hi hpi
        obtain ⟨ri, ci⟩ := i
        simp only [Prod.mk.injEq] at e1 e2 ⊢
        omega
    · -- right port
      have KF := kindF κ
      have hc1 : c + 1 < C := by
        by_contra hcon
        have : c = C - 1 := by omega
        rw [this, G.bR r hj.1] at hκ; exact absurd hκ (by simp)
      have hL : (KK τ r (c + 1)).kL = some κ := by rw [← G.cH r c hj.1 hc1]; exact hκ
      have : k ∈ (lportsK κ).map (· + 12288) := by rw [KF.lr]; exact hkp
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 this
      have hlh := KF.rh _ hkp
      have hlv := KF.lrv _ (List.mem_append_right _ hkp)
      have heq : emb r c (l + 12288) = emb r (c + 1) l := by
        simp only [emb, Prod.mk.injEq]; push_cast; constructor <;> omega
      refine ⟨(r, c + 1), by simp [cellsG]; omega, by simp, ?_, ?_⟩
      · rw [heq]; exact port_of τ _ _ _ (Or.inl ⟨κ, hL, hl⟩)
      · intro i hi hpi
        obtain ⟨k'', e1, e2, b1, b2⟩ := huq i hi hpi
        obtain ⟨ri, ci⟩ := i
        simp only [Prod.mk.injEq] at e1 e2 ⊢
        omega
    · -- bottom port
      have KF := kindF κ
      obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + 1 := by
        rcases r with _ | r0
        · rw [G.bB c hj.2] at hκ; exact absurd hκ (by simp)
        · exact ⟨r0, rfl⟩
      have hT : (KK τ r0 c).kT = some κ := by rw [G.cV r0 c hj.1 hj.2]; exact hκ
      have hmem : k + 96 ∈ tportsK κ := by
        rw [← KF.bt]; exact List.mem_map.2 ⟨k, hkp, rfl⟩
      have hlh := KF.bv k hkp
      have hlv := KF.bth k (List.mem_append_left _ hkp)
      have heq : emb (r0 + 1) c k = emb r0 c (k + 96) := by
        simp only [emb, Prod.mk.injEq]; push_cast; simp only [hN, vN] at hlh hlv; constructor <;> omega
      refine ⟨(r0, c), by simp [cellsG]; omega, by simp, ?_, ?_⟩
      · rw [heq]; exact port_of τ _ _ _ (Or.inr (Or.inr (Or.inr ⟨κ, hT, hmem⟩)))
      · intro i hi hpi
        obtain ⟨k'', e1, e2, b1, b2⟩ := huq i hi hpi
        obtain ⟨ri, ci⟩ := i
        simp only [Prod.mk.injEq] at e1 e2 ⊢
        omega
    · -- top port
      have KF := kindF κ
      have hr1 : r + 1 < R := by
        by_contra hcon
        have : r = R - 1 := by omega
        rw [this, G.bT c hj.2] at hκ; exact absurd hκ (by simp)
      have hB : (KK τ (r + 1) c).kB = some κ := by rw [← G.cV r c hr1 hj.2]; exact hκ
      have : k ∈ (bportsK κ).map (· + 96) := by rw [KF.bt]; exact hkp
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 this
      have hlh := KF.bv l hl
      have hlv := KF.bth _ (List.mem_append_right _ hkp)
      have f1 : 96 ≤ vN (l + 96) := by simp only [vN] at hlh ⊢; omega
      have heq : emb r c (l + 96) = emb (r + 1) c l := by
        simp only [emb, Prod.mk.injEq]; push_cast; simp only [hN, vN] at hlh hlv; constructor <;> omega
      refine ⟨(r + 1, c), by simp [cellsG]; omega, by simp, ?_, ?_⟩
      · rw [heq]; exact port_of τ _ _ _ (Or.inr (Or.inr (Or.inl ⟨κ, hB, hl⟩)))
      · intro i hi hpi
        obtain ⟨k'', e1, e2, b1, b2⟩ := huq i hi hpi
        obtain ⟨ri, ci⟩ := i
        simp only [Prod.mk.injEq] at e1 e2 ⊢
        omega

end GridSec2

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Grid2

section S_Solutions_SC_Sem

namespace QECDecodingHardness.AllThree.SC

def lenO (S : ℕ → List ℕ) (o : Option ℕ) : ℕ := ((o.map S).getD []).length

def lkey (kd : Kd) : ℕ := match kd.kL with | some κ => (lportsK κ).getD 0 0 | none => 0
def rkey (kd : Kd) : ℕ := match kd.kR with | some κ => (rportsK κ).getD 0 0 | none => 0
def bkey (kd : Kd) : ℕ := match kd.kB with | some κ => (bportsK κ).getD 0 0 | none => 0
def tkey (kd : Kd) : ℕ := match kd.kT with | some κ => (tportsK κ).getD 0 0 | none => 0

def pR (kd : Kd) : ℕ := lenO lportsK kd.kL
def pB (kd : Kd) : ℕ := lenO lportsK kd.kL + lenO rportsK kd.kR
def pT (kd : Kd) : ℕ := lenO lportsK kd.kL + lenO rportsK kd.kR + lenO bportsK kd.kB

def posOK (i : ℕ) : Bool :=
  let kd := kdOf i
  let P := (tmOf i).ports
  (kd.kL.isNone || (Nat.blt 0 P.length && Nat.beq (P.getD 0 0) (lkey kd))) &&
  (kd.kR.isNone || (Nat.blt (pR kd) P.length && Nat.beq (P.getD (pR kd) 0) (rkey kd))) &&
  (kd.kB.isNone || (Nat.blt (pB kd) P.length && Nat.beq (P.getD (pB kd) 0) (bkey kd))) &&
  (kd.kT.isNone || (Nat.blt (pT kd) P.length && Nat.beq (P.getD (pT kd) 0) (tkey kd)))

def fwdOK (i : ℕ) : Bool :=
  (tmOf i).ach.all (fun v => semB i (v.getD 0 false) (v.getD (pR (kdOf i)) false)
    (v.getD (pB (kdOf i)) false) (v.getD (pT (kdOf i)) false)) && posOK i

def sideBit (x y z w : Bool) (k : ℕ) : Bool :=
  if hN k ≤ 4 then x else if 92 ≤ hN k then y else if vN k ≤ 4 then z else w

def allB4 (p : Bool → Bool → Bool → Bool → Bool) : Bool :=
  [false, true].all fun x => [false, true].all fun y => [false, true].all fun z =>
    [false, true].all fun w => p x y z w

theorem allB4_spec {p : Bool → Bool → Bool → Bool → Bool} (h : allB4 p = true) (x y z w : Bool) :
    p x y z w = true := by
  simp only [allB4, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at h
  exact h x (by cases x <;> simp) y (by cases y <;> simp) z (by cases z <;> simp) w (by cases w <;> simp)

def bwdOK (i : ℕ) : Bool :=
  allB4 fun x y z w => !semB i x y z w || memBL ((tmOf i).ports.map (sideBit x y z w)) (tmOf i).ach

def okK : Option ℕ → Bool
  | none => true
  | some κ => Nat.blt κ 3

def kdOK (i : ℕ) : Bool :=
  okK (kdOf i).kL && okK (kdOf i).kR && okK (kdOf i).kB && okK (kdOf i).kT

def kind2B (κ : ℕ) : Bool :=
  Nat.beq ((lportsK κ).getD 0 0 + 12288) ((rportsK κ).getD 0 0) &&
  Nat.beq ((bportsK κ).getD 0 0 + 96) ((tportsK κ).getD 0 0) &&
  memN ((lportsK κ).getD 0 0) (lportsK κ) && memN ((rportsK κ).getD 0 0) (rportsK κ) &&
  memN ((bportsK κ).getD 0 0) (bportsK κ) && memN ((tportsK κ).getD 0 0) (tportsK κ)

theorem kind2_0 : kind2B 0 = true := by decide +kernel
theorem kind2_1 : kind2B 1 = true := by decide +kernel
theorem kind2_2 : kind2B 2 = true := by decide +kernel

theorem semB_big (i : ℕ) (l r b t : Bool) : semB (i + 27) l r b t = true := by
  unfold semB; split_ifs <;> first | omega | rfl

theorem fwdOK_0 : fwdOK 0 = true := by decide +kernel
theorem fwdOK_1 : fwdOK 1 = true := by decide +kernel
theorem fwdOK_2 : fwdOK 2 = true := by decide +kernel
theorem fwdOK_3 : fwdOK 3 = true := by decide +kernel
theorem fwdOK_4 : fwdOK 4 = true := by decide +kernel
theorem fwdOK_5 : fwdOK 5 = true := by decide +kernel
theorem fwdOK_6 : fwdOK 6 = true := by decide +kernel
theorem fwdOK_7 : fwdOK 7 = true := by decide +kernel
theorem fwdOK_8 : fwdOK 8 = true := by decide +kernel
theorem fwdOK_9 : fwdOK 9 = true := by decide +kernel
theorem fwdOK_10 : fwdOK 10 = true := by decide +kernel
theorem fwdOK_11 : fwdOK 11 = true := by decide +kernel
theorem fwdOK_12 : fwdOK 12 = true := by decide +kernel
theorem fwdOK_13 : fwdOK 13 = true := by decide +kernel
theorem fwdOK_14 : fwdOK 14 = true := by decide +kernel
theorem fwdOK_15 : fwdOK 15 = true := by decide +kernel
theorem fwdOK_16 : fwdOK 16 = true := by decide +kernel
theorem fwdOK_17 : fwdOK 17 = true := by decide +kernel
theorem fwdOK_18 : fwdOK 18 = true := by decide +kernel
theorem fwdOK_19 : fwdOK 19 = true := by decide +kernel
theorem fwdOK_20 : fwdOK 20 = true := by decide +kernel
theorem fwdOK_21 : fwdOK 21 = true := by decide +kernel
theorem fwdOK_22 : fwdOK 22 = true := by decide +kernel
theorem fwdOK_23 : fwdOK 23 = true := by decide +kernel
theorem fwdOK_24 : fwdOK 24 = true := by decide +kernel
theorem fwdOK_25 : fwdOK 25 = true := by decide +kernel
theorem fwdOK_26 : fwdOK 26 = true := by decide +kernel
theorem fwdOK_all : ∀ i, fwdOK i = true
  | 0 => fwdOK_0
  | 1 => fwdOK_1
  | 2 => fwdOK_2
  | 3 => fwdOK_3
  | 4 => fwdOK_4
  | 5 => fwdOK_5
  | 6 => fwdOK_6
  | 7 => fwdOK_7
  | 8 => fwdOK_8
  | 9 => fwdOK_9
  | 10 => fwdOK_10
  | 11 => fwdOK_11
  | 12 => fwdOK_12
  | 13 => fwdOK_13
  | 14 => fwdOK_14
  | 15 => fwdOK_15
  | 16 => fwdOK_16
  | 17 => fwdOK_17
  | 18 => fwdOK_18
  | 19 => fwdOK_19
  | 20 => fwdOK_20
  | 21 => fwdOK_21
  | 22 => fwdOK_22
  | 23 => fwdOK_23
  | 24 => fwdOK_24
  | 25 => fwdOK_25
  | 26 => fwdOK_26
  | i + 27 => by
    have e1 : tmOf (i + 27) = ⟨[], [], [[]]⟩ := rfl
    have e2 : kdOf (i + 27) = ⟨none, none, none, none⟩ := rfl
    unfold fwdOK posOK; rw [e1, e2]; simp [semB_big]
theorem bwdOK_0 : bwdOK 0 = true := by decide +kernel
theorem bwdOK_1 : bwdOK 1 = true := by decide +kernel
theorem bwdOK_2 : bwdOK 2 = true := by decide +kernel
theorem bwdOK_3 : bwdOK 3 = true := by decide +kernel
theorem bwdOK_4 : bwdOK 4 = true := by decide +kernel
theorem bwdOK_5 : bwdOK 5 = true := by decide +kernel
theorem bwdOK_6 : bwdOK 6 = true := by decide +kernel
theorem bwdOK_7 : bwdOK 7 = true := by decide +kernel
theorem bwdOK_8 : bwdOK 8 = true := by decide +kernel
theorem bwdOK_9 : bwdOK 9 = true := by decide +kernel
theorem bwdOK_10 : bwdOK 10 = true := by decide +kernel
theorem bwdOK_11 : bwdOK 11 = true := by decide +kernel
theorem bwdOK_12 : bwdOK 12 = true := by decide +kernel
theorem bwdOK_13 : bwdOK 13 = true := by decide +kernel
theorem bwdOK_14 : bwdOK 14 = true := by decide +kernel
theorem bwdOK_15 : bwdOK 15 = true := by decide +kernel
theorem bwdOK_16 : bwdOK 16 = true := by decide +kernel
theorem bwdOK_17 : bwdOK 17 = true := by decide +kernel
theorem bwdOK_18 : bwdOK 18 = true := by decide +kernel
theorem bwdOK_19 : bwdOK 19 = true := by decide +kernel
theorem bwdOK_20 : bwdOK 20 = true := by decide +kernel
theorem bwdOK_21 : bwdOK 21 = true := by decide +kernel
theorem bwdOK_22 : bwdOK 22 = true := by decide +kernel
theorem bwdOK_23 : bwdOK 23 = true := by decide +kernel
theorem bwdOK_24 : bwdOK 24 = true := by decide +kernel
theorem bwdOK_25 : bwdOK 25 = true := by decide +kernel
theorem bwdOK_26 : bwdOK 26 = true := by decide +kernel
theorem bwdOK_all : ∀ i, bwdOK i = true
  | 0 => bwdOK_0
  | 1 => bwdOK_1
  | 2 => bwdOK_2
  | 3 => bwdOK_3
  | 4 => bwdOK_4
  | 5 => bwdOK_5
  | 6 => bwdOK_6
  | 7 => bwdOK_7
  | 8 => bwdOK_8
  | 9 => bwdOK_9
  | 10 => bwdOK_10
  | 11 => bwdOK_11
  | 12 => bwdOK_12
  | 13 => bwdOK_13
  | 14 => bwdOK_14
  | 15 => bwdOK_15
  | 16 => bwdOK_16
  | 17 => bwdOK_17
  | 18 => bwdOK_18
  | 19 => bwdOK_19
  | 20 => bwdOK_20
  | 21 => bwdOK_21
  | 22 => bwdOK_22
  | 23 => bwdOK_23
  | 24 => bwdOK_24
  | 25 => bwdOK_25
  | 26 => bwdOK_26
  | i + 27 => by
    have e1 : tmOf (i + 27) = ⟨[], [], [[]]⟩ := rfl
    have e2 : kdOf (i + 27) = ⟨none, none, none, none⟩ := rfl
    unfold bwdOK; rw [e1]; simp [allB4, semB_big, memBL, eqBL]
theorem kdOK_0 : kdOK 0 = true := by decide +kernel
theorem kdOK_1 : kdOK 1 = true := by decide +kernel
theorem kdOK_2 : kdOK 2 = true := by decide +kernel
theorem kdOK_3 : kdOK 3 = true := by decide +kernel
theorem kdOK_4 : kdOK 4 = true := by decide +kernel
theorem kdOK_5 : kdOK 5 = true := by decide +kernel
theorem kdOK_6 : kdOK 6 = true := by decide +kernel
theorem kdOK_7 : kdOK 7 = true := by decide +kernel
theorem kdOK_8 : kdOK 8 = true := by decide +kernel
theorem kdOK_9 : kdOK 9 = true := by decide +kernel
theorem kdOK_10 : kdOK 10 = true := by decide +kernel
theorem kdOK_11 : kdOK 11 = true := by decide +kernel
theorem kdOK_12 : kdOK 12 = true := by decide +kernel
theorem kdOK_13 : kdOK 13 = true := by decide +kernel
theorem kdOK_14 : kdOK 14 = true := by decide +kernel
theorem kdOK_15 : kdOK 15 = true := by decide +kernel
theorem kdOK_16 : kdOK 16 = true := by decide +kernel
theorem kdOK_17 : kdOK 17 = true := by decide +kernel
theorem kdOK_18 : kdOK 18 = true := by decide +kernel
theorem kdOK_19 : kdOK 19 = true := by decide +kernel
theorem kdOK_20 : kdOK 20 = true := by decide +kernel
theorem kdOK_21 : kdOK 21 = true := by decide +kernel
theorem kdOK_22 : kdOK 22 = true := by decide +kernel
theorem kdOK_23 : kdOK 23 = true := by decide +kernel
theorem kdOK_24 : kdOK 24 = true := by decide +kernel
theorem kdOK_25 : kdOK 25 = true := by decide +kernel
theorem kdOK_26 : kdOK 26 = true := by decide +kernel
theorem kdOK_all : ∀ i, kdOK i = true
  | 0 => kdOK_0
  | 1 => kdOK_1
  | 2 => kdOK_2
  | 3 => kdOK_3
  | 4 => kdOK_4
  | 5 => kdOK_5
  | 6 => kdOK_6
  | 7 => kdOK_7
  | 8 => kdOK_8
  | 9 => kdOK_9
  | 10 => kdOK_10
  | 11 => kdOK_11
  | 12 => kdOK_12
  | 13 => kdOK_13
  | 14 => kdOK_14
  | 15 => kdOK_15
  | 16 => kdOK_16
  | 17 => kdOK_17
  | 18 => kdOK_18
  | 19 => kdOK_19
  | 20 => kdOK_20
  | 21 => kdOK_21
  | 22 => kdOK_22
  | 23 => kdOK_23
  | 24 => kdOK_24
  | 25 => kdOK_25
  | 26 => kdOK_26
  | i + 27 => by
    have e1 : tmOf (i + 27) = ⟨[], [], [[]]⟩ := rfl
    have e2 : kdOf (i + 27) = ⟨none, none, none, none⟩ := rfl
    unfold kdOK; rw [e2]; rfl

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Sem

section S_Solutions_SC_Edge

namespace QECDecodingHardness.AllThree.SC

open Finset

theorem getD_map_lt {l : List ℕ} {n : ℕ} (f : ℕ → Bool) (h : n < l.length) :
    (l.map f).getD n false = f (l.getD n 0) := by
  simp [List.getD_eq_getElem?_getD, h]

theorem cell_fwd (i : ℕ) (f : ℕ → Bool) (h : (tmOf i).ports.map f ∈ (tmOf i).ach) :
    SemCell i (f (lkey (kdOf i))) (f (rkey (kdOf i))) (f (bkey (kdOf i))) (f (tkey (kdOf i))) := by
  have h1 := fwdOK_all i
  simp only [fwdOK, Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨hA, hP⟩ := h1
  have hs := hA _ h
  unfold posOK at hP
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at hP
  obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := hP
  refine ⟨_, _, _, _, hs, fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · rcases p1 with p | ⟨p, q⟩
    · simp [Option.isNone_iff_eq_none] at p; simp [p] at hk
    · rw [getD_map_lt f p, q]
  · rcases p2 with p | ⟨p, q⟩
    · simp [Option.isNone_iff_eq_none] at p; simp [p] at hk
    · rw [getD_map_lt f p, q]
  · rcases p3 with p | ⟨p, q⟩
    · simp [Option.isNone_iff_eq_none] at p; simp [p] at hk
    · rw [getD_map_lt f p, q]
  · rcases p4 with p | ⟨p, q⟩
    · simp [Option.isNone_iff_eq_none] at p; simp [p] at hk
    · rw [getD_map_lt f p, q]

theorem cell_bwd (i : ℕ) (x y z w : Bool) (h : semB i x y z w = true) :
    (tmOf i).ports.map (sideBit x y z w) ∈ (tmOf i).ach := by
  have := allB4_spec (bwdOK_all i) x y z w
  simp only [h, Bool.not_true, Bool.false_or] at this
  exact (memBL_iff _ _).1 this

def encK (r c : ℕ) (p : Point) : ℕ :=
  ((p.1 - 96 * (c : ℤ) - 4) * 128 + (p.2 - 96 * (r : ℤ) - 4)).toNat

theorem encK_emb (r c k : ℕ) : encK r c (emb r c k) = k := by
  unfold encK emb
  have := Nat.div_add_mod k 128
  omega

section Cell
variable (τ : ℕ → ℕ → ℕ)

theorem cntj_emb (r c u : ℕ) (ch : Point → Fin 8) :
    cntj (DcG τ) ch (r, c) (emb r c u) = cntK (TT τ r c).defs (ch ∘ emb r c) u := by
  obtain ⟨hv, hnd⟩ := chkF τ r c
  unfold cntj DcG
  rw [card_filter_map_toFinset _ _ (fun a b h => emb_inj h) hnd]
  unfold cntK
  apply List.countP_congr
  intro d hd
  simp only [decide_eq_true_eq, Function.comp, inE_emb (hv d hd)]

theorem cntj_out (r c : ℕ) (ch : Point → Fin 8) (u : Point) (hu : ∀ k, u ≠ emb r c k) :
    cntj (DcG τ) ch (r, c) u = 0 := by
  obtain ⟨hv, -⟩ := chkF τ r c
  unfold cntj DcG
  rw [card_eq_zero, filter_eq_empty_iff]
  intro d hd h
  simp only [List.mem_toFinset, List.mem_map] at hd
  obtain ⟨d', hd', rfl⟩ := hd
  obtain ⟨o, ho⟩ := inE_nb _ _ _ h
  rw [← emb_nb (hv d' hd')] at ho
  exact hu _ ho

theorem modbeq (x : ℕ) : (x % 2 == 1) = true ↔ Odd x := by
  rw [beq_iff_eq, Nat.odd_iff]

theorem cell_iff (r c : ℕ) (s : Point → Bool) :
    (∃ ch, LOKj (DcG τ) (PcG τ) ch (r, c) s) ↔
      (TT τ r c).ports.map (s ∘ emb r c) ∈ (TT τ r c).ach := by
  rw [← checkT_iff _ (chk_all _)]
  have hP : ∀ u, emb r c u ∈ PcG τ (r, c) ↔ u ∈ (TT τ r c).ports := by
    intro u; rw [memPcG]
    constructor
    · rintro ⟨k, hk, he⟩; rw [emb_inj he]; exact hk
    · intro h; exact ⟨u, h, rfl⟩
  constructor
  · rintro ⟨ch, hch⟩
    refine ⟨ch ∘ emb r c, fun u => ?_⟩
    have := hch (emb r c u)
    rw [cntj_emb, hP] at this
    rw [Bool.eq_iff_iff, modbeq, this, Bool.and_eq_true, List.contains_iff_mem]
    rfl
  · rintro ⟨chK, hch⟩
    refine ⟨fun p => chK (encK r c p), fun u => ?_⟩
    have hcomp : (fun p => chK (encK r c p)) ∘ emb r c = chK := by
      funext k; simp [encK_emb]
    by_cases hu : ∃ k, u = emb r c k
    · obtain ⟨k, rfl⟩ := hu
      rw [cntj_emb, hcomp, hP]
      have := hch k
      rw [Bool.eq_iff_iff, modbeq, Bool.and_eq_true, List.contains_iff_mem] at this
      exact this
    · push_neg at hu
      rw [cntj_out τ r c _ u hu]
      simp only [Nat.not_odd_zero, false_iff, not_and]
      intro hp
      obtain ⟨k, -, rfl⟩ := (memPcG τ r c u).1 hp
      exact absurd rfl (hu k)

end Cell

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Edge

section S_Solutions_SC_Edge2

namespace QECDecodingHardness.AllThree.SC

open Finset

section G
variable {R C : ℕ} {τ : ℕ → ℕ → ℕ}

theorem kd_lt {i : ℕ} :
    (∀ κ, (kdOf i).kL = some κ → κ < 3) ∧ (∀ κ, (kdOf i).kR = some κ → κ < 3) ∧
    (∀ κ, (kdOf i).kB = some κ → κ < 3) ∧ (∀ κ, (kdOf i).kT = some κ → κ < 3) := by
  have h := kdOK_all i
  simp only [kdOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun κ e => ?_, fun κ e => ?_, fun κ e => ?_, fun κ e => ?_⟩
  · rw [e] at h1; simpa [okK] using h1
  · rw [e] at h2; simpa [okK] using h2
  · rw [e] at h3; simpa [okK] using h3
  · rw [e] at h4; simpa [okK] using h4

theorem kind2 {κ : ℕ} (h : κ < 3) : kind2B κ = true := by
  interval_cases κ
  exacts [kind2_0, kind2_1, kind2_2]

theorem kind2F {κ : ℕ} (h : κ < 3) :
    (lportsK κ).getD 0 0 + 12288 = (rportsK κ).getD 0 0 ∧
    (bportsK κ).getD 0 0 + 96 = (tportsK κ).getD 0 0 ∧
    (lportsK κ).getD 0 0 ∈ lportsK κ ∧ (rportsK κ).getD 0 0 ∈ rportsK κ ∧
    (bportsK κ).getD 0 0 ∈ bportsK κ ∧ (tportsK κ).getD 0 0 ∈ tportsK κ := by
  have := kind2 h
  simp only [kind2B, Bool.and_eq_true, Nat.beq_eq, memN_iff] at this
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := this
  exact ⟨a, b, c, d, e, f⟩

theorem grid_fwd (G : GridHyp R C τ)
    (h : ∃ ch : Point → Fin 8, ∀ u, Even (((cellsG R C).biUnion (DcG τ)).filter
      (fun d => inE u d (ch d))).card) :
    ∃ hb vb : ℕ → ℕ → Bool, ∀ r < R, ∀ c < C,
      SemCell (τ r c) (hb r (c - 1)) (hb r c) (vb (r - 1) c) (vb r c) := by
  obtain ⟨s, hloc, hcons⟩ := (glue (glueHyp G)).1 h
  refine ⟨fun r c => s (r, c) (emb r c (rkey (KK τ r c))),
    fun r c => s (r, c) (emb r c (tkey (KK τ r c))), fun r hr c hc => ?_⟩
  have hj : (r, c) ∈ cellsG R C := by simp [cellsG]; omega
  obtain ⟨ch, hch⟩ := hloc (r, c) hj
  have hm := (cell_iff τ r c (s (r, c))).1 ⟨ch, hch⟩
  refine (cell_fwd (τ r c) _ hm).congr ?_ (fun _ => rfl) ?_ (fun _ => rfl)
  · intro hk
    obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := by
      rcases c with _ | c0
      · rw [G.bL r hr] at hκ; exact absurd hκ (by simp)
      · exact ⟨c0, rfl⟩
    have hR : (KK τ r c0).kR = some κ := by rw [G.cH r c0 hr hc]; exact hκ
    have hlt := kd_lt.1 κ hκ
    obtain ⟨e1, -, m1, m2, -, -⟩ := kind2F hlt
    have KF := kindF κ
    have hpt : emb r (c0 + 1) ((lportsK κ).getD 0 0) = emb r c0 ((rportsK κ).getD 0 0) := by
      rw [← e1]; simp only [emb, Prod.mk.injEq]; push_cast; constructor <;> omega
    have hp1 : emb r (c0 + 1) ((lportsK κ).getD 0 0) ∈ PcG τ (r, c0 + 1) :=
      port_of τ _ _ _ (Or.inl ⟨κ, hκ, m1⟩)
    have hp2 : emb r c0 ((rportsK κ).getD 0 0) ∈ PcG τ (r, c0) :=
      port_of τ _ _ _ (Or.inr (Or.inl ⟨κ, hR, m2⟩))
    have hj0 : (r, c0) ∈ cellsG R C := by simp [cellsG]; omega
    simp only [Function.comp, lkey, rkey, Nat.add_sub_cancel]
    simp only [KK] at hκ hR
    rw [hκ, hR]
    simp only
    rw [hpt] at hp1 ⊢
    exact hcons _ hj _ hj0 _ hp1 hp2
  · intro hk
    obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + 1 := by
      rcases r with _ | r0
      · rw [G.bB c hc] at hκ; exact absurd hκ (by simp)
      · exact ⟨r0, rfl⟩
    have hT : (KK τ r0 c).kT = some κ := by rw [G.cV r0 c hr hc]; exact hκ
    have hlt := kd_lt.2.2.1 κ hκ
    obtain ⟨-, e1, -, -, m1, m2⟩ := kind2F hlt
    have KF := kindF κ
    have hlm := KF.bv _ m1
    simp only [vN] at hlm
    have hpt : emb (r0 + 1) c ((bportsK κ).getD 0 0) = emb r0 c ((tportsK κ).getD 0 0) := by
      rw [← e1]; simp only [emb, Prod.mk.injEq]; push_cast; constructor <;> omega
    have hp1 : emb (r0 + 1) c ((bportsK κ).getD 0 0) ∈ PcG τ (r0 + 1, c) :=
      port_of τ _ _ _ (Or.inr (Or.inr (Or.inl ⟨κ, hκ, m1⟩)))
    have hp2 : emb r0 c ((tportsK κ).getD 0 0) ∈ PcG τ (r0, c) :=
      port_of τ _ _ _ (Or.inr (Or.inr (Or.inr ⟨κ, hT, m2⟩)))
    have hj0 : (r0, c) ∈ cellsG R C := by simp [cellsG]; omega
    simp only [Function.comp, bkey, tkey, Nat.add_sub_cancel]
    simp only [KK] at hκ hT
    rw [hκ, hT]
    simp only
    rw [hpt] at hp1 ⊢
    exact hcons _ hj _ hj0 _ hp1 hp2

theorem grid_bwd (G : GridHyp R C τ) (hb vb : ℕ → ℕ → Bool)
    (h : ∀ r < R, ∀ c < C, semB (τ r c) (hb r (c - 1)) (hb r c) (vb (r - 1) c) (vb r c) = true) :
    ∃ ch : Point → Fin 8, ∀ u, Even (((cellsG R C).biUnion (DcG τ)).filter
      (fun d => inE u d (ch d))).card := by
  refine (glue (glueHyp G)).2 ⟨fun j u => sideBit (hb j.1 (j.2 - 1)) (hb j.1 j.2) (vb (j.1 - 1) j.2)
    (vb j.1 j.2) (encK j.1 j.2 u), ?_, ?_⟩
  · rintro ⟨r, c⟩ hj
    simp only [cellsG, mem_product, mem_range] at hj
    rw [cell_iff]
    have : ((fun u => sideBit (hb r (c - 1)) (hb r c) (vb (r - 1) c) (vb r c) (encK r c u)) ∘ emb r c) =
        sideBit (hb r (c - 1)) (hb r c) (vb (r - 1) c) (vb r c) := by
      funext k; simp [encK_emb]
    simp only
    rw [this]
    exact cell_bwd _ _ _ _ _ (h r hj.1 c hj.2)
  · rintro ⟨r, c⟩ hj ⟨r', c'⟩ hj' u hu hu'
    simp only [cellsG, mem_product, mem_range] at hj hj'
    obtain ⟨k, hk, rfl⟩ := (memPcG τ r c u).1 hu
    obtain ⟨k', hk', he⟩ := (memPcG τ r' c' _).1 hu'
    have hkN := (bandF' τ r c).pseen k hk
    have hkN' := (bandF' τ r' c').pseen k' hk'
    simp only
    rw [encK_emb, he, encK_emb]
    rcases lt_trichotomy c c' with hlt | heq | hgt
    · obtain ⟨rfl, rfl, -, κ, -, -, h3, h4⟩ := overlapR G hj.1 hj'.2 hkN hkN' he hlt
      have KF := kindF κ
      have a1 := KF.rh k h3
      have a2 := KF.lh k' h4
      unfold sideBit
      rw [if_neg (by omega), if_pos a1, if_pos a2, Nat.add_sub_cancel]
    · subst heq
      rcases lt_trichotomy r r' with hr | hr | hr
      · obtain ⟨rfl, -, κ, -, -, h3, h4⟩ := overlapT G hj'.1 hj.2 hkN hkN' he rfl hr
        have KF := kindF κ
        have a1 := KF.tv k h3
        have a2 := KF.bv k' h4
        have a3 := KF.bth k (List.mem_append_right _ h3)
        have a4 := KF.bth k' (List.mem_append_left _ h4)
        unfold sideBit
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos a2, Nat.add_sub_cancel]
      · subst hr; rw [emb_inj he]
      · obtain ⟨rfl, -, κ, -, -, h3, h4⟩ := overlapT G hj.1 hj'.2 hkN' hkN he.symm rfl hr
        have KF := kindF κ
        have a1 := KF.tv k' h3
        have a2 := KF.bv k h4
        have a3 := KF.bth k' (List.mem_append_right _ h3)
        have a4 := KF.bth k (List.mem_append_left _ h4)
        unfold sideBit
        rw [if_neg (by omega), if_neg (by omega), if_pos a2, if_neg (by omega), if_neg (by omega),
          if_neg (by omega), Nat.add_sub_cancel]
    · obtain ⟨rfl, rfl, -, κ, -, -, h3, h4⟩ := overlapR G hj'.1 hj.2 hkN' hkN he.symm hgt
      have KF := kindF κ
      have a1 := KF.rh k' h3
      have a2 := KF.lh k h4
      unfold sideBit
      rw [if_pos a2, if_neg (by omega), if_pos a1, Nat.add_sub_cancel]

end G

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Edge2

section S_Solutions_SC_Core

namespace QECDecodingHardness.AllThree.SC

open Finset PricingWithTips

theorem pos_of_lt_pow {s n : ℕ} (h : s < n ^ 3) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0] at h; simp at h
  · exact h0

def presI (I : ThreeDMInstance) (s : ℕ) : Bool :=
  if h : s < I.1 ^ 3 then
    I.2 ⟨s / I.1 / I.1 % I.1, Nat.mod_lt _ (pos_of_lt_pow h)⟩ ⟨s / I.1 % I.1, Nat.mod_lt _ (pos_of_lt_pow h)⟩
      ⟨s % I.1, Nat.mod_lt _ (pos_of_lt_pow h)⟩
  else false

theorem E_congr (I : ThreeDMInstance) {x y z a b d : Fin I.1} (h1 : x.val = a.val) (h2 : y.val = b.val)
    (h3 : z.val = d.val) : I.2 x y z = I.2 a b d := by
  rw [Fin.ext h1, Fin.ext h2, Fin.ext h3]

def XI (n F s : ℕ) : ℕ := if F = 0 then s / n / n % n else if F = 1 then s / n % n else s % n

theorem XI_lt {n : ℕ} (hn : 1 ≤ n) (F s : ℕ) : XI n F s < n := by
  unfold XI; split_ifs <;> exact Nat.mod_lt _ (by omega)

def famOf (F : ℕ) : Fam := if F = 0 then .A else if F = 1 then .B else .C

theorem famOf_surj (G : Fam) : ∃ F < 3, famOf F = G := by
  cases G
  · exact ⟨0, by norm_num, rfl⟩
  · exact ⟨1, by norm_num, rfl⟩
  · exact ⟨2, by norm_num, rfl⟩

theorem slot_facts (I : ThreeDMInstance) {p : Slot} (hp : p ∈ slotsOf I) :
    p.1 < I.1 ^ 3 ∧ presI I p.1 = true ∧ ∀ F, XI I.1 F p.1 = elem (famOf F) p := by
  obtain ⟨a, s, d, he, rfl⟩ := (mem_slotsOf I p).1 hp
  have hlt := slotIdx_lt I.1 a s d a.2 s.2 d.2
  obtain ⟨h1, h2, h3⟩ := slotIdx_digits I.1 a s d s.2 d.2
  refine ⟨hlt, ?_, fun F => ?_⟩
  · simp only [presI, dif_pos hlt]
    rw [E_congr I (a := a) (b := s) (d := d) (by simp only; rw [h3, Nat.mod_eq_of_lt a.2]) h2 h1]
    exact he
  · unfold XI famOf
    split_ifs
    · simp only [elem]; rw [h3, Nat.mod_eq_of_lt a.2]
    · exact h2
    · exact h1

theorem slot_of (I : ThreeDMInstance) {s : ℕ} (hs : s < I.1 ^ 3) (hp : presI I s = true) :
    (s, s / I.1 / I.1 % I.1, s / I.1 % I.1, s % I.1) ∈ slotsOf I := by
  have hn : 0 < I.1 := by
    rcases Nat.eq_zero_or_pos I.1 with h0 | h0
    · rw [h0] at hs; simp at hs
    · exact h0
  rw [mem_slotsOf]
  refine ⟨⟨s / I.1 / I.1 % I.1, Nat.mod_lt _ hn⟩, ⟨s / I.1 % I.1, Nat.mod_lt _ hn⟩,
    ⟨s % I.1, Nat.mod_lt _ hn⟩, ?_, ?_⟩
  · simp only [presI, dif_pos hs] at hp; exact hp
  · simp only [Prod.mk.injEq, and_true]
    have hq : s / I.1 / I.1 < I.1 := by
      rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
      calc s < I.1 ^ 3 := hs
        _ = I.1 * (I.1 * I.1) := by ring
    rw [Nat.mod_eq_of_lt hq]
    have e1 := Nat.div_add_mod s I.1
    have e2 := Nat.div_add_mod (s / I.1) I.1
    unfold slotIdx
    nlinarith

theorem ecy_iff (I : ThreeDMInstance) (hn : 1 ≤ I.1) :
    ThreeDMYes I ↔ ∃ Y : ℕ → Prop,
      (∀ F < 3, ∀ e < I.1, ∃ s, Y s ∧ s < I.1 ^ 3 ∧ presI I s = true ∧ XI I.1 F s = e) ∧
      (∀ F < 3, ∀ s s', Y s → s < I.1 ^ 3 → presI I s = true → Y s' → s' < I.1 ^ 3 →
        presI I s' = true → XI I.1 F s = XI I.1 F s' → s = s') := by
  classical
  rw [← ec_iff_3dm]
  constructor
  · rintro ⟨U, EC⟩
    refine ⟨fun s => ∃ p ∈ U, p.1 = s, fun F hF e he => ?_, fun F hF s s' hY hs hps hY' hs' hps' hX => ?_⟩
    · obtain ⟨p, hp, hpe⟩ := EC.cov (famOf F) e he
      obtain ⟨f1, f2, f3⟩ := slot_facts I (EC.sub hp)
      exact ⟨p.1, ⟨p, hp, rfl⟩, f1, f2, by rw [f3]; exact hpe⟩
    · obtain ⟨p, hp, rfl⟩ := hY
      obtain ⟨p', hp', rfl⟩ := hY'
      have := (slot_facts I (EC.sub hp)).2.2 F
      have := (slot_facts I (EC.sub hp')).2.2 F
      rw [EC.uniq (famOf F) p hp p' hp' (by simp_all)]
  · rintro ⟨Y, hcov, huniq⟩
    refine ⟨(slotsOf I).filter (fun p => Y p.1), filter_subset _ _, fun G e he => ?_,
      fun G p hp p' hp' h => ?_⟩
    · obtain ⟨F, hF, rfl⟩ := famOf_surj G
      obtain ⟨s, hY, hs, hps, hX⟩ := hcov F hF e he
      have hm := slot_of I hs hps
      refine ⟨_, mem_filter.2 ⟨hm, hY⟩, ?_⟩
      rw [← (slot_facts I hm).2.2 F]; exact hX
    · obtain ⟨F, hF, rfl⟩ := famOf_surj G
      rw [mem_filter] at hp hp'
      obtain ⟨f1, f2, f3⟩ := slot_facts I hp.1
      obtain ⟨g1, g2, g3⟩ := slot_facts I hp'.1
      have hs := huniq F hF _ _ hp.2 f1 f2 hp'.2 g1 g2 (by rw [f3, g3]; exact h)
      obtain ⟨a, b, d, -, rfl⟩ := (mem_slotsOf I p).1 hp.1
      obtain ⟨a', b', d', -, rfl⟩ := (mem_slotsOf I p').1 hp'.1
      simp only at hs
      obtain ⟨h1, h2, h3⟩ := slotIdx_digits I.1 a b d b.2 d.2
      obtain ⟨h1', h2', h3'⟩ := slotIdx_digits I.1 a' b' d' b'.2 d'.2
      rw [hs] at h1 h2 h3
      rw [hs, ← h1, ← h2, ← h3, h1', h2', h3']

def tauI (I : ThreeDMInstance) : ℕ → ℕ → ℕ := tau I.1 (I.1 ^ 3) (presI I) (XI I.1)

def DI (I : ThreeDMInstance) : Finset Point :=
  (cellsG (3 * I.1 + 1) (3 * I.1 ^ 3 + 2)).biUnion (DcG (tauI I))

theorem sc_core (I : ThreeDMInstance) (hn : 1 ≤ I.1) :
    (∃ ch : Point → Fin 8, ∀ u, Even ((DI I).filter (fun d => inE u d (ch d))).card) ↔
      ThreeDMYes I := by
  classical
  have hX := XI_lt hn
  have G := gridHyp_tau (N := I.1 ^ 3) (pres := presI I) hn hX
  rw [ecy_iff I hn]
  constructor
  · intro h
    obtain ⟨hb, vb, H⟩ := grid_fwd G h
    obtain ⟨hcov, huniq⟩ := comb_fwd hn hX hb vb H
    refine ⟨fun s => vb 0 (3 * s + 1) = true, fun F hF e he => ?_, fun F hF s s' hY hs hps hY' hs' hps' hX' =>
      huniq F hF s s' hs hps hY hs' hps' hY' hX'⟩
    obtain ⟨s, hs, hps, hv, hXe⟩ := hcov F hF e he
    exact ⟨s, hv, hs, hps, hXe⟩
  · rintro ⟨Y, hcov, huniq⟩
    let Yb : ℕ → Bool := fun s => decide (Y s ∧ s < I.1 ^ 3 ∧ presI I s = true)
    have hsem := comb_bwd (N := I.1 ^ 3) (pres := presI I) hn hX Yb
      (fun s h => by simp only [Yb, decide_eq_true_eq] at h; exact h.2)
      (fun F hF e he => by
        obtain ⟨s, h1, h2, h3, h4⟩ := hcov F hF e he
        exact ⟨s, by simp [Yb, h1, h2, h3], h4⟩)
      (fun F hF s s' h h' hx => by
        simp only [Yb, decide_eq_true_eq] at h h'
        exact huniq F hF s s' h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2 hx)
    exact grid_bwd G _ (fun _ c => Yb ((c - 1) / 3)) hsem

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Core

section S_Solutions_SC_Main

namespace QECDecodingHardness.AllThree.SC

open Finset PricingWithTips

def parB (T : Tm) : Bool := T.defs.all (fun d => Nat.beq (d / 128 % 2) (d % 128 % 2))

theorem par_0 : parB (tmOf 0) = true := by decide +kernel
theorem par_1 : parB (tmOf 1) = true := by decide +kernel
theorem par_2 : parB (tmOf 2) = true := by decide +kernel
theorem par_3 : parB (tmOf 3) = true := by decide +kernel
theorem par_4 : parB (tmOf 4) = true := by decide +kernel
theorem par_5 : parB (tmOf 5) = true := by decide +kernel
theorem par_6 : parB (tmOf 6) = true := by decide +kernel
theorem par_7 : parB (tmOf 7) = true := by decide +kernel
theorem par_8 : parB (tmOf 8) = true := by decide +kernel
theorem par_9 : parB (tmOf 9) = true := by decide +kernel
theorem par_10 : parB (tmOf 10) = true := by decide +kernel
theorem par_11 : parB (tmOf 11) = true := by decide +kernel
theorem par_12 : parB (tmOf 12) = true := by decide +kernel
theorem par_13 : parB (tmOf 13) = true := by decide +kernel
theorem par_14 : parB (tmOf 14) = true := by decide +kernel
theorem par_15 : parB (tmOf 15) = true := by decide +kernel
theorem par_16 : parB (tmOf 16) = true := by decide +kernel
theorem par_17 : parB (tmOf 17) = true := by decide +kernel
theorem par_18 : parB (tmOf 18) = true := by decide +kernel
theorem par_19 : parB (tmOf 19) = true := by decide +kernel
theorem par_20 : parB (tmOf 20) = true := by decide +kernel
theorem par_21 : parB (tmOf 21) = true := by decide +kernel
theorem par_22 : parB (tmOf 22) = true := by decide +kernel
theorem par_23 : parB (tmOf 23) = true := by decide +kernel
theorem par_24 : parB (tmOf 24) = true := by decide +kernel
theorem par_25 : parB (tmOf 25) = true := by decide +kernel
theorem par_26 : parB (tmOf 26) = true := by decide +kernel
theorem par_all : ∀ i, parB (tmOf i) = true
  | 0 => par_0
  | 1 => par_1
  | 2 => par_2
  | 3 => par_3
  | 4 => par_4
  | 5 => par_5
  | 6 => par_6
  | 7 => par_7
  | 8 => par_8
  | 9 => par_9
  | 10 => par_10
  | 11 => par_11
  | 12 => par_12
  | 13 => par_13
  | 14 => par_14
  | 15 => par_15
  | 16 => par_16
  | 17 => par_17
  | 18 => par_18
  | 19 => par_19
  | 20 => par_20
  | 21 => par_21
  | 22 => par_22
  | 23 => par_23
  | 24 => par_24
  | 25 => par_25
  | 26 => par_26
  | _ + 27 => rfl

def KI (I : ThreeDMInstance) : ℕ := 48 * (3 * I.1 ^ 3 + 2) + 48 * (3 * I.1 + 1) + 9

def LI (I : ThreeDMInstance) : ℕ := KI I + 1

theorem chk_of_pt (L : ℕ) (p : Point) (h1 : 4 ≤ p.1) (h2 : 4 ≤ p.2) (h3 : p.1 + 4 ≤ 2 * (L : ℤ))
    (h4 : p.2 + 4 ≤ 2 * (L : ℤ)) (hp : p.1 % 2 = p.2 % 2) : ∃ c ∈ scChecks L, chkD c = p := by
  obtain ⟨x, y⟩ := p
  simp only at h1 h2 h3 h4 hp
  rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · refine ⟨.inl ((x / 2).toNat, (y / 2).toNat), ?_, ?_⟩
    · simp only [scChecks, List.mem_append, List.mem_map, surfaceXChecks, squareVertices,
        List.mem_filter, List.mem_flatMap, List.mem_range, decide_eq_true_eq]
      left
      refine ⟨_, ⟨⟨(x / 2).toNat, by omega, (y / 2).toNat, by omega, rfl⟩, by omega, by omega⟩, rfl⟩
    · simp only [chkD, Prod.mk.injEq]; omega
  · refine ⟨.inr ((x / 2).toNat, (y / 2).toNat), ?_, ?_⟩
    · simp only [scChecks, List.mem_append, List.mem_map, surfaceZChecks,
        List.mem_flatMap, List.mem_range]
      right
      refine ⟨_, ⟨(x / 2).toNat, by omega, (y / 2).toNat, by omega, rfl⟩, rfl⟩
    · simp only [chkD, Prod.mk.injEq]; omega

theorem q_of_pt (L : ℕ) (p : Point) (h1 : 4 ≤ p.1) (h2 : 4 ≤ p.2) (h3 : p.1 + 4 ≤ 2 * (L : ℤ))
    (h4 : p.2 + 4 ≤ 2 * (L : ℤ)) (hp : p.1 % 2 ≠ p.2 % 2) : ∃ e ∈ surfaceQubits L, edgeD e = p := by
  obtain ⟨x, y⟩ := p
  simp only at h1 h2 h3 h4 hp
  rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · refine ⟨(true, ((x / 2).toNat, (y / 2).toNat)), ?_, ?_⟩
    · simp only [surfaceQubits, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
      right
      refine ⟨(x / 2).toNat, by omega, ?_⟩
      rw [if_pos (by omega)]
      exact List.mem_map.2 ⟨(y / 2).toNat, List.mem_range.2 (by omega), rfl⟩
    · simp only [edgeD, if_true, Prod.mk.injEq]; omega
  · refine ⟨(false, ((x / 2).toNat, (y / 2).toNat)), ?_, ?_⟩
    · simp only [surfaceQubits, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
      left
      exact ⟨(x / 2).toNat, by omega, (y / 2).toNat, by omega, rfl⟩
    · simp only [edgeD, Bool.false_eq_true, if_false, Prod.mk.injEq]; omega

theorem surfaceQubits_nodup (L : ℕ) : (surfaceQubits L).Nodup := by
  unfold surfaceQubits
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun x _ => (List.nodup_range).map (fun a b h => by simpa using h), ?_⟩
    refine List.Pairwise.imp (fun {a b} hab => ?_) (List.nodup_range)
    simp only [Function.onFun]
    rw [List.disjoint_left]
    simp only [List.mem_map, List.mem_range]
    rintro _ ⟨y, -, rfl⟩ ⟨y', -, h⟩
    simp only [Prod.mk.injEq] at h
    exact hab h.2.1.symm
  · rw [List.nodup_flatMap]
    refine ⟨fun x _ => ?_, ?_⟩
    · split_ifs
      · exact (List.nodup_range).map (fun a b h => by simpa using h)
      · exact List.nodup_nil
    refine List.Pairwise.imp (fun {a b} hab => ?_) (List.nodup_range)
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro e h1 h2
    split_ifs at h1 h2 <;> simp only [List.mem_map, List.mem_range, List.not_mem_nil] at h1 h2
    obtain ⟨y, -, rfl⟩ := h1
    obtain ⟨y', -, h⟩ := h2
    simp only [Prod.mk.injEq] at h
    exact hab h.2.1.symm
  · intro a ha b hb hab
    subst hab
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at ha hb
    obtain ⟨x, -, y, -, rfl⟩ := ha
    obtain ⟨x', -, hb⟩ := hb
    split_ifs at hb <;> simp only [List.mem_map, List.mem_range, List.not_mem_nil] at hb
    obtain ⟨y', -, h⟩ := hb
    simp at h

theorem DI_pt (I : ThreeDMInstance) {d : Point} (hd : d ∈ DI I) :
    6 ≤ d.1 ∧ 6 ≤ d.2 ∧ d.1 + 8 ≤ 2 * (LI I : ℤ) ∧ d.2 + 8 ≤ 2 * (LI I : ℤ) ∧ d.1 % 2 = d.2 % 2 := by
  unfold DI at hd
  rw [mem_biUnion] at hd
  obtain ⟨⟨r, c⟩, hj, hd⟩ := hd
  simp only [cellsG, mem_product, mem_range] at hj
  simp only [DcG, List.mem_toFinset, List.mem_map] at hd
  obtain ⟨k, hk, rfl⟩ := hd
  have BF := bandF' (tauI I) r c
  obtain ⟨a1, a2, a3, a4⟩ := BF.defIn k hk
  have hp := par_all (tauI I r c)
  simp only [parB, List.all_eq_true, Nat.beq_eq] at hp
  have hp' := hp k hk
  unfold TT at hk
  simp only [hN, vN] at a1 a2 a3 a4
  unfold emb LI KI
  have : (r : ℤ) ≤ 3 * I.1 := by exact_mod_cast (by omega : r ≤ 3 * I.1)
  have : (c : ℤ) ≤ 3 * I.1 ^ 3 + 1 := by exact_mod_cast (by omega : c ≤ 3 * I.1 ^ 3 + 1)
  push_cast
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem DI_zero (I : ThreeDMInstance) (h0 : I.1 = 0) : DI I = ∅ := by
  ext d
  simp only [Finset.notMem_empty, iff_false]
  intro hd
  unfold DI at hd
  rw [mem_biUnion] at hd
  obtain ⟨⟨r, c⟩, hj, hd⟩ := hd
  simp only [cellsG, mem_product, mem_range, h0] at hj
  have hr : r = 0 := by omega
  subst hr
  have : ¬ colP (I.1 ^ 3) (presI I) c := by
    rintro ⟨h1, h2, -⟩; rw [h0] at h2; simp at h2; omega
  simp only [DcG, tauI, TT] at hd
  rw [tau_r0_nocol this, show (tmOf 27).defs = [] from rfl] at hd
  simp at hd

theorem DI_iso (I : ThreeDMInstance) (hn : 1 ≤ I.1) : Iso (DI I) := by
  have G := gridHyp_tau (N := I.1 ^ 3) (pres := presI I) hn (XI_lt hn)
  refine (glueHyp G).iso (fun ⟨r, c⟩ _ => ?_)
  intro d hd o hn'
  simp only [DcG, List.mem_toFinset, List.mem_map] at hd hn'
  obtain ⟨k, hk, rfl⟩ := hd
  obtain ⟨k', hk', he⟩ := hn'
  obtain ⟨hv, -⟩ := chkF (tauI I) r c
  rw [← emb_nb (hv k hk)] at he
  rw [emb_inj he] at hk'
  exact (bandF' (tauI I) r c).iso k hk _ ((mem_nbs _ _).2 ⟨o, rfl⟩) hk'

theorem sc_decode_iff (I : ThreeDMInstance) :
    (∃ e : Error (surfaceCodeXYZ (LI I)), Allowed _ e ∧ syndrome _ e = synSC (LI I) (DI I) ∧
      errorWeight e ≤ (DI I).card) ↔ ThreeDMYes I := by
  rcases Nat.eq_zero_or_pos I.1 with h0 | hn
  · have hD := DI_zero I h0
    refine iff_of_true ?_ ?_
    · refine ⟨fun _ => 0, Or.inl rfl, ?_, ?_⟩
      · funext c
        simp [syndrome, synSC, hD]
      · simp [errorWeight, errorSupport]
    · obtain ⟨n, E⟩ := I
      simp only at h0
      subst h0
      exact ⟨⟨fun b => b.elim0, fun b => b.elim0, fun b => b.elim0⟩, fun b => b.elim0,
        fun b => b.elim0⟩
  · rw [sc_bridge (LI I) (DI I) (DI_iso I hn) (fun d hd => ?_) (fun d hd o => ?_) (fun d hd o => ?_)
      (surfaceQubits_nodup _)]
    · exact sc_core I hn
    · obtain ⟨a1, a2, a3, a4, a5⟩ := DI_pt I hd
      exact chk_of_pt _ _ (by omega) (by omega) (by omega) (by omega) a5
    · obtain ⟨a1, a2, a3, a4, a5⟩ := DI_pt I hd
      rcases dirO_cases o with e | e | e | e <;>
        exact q_of_pt _ _ (by simp only [qOf, e]; omega) (by simp only [qOf, e]; omega)
          (by simp only [qOf, e]; omega) (by simp only [qOf, e]; omega) (by simp only [qOf, e]; omega)
    · obtain ⟨a1, a2, a3, a4, a5⟩ := DI_pt I hd
      fin_cases o <;>
        exact chk_of_pt _ _ (by simp [nbP, rB]; omega) (by simp [nbP, rB]; omega)
          (by simp [nbP, rB]; omega) (by simp [nbP, rB]; omega) (by simp [nbP, rB]; omega)

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Main

section S_Solutions_QEC_PolyBase

open OAI.MetricKMedian.Binary.Automatic

namespace QECDecodingHardness.AllThree

section PolyHelpers

variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

@[fun_prop] theorem poly_decide_and {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Poly (fun x => decide (p x))) (hq : Poly (fun x => decide (q x))) :
    Poly (fun x => decide (p x ∧ q x)) := by
  have := Poly.comp Poly.bool_and (Poly.pair hp hq)
  simpa only [Bool.decide_and] using this

@[fun_prop] theorem poly_decide_or {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Poly (fun x => decide (p x))) (hq : Poly (fun x => decide (q x))) :
    Poly (fun x => decide (p x ∨ q x)) := by
  have := Poly.comp Poly.bool_or (Poly.pair hp hq)
  simpa only [Bool.decide_or] using this

@[fun_prop] theorem poly_decide_not {p : α → Prop} [DecidablePred p]
    (hp : Poly (fun x => decide (p x))) : Poly (fun x => decide (¬ p x)) := by
  have := Poly.comp Poly.bool_not hp
  simpa only [decide_not] using this

@[fun_prop] theorem poly_bool_eq {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x = g x)) := by
  have h : (fun x => decide (f x = g x)) = fun x => (f x && g x) || (!f x && !g x) := by
    funext x; cases f x <;> cases g x <;> rfl
  rw [h]; fun_prop

@[fun_prop] theorem poly_prod_eq [DecidableEq β] [DecidableEq γ] {f g : α → β × γ}
    (h1 : Poly (fun x => decide ((f x).1 = (g x).1)))
    (h2 : Poly (fun x => decide ((f x).2 = (g x).2))) :
    Poly (fun x => decide (f x = g x)) := by
  have := Poly.comp Poly.bool_and (Poly.pair h1 h2)
  simpa only [Prod.ext_iff, Bool.decide_and] using this

@[fun_prop] theorem poly_list_drop [Inhabited β] : Poly (fun x : List β × ℕ => x.1.drop x.2) :=
  ⟨OAI.MetricKMedian.Binary.PolyProgram.listDrop enc default⟩

@[fun_prop] theorem poly_list_drop_comp [Inhabited β] {f : α → List β} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => (f x).drop (g x)) :=
  Poly.comp poly_list_drop (Poly.pair hf hg)

@[fun_prop] theorem poly_length_comp [Inhabited β] {f : α → List β} (hf : Poly f) :
    Poly (fun x => (f x).length) := Poly.comp Poly.list_length hf

@[fun_prop] theorem poly_isEmpty_comp {f : α → List β} (hf : Poly f) :
    Poly (fun x => (f x).isEmpty) := Poly.comp Poly.list_empty hf

@[fun_prop] theorem poly_append_comp [Inhabited β] {f g : α → List β} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x ++ g x) := Poly.comp Poly.list_append (Poly.pair hf hg)

@[fun_prop] theorem poly_cons_comp {f : α → β} {g : α → List β} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x :: g x) := Poly.comp Poly.list_cons (Poly.pair hf hg)

@[fun_prop] theorem poly_nat_add {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := Poly.comp Poly.nat_add (Poly.pair hf hg)

@[fun_prop] theorem poly_nat_sub {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x - g x) := Poly.comp Poly.nat_sub (Poly.pair hf hg)

@[fun_prop] theorem poly_nat_mul {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := Poly.comp Poly.nat_mul (Poly.pair hf hg)

@[fun_prop] theorem poly_bool_and {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x && g x) := Poly.comp Poly.bool_and (Poly.pair hf hg)

@[fun_prop] theorem poly_bool_or {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x || g x) := Poly.comp Poly.bool_or (Poly.pair hf hg)

@[fun_prop] theorem poly_bool_not {f : α → Bool} (hf : Poly f) :
    Poly (fun x => !f x) := Poly.comp Poly.bool_not hf

end PolyHelpers

def rangeB (B : List Bool) (m : ℕ) : List ℕ := (List.range B.length).filter (fun i => decide (i < m))

theorem rangeB_poly0 : Poly (fun x : List Bool × ℕ => rangeB x.1 x.2) := by
  unfold rangeB
  exact Poly.list_filter (f := fun (x : List Bool × ℕ) (i : ℕ) => decide (i < x.2))
    (as := fun x => List.range x.1.length) (by fun_prop)
    (Poly.comp (f := fun xs : List Bool => List.range xs.length) (g := Prod.fst)
      Poly.list_indices Poly.fst)

@[fun_prop] theorem rangeB_poly {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => rangeB (f x) (g x)) :=
  Poly.comp rangeB_poly0 (Poly.pair hf hg)

theorem range_filter_lt (m : ℕ) : ∀ k, m ≤ k →
    (List.range k).filter (fun i => decide (i < m)) = List.range m := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact List.filter_eq_self.2 (fun i hi => by simpa using List.mem_range.1 hi)
  | succ k hk ih =>
    rw [List.range_succ, List.filter_append, ih]
    simp; omega

theorem rangeB_eq {B : List Bool} {m : ℕ} (h : m ≤ B.length) : rangeB B m = List.range m :=
  range_filter_lt m B.length h

-- test
def testInc (x : (ℕ × ℕ) × Bool × ℕ) : Bool :=
  decide (x.1.1 = x.2.2 ∧ (x.2.1 = true ∨ x.1.2 + 1 = x.2.2)) && decide (x.1 = (3, x.2.2))

example : Poly testInc := by unfold testInc; fun_prop

end QECDecodingHardness.AllThree

end S_Solutions_QEC_PolyBase

section S_Solutions_SC_EncL

namespace QECDecodingHardness.AllThree.SC

open Finset PricingWithTips

def xChecksR (R : ℕ → List ℕ) (L : ℕ) : List (ℕ × ℕ) :=
  ((R (L + 1)).flatMap (fun x => (R (L + 1)).map (fun y => (x, y)))).filter
    (fun v => decide (0 < v.1 ∧ v.1 < L))

def zChecksR (R : ℕ → List ℕ) (L : ℕ) : List (ℕ × ℕ) :=
  (R L).flatMap (fun x => (R L).map (fun y => (x, y)))

def checksR (R : ℕ → List ℕ) (L : ℕ) : List (Bool × ℕ × ℕ) :=
  (xChecksR R L).map (fun v => (false, v)) ++ (zChecksR R L).map (fun f => (true, f))

def qubitsR (R : ℕ → List ℕ) (L : ℕ) : List (Bool × ℕ × ℕ) :=
  ((R L).flatMap (fun x => (R (L + 1)).map (fun y => (false, (x, y))))) ++
  ((R (L + 1)).flatMap (fun x => if 0 < x ∧ x < L then (R L).map (fun y => (true, (x, y))) else []))

def toC (c : Bool × ℕ × ℕ) : SquareVertex ⊕ SquareFace := if c.1 then .inr c.2 else .inl c.2

theorem qubitsR_eq (L : ℕ) : qubitsR List.range L = surfaceQubits L := rfl

theorem checksR_map (L : ℕ) : (checksR List.range L).map toC = scChecks L := by
  unfold checksR scChecks
  rw [List.map_append, List.map_map, List.map_map]
  rfl

def eqP (p q : ℕ × ℕ) : Bool := decide (p.1 = q.1) && decide (p.2 = q.2)

def memP (p : ℕ × ℕ) (l : List (ℕ × ℕ)) : Bool := !(l.filter (fun q => eqP q p)).isEmpty

theorem eqP_iff (p q : ℕ × ℕ) : eqP p q = true ↔ p = q := by
  simp [eqP, Prod.ext_iff]

theorem memP_eq (p : ℕ × ℕ) (l : List (ℕ × ℕ)) : memP p l = decide (p ∈ l) := by
  unfold memP
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, List.filter_eq_nil_iff,
    eqP_iff, not_forall, not_not, exists_prop, decide_eq_true_eq]
  constructor
  · rintro ⟨q, h, rfl⟩; exact h
  · intro h; exact ⟨p, h, rfl⟩

def atVB (v : ℕ × ℕ) (e : Bool × ℕ × ℕ) : Bool :=
  if e.1 then (eqP v e.2 || eqP v (e.2.1, e.2.2 + 1)) else (eqP v e.2 || eqP v (e.2.1 + 1, e.2.2))

def atFB (f : ℕ × ℕ) (e : Bool × ℕ × ℕ) : Bool :=
  if e.1 then (eqP e.2 f || eqP e.2 (f.1 + 1, f.2)) else (eqP e.2 f || eqP e.2 (f.1, f.2 + 1))

def fxB (c e : Bool × ℕ × ℕ) : Bool := c.1 && atFB c.2 e
def fzB (c e : Bool × ℕ × ℕ) : Bool := !c.1 && atVB c.2 e

theorem atVB_iff (v : ℕ × ℕ) (e : Bool × ℕ × ℕ) : atVB v e = true ↔ edgeAtVertex v e := by
  obtain ⟨b, x, y⟩ := e
  cases b <;> simp [atVB, edgeAtVertex, eqP_iff]

theorem atFB_iff (f : ℕ × ℕ) (e : Bool × ℕ × ℕ) : atFB f e = true ↔ edgeAtFace f e := by
  obtain ⟨b, x, y⟩ := e
  cases b <;> simp [atFB, edgeAtFace, eqP_iff]

theorem dec_ite (p : Prop) [Decidable p] : decide ((if p then (1 : Bit) else 0) = 1) = decide p := by
  by_cases hp : p <;> simp [hp]

theorem fxB_eq (c e : Bool × ℕ × ℕ) : fxB c e = decide (hxS (toC c) e = 1) := by
  obtain ⟨b, f⟩ := c
  cases b
  · simp only [fxB, Bool.false_and, toC, Bool.false_eq_true, if_false, hxS]; decide
  · simp only [fxB, Bool.true_and, toC, if_true, hxS]
    rw [dec_ite, Bool.eq_iff_iff, decide_eq_true_iff, atFB_iff]

theorem fzB_eq (c e : Bool × ℕ × ℕ) : fzB c e = decide (hzS (toC c) e = 1) := by
  obtain ⟨b, f⟩ := c
  cases b
  · simp only [fzB, Bool.not_false, Bool.true_and, toC, Bool.false_eq_true, if_false, hzS]
    rw [dec_ite, Bool.eq_iff_iff, decide_eq_true_iff, atVB_iff]
  · simp only [fzB, Bool.not_true, Bool.false_and, toC, if_true, hzS]; decide

def chkN (c : Bool × ℕ × ℕ) : ℕ × ℕ :=
  if c.1 then (2 * c.2.1 + 1, 2 * c.2.2 + 1) else (2 * c.2.1, 2 * c.2.2)

def toZ (p : ℕ × ℕ) : Point := ((p.1 : ℤ), (p.2 : ℤ))

theorem toZ_inj : Function.Injective toZ := by
  intro p q h
  simp only [toZ, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

theorem chkD_toC (c : Bool × ℕ × ℕ) : chkD (toC c) = toZ (chkN c) := by
  obtain ⟨b, x, y⟩ := c
  cases b <;> simp [chkD, toC, chkN, toZ]

def encOutS (R : ℕ → List ℕ) (K : ℕ) (Dl : List (ℕ × ℕ)) : List Bool :=
  (R K).map (fun _ => true) ++ [false] ++
    (qubitsR R (K + 1)).map (fun _ => true) ++ [false] ++
    (checksR R (K + 1)).map (fun _ => true) ++ [false] ++
    (checksR R (K + 1)).flatMap (fun c => (qubitsR R (K + 1)).flatMap (fun e => [fxB c e, fzB c e])) ++
    (checksR R (K + 1)).map (fun c => memP (chkN c) Dl)

theorem finRange_map_getS {β : Type} (l : List β) : (List.finRange l.length).map l.get = l := by
  apply List.ext_getElem <;> simp

theorem flatMap_finRange_getS {α β : Type} (l : List α) (h : α → List β) :
    (List.finRange l.length).flatMap (fun c => h (l.get c)) = l.flatMap h := by
  conv_rhs => rw [← finRange_map_getS l]
  rw [List.flatMap_map]

theorem map_finRange_getS {α β : Type} (l : List α) (h : α → β) :
    (List.finRange l.length).map (fun c => h (l.get c)) = l.map h := by
  conv_rhs => rw [← finRange_map_getS l]
  rw [List.map_map]; rfl

theorem checksR_length (L : ℕ) : (checksR List.range L).length = (scChecks L).length := by
  rw [← checksR_map, List.length_map]

theorem synSC_one (L : ℕ) (D : Finset Point) (c : Fin (scChecks L).length) :
    synSC L D c = 1 ↔ chkD ((scChecks L).get c) ∈ D := by
  unfold synSC
  split_ifs with h
  · simp only [true_iff]; exact h
  · simp only [h, iff_false]; decide

theorem encOutS_eq (K : ℕ) (D : Finset Point) (Dl : List (ℕ × ℕ))
    (hD : ∀ p, memP p Dl = decide (toZ p ∈ D)) :
    encOutS List.range K Dl = encodeDecodingInstance (f := .surfaceCodeXYZ) ⟨K, synSC (K + 1) D⟩ := by
  have hQ : (qubitsR List.range (K + 1)).length = (surfaceQubits (K + 1)).length := rfl
  have hC := checksR_length (K + 1)
  unfold encOutS encodeDecodingInstance
  simp only [familySystem, surfaceCodeXYZ, systemOfLists]
  simp only [List.map_const', List.length_range, hQ, hC]
  congr 1
  · -- table
    congr 1
    symm
    refine (List.flatMap_congr (fun c _ => ?_)).trans ((flatMap_finRange_getS (scChecks (K + 1))
      (fun c => (surfaceQubits (K + 1)).flatMap
        (fun t => [decide (hxS c t = 1), decide (hzS c t = 1)]))).trans ?_)
    · exact (flatMap_finRange_getS (surfaceQubits (K + 1))
        (fun t => [decide (hxS ((scChecks (K + 1)).get c) t = 1),
          decide (hzS ((scChecks (K + 1)).get c) t = 1)]))
    rw [← checksR_map, List.flatMap_map]
    apply List.flatMap_congr
    intro c _
    rw [← qubitsR_eq]
    apply List.flatMap_congr
    intro t _
    rw [fxB_eq, fzB_eq]
  · -- syndrome
    symm
    refine (List.map_congr_left (fun c _ => ?_)).trans ((map_finRange_getS (scChecks (K + 1))
      (fun p => decide (chkD p ∈ D))).trans ?_)
    · show decide (synSC (K + 1) D c = 1) = _
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]; exact synSC_one (K + 1) D c
    rw [← checksR_map, List.map_map]
    apply List.map_congr_left
    intro c _
    rw [hD, Function.comp_apply, chkD_toC]

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_EncL

section S_Solutions_SC_EncD

namespace QECDecodingHardness.AllThree.SC

open Finset PricingWithTips

def divR (R : ℕ → List ℕ) (x m : ℕ) : ℕ :=
  if m = 0 then 0 else ((R (x + 1)).filter (fun q => decide ((q + 1) * m ≤ x))).length

theorem divR_eq {R : ℕ → List ℕ} {x : ℕ} (hR : R (x + 1) = List.range (x + 1)) (m : ℕ) :
    divR R x m = x / m := by
  unfold divR
  split_ifs with hm
  · subst hm; simp
  · rw [hR]
    have : (List.range (x + 1)).filter (fun q => decide ((q + 1) * m ≤ x)) =
        (List.range (x + 1)).filter (fun q => decide (q < x / m)) := by
      apply List.filter_congr
      intro q _
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, Nat.lt_iff_add_one_le,
        Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm)]
    rw [this, range_filter_lt _ _ (by have := Nat.div_le_self x m; omega), List.length_range]

def modC (dv : ℕ → ℕ → ℕ) (x m : ℕ) : ℕ := x - m * dv x m

def colPB (dv : ℕ → ℕ → ℕ) (N : ℕ) (pres : ℕ → Bool) (c : ℕ) : Bool :=
  decide (1 ≤ c) && decide (c ≤ 3 * N) && pres (dv (c - 1) 3)

def FcC (dv : ℕ → ℕ → ℕ) (c : ℕ) : ℕ := pcol (modC dv (c - 1) 3)

def XC (dv : ℕ → ℕ → ℕ) (n F s : ℕ) : ℕ :=
  if F = 0 then modC dv (dv (dv s n) n) n else if F = 1 then modC dv (dv s n) n else modC dv s n

def rhoC (dv : ℕ → ℕ → ℕ) (n c : ℕ) : ℕ := 1 + FcC dv c * n + XC dv n (FcC dv c) (dv (c - 1) 3)

def tauC (dv : ℕ → ℕ → ℕ) (n N : ℕ) (pres : ℕ → Bool) (r c : ℕ) : ℕ :=
  if r = 0 then (if colPB dv N pres c = true then 24 + modC dv (c - 1) 3 else 27)
  else if c = 0 then 6 + dv (r - 1) n
  else if c = 3 * N + 1 then 9 + dv (r - 1) n
  else if colPB dv N pres c = false then dv (r - 1) n
  else if r < rhoC dv n c then
    (if dv (r - 1) n = FcC dv c then 12 + dv (r - 1) n else 15 + 3 * dv (r - 1) n + FcC dv c)
  else if r = rhoC dv n c then 3 + dv (r - 1) n
  else dv (r - 1) n

theorem tauC_div (n N : ℕ) (pres : ℕ → Bool) (r c : ℕ) :
    tauC (fun x m => x / m) n N pres r c = tau n N pres (XI n) r c := by
  have hm : ∀ x m, modC (fun x m => x / m) x m = x % m := fun x m => by
    unfold modC; rw [Nat.mod_eq_sub_mul_div]
  have hX : ∀ F s, XC (fun x m => x / m) n F s = XI n F s := fun F s => by
    unfold XC XI; simp only [hm]
  have hP : colPB (fun x m => x / m) N pres c = true ↔ colP N pres c := by
    simp [colPB, colP, and_assoc]
  have hF : FcC (fun x m => x / m) c = Fc c := by unfold FcC Fc; rw [hm]
  have hR : rhoC (fun x m => x / m) n c = rho n (XI n) c := by unfold rhoC rho; rw [hF, hX]
  unfold tauC tau kap
  simp only [hR, hF, hm, hP]
  by_cases hc : colP N pres c
  · have : colPB (fun x m => x / m) N pres c = true := hP.2 hc
    simp [hc, this]
  · have : colPB (fun x m => x / m) N pres c = false := by
      cases h : colPB (fun x m => x / m) N pres c
      · rfl
      · exact absurd (hP.1 h) hc
    simp [hc, this]

/-- the computed layout agrees when the division oracle is exact on all relevant arguments -/
theorem tauC_congr (dv : ℕ → ℕ → ℕ) (n N : ℕ) (pres : ℕ → Bool) (r c : ℕ)
    (hdv : ∀ x m, x ≤ 3 * N + 3 * n + 2 → dv x m = x / m) (hr : r ≤ 3 * n) (hc : c ≤ 3 * N + 1) :
    tauC dv n N pres r c = tauC (fun x m => x / m) n N pres r c := by
  have h1 : dv (c - 1) 3 = (c - 1) / 3 := hdv _ _ (by omega)
  have h2 : dv (r - 1) n = (r - 1) / n := hdv _ _ (by omega)
  have hs : (c - 1) / 3 ≤ 3 * N + 3 * n + 2 := by have := Nat.div_le_self (c - 1) 3; omega
  have h3 : ∀ s, s ≤ 3 * N + 3 * n + 2 → XC dv n 0 s = XC (fun x m => x / m) n 0 s ∧
      XC dv n 1 s = XC (fun x m => x / m) n 1 s ∧ XC dv n 2 s = XC (fun x m => x / m) n 2 s := by
    intro s hs'
    have e1 : dv s n = s / n := hdv _ _ hs'
    have hs1 : s / n ≤ 3 * N + 3 * n + 2 := le_trans (Nat.div_le_self _ _) hs'
    have e2 : dv (s / n) n = s / n / n := hdv _ _ hs1
    have hs2 : s / n / n ≤ 3 * N + 3 * n + 2 := le_trans (Nat.div_le_self _ _) hs1
    have e3 : dv (s / n / n) n = s / n / n / n := hdv _ _ hs2
    unfold XC modC
    simp only [e1, e2, e3, if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one]
    refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl
  have hmod : modC dv (c - 1) 3 = modC (fun x m => x / m) (c - 1) 3 := by unfold modC; rw [h1]
  have hF : FcC dv c = FcC (fun x m => x / m) c := by unfold FcC; rw [hmod]
  have hXF : ∀ F, F < 3 → XC dv n F ((c - 1) / 3) = XC (fun x m => x / m) n F ((c - 1) / 3) := by
    intro F hF3
    obtain ⟨a, b, d⟩ := h3 _ hs
    interval_cases F <;> assumption
  have hR : rhoC dv n c = rhoC (fun x m => x / m) n c := by
    unfold rhoC; rw [hF, h1, hXF _ (by unfold FcC; exact pcol_lt _)]
  have hP : colPB dv N pres c = colPB (fun x m => x / m) N pres c := by unfold colPB; rw [h1]
  unfold tauC
  rw [hP, hmod, h2, hR, hF]

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_EncD

section S_Solutions_SC_EncD2

namespace QECDecodingHardness.AllThree.SC

open Finset PricingWithTips

def TPL : List (List (ℕ × ℕ)) := (List.range 28).map (fun i => (tmOf i).defs.map (fun k => (k / 128, k % 128)))

theorem tmOf_big (j : ℕ) : tmOf (j + 27) = ⟨[], [], [[]]⟩ := rfl

theorem TPL_get (i : ℕ) : TPL[i]?.getD [] = (tmOf i).defs.map (fun k => (k / 128, k % 128)) := by
  unfold TPL
  by_cases hi : i < 28
  · rw [List.getElem?_map, List.getElem?_range hi]; rfl
  · rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 27 := ⟨i - 27, by omega⟩
    rw [tmOf_big]; rfl

def KN (n : ℕ) : ℕ := 48 * (3 * (n * n * n) + 2) + 48 * (3 * n + 1) + 9

theorem kI_eq (I : ThreeDMInstance) : KI I = KN I.1 := by
  unfold KI KN; rw [pow_three']

def cellsL (R : ℕ → List ℕ) (n : ℕ) : List (ℕ × ℕ) :=
  (R (3 * n + 1)).flatMap (fun r => (R (3 * (n * n * n) + 2)).map (fun c => (r, c)))

def placeP (r c : ℕ) (ab : ℕ × ℕ) : ℕ × ℕ := (ab.1 + 96 * c + 4, ab.2 + 96 * r + 4)

def DlC (R : ℕ → List ℕ) (dv : ℕ → ℕ → ℕ) (pres : ℕ → Bool) (n : ℕ) : List (ℕ × ℕ) :=
  (cellsL R n).flatMap (fun rc =>
    (TPL[tauC dv n (n * n * n) pres rc.1 rc.2]?.getD []).map (placeP rc.1 rc.2))

theorem toZ_place (r c k : ℕ) :
    toZ (placeP r c (k / 128, k % 128)) = emb r c k := by
  unfold toZ placeP emb
  push_cast
  ring_nf

theorem mem_DlC (I : ThreeDMInstance) (p : ℕ × ℕ) :
    p ∈ DlC List.range (fun x m => x / m) (presI I) I.1 ↔ toZ p ∈ DI I := by
  unfold DlC DI
  rw [List.mem_flatMap, mem_biUnion]
  simp only [cellsL, List.mem_flatMap, List.mem_map, List.mem_range, TPL_get, cellsG, mem_product,
    mem_range, DcG, List.mem_toFinset, tauC_div, tauI, TT, pow_three']
  constructor
  · rintro ⟨rc, ⟨r, hr, c, hc, rfl⟩, ab, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨(r, c), ⟨hr, hc⟩, k, hk, (toZ_place _ _ _).symm⟩
  · rintro ⟨⟨r, c⟩, ⟨hr, hc⟩, k, hk, he⟩
    refine ⟨(r, c), ⟨r, hr, c, hc, rfl⟩, _, ⟨k, hk, rfl⟩, ?_⟩
    apply toZ_inj
    rw [toZ_place _ _ _, he]

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_EncD2

section S_Solutions_SC_EncW

namespace QECDecodingHardness.AllThree.SC

open Finset PricingWithTips

def nC (w : List Bool) : ℕ := w.findIdx (fun b => !b)

def bigW (w : List Bool) : List Bool := (List.replicate 400 false).flatMap (fun _ => w)

def presW (w : List Bool) (n s : ℕ) : Bool := decide (s < n * n * n) && ((w.drop (n + 1))[s]?.getD false)

def Gsc (w : List Bool) : List Bool :=
  encOutS (rangeB (bigW w)) (KN (nC w))
    (DlC (rangeB (bigW w)) (divR (rangeB (bigW w))) (presW w (nC w)) (nC w))

theorem rep_flatMap_length (w : List Bool) (k : ℕ) :
    ((List.replicate k false).flatMap (fun _ => w)).length = k * w.length := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.flatMap_cons, List.length_append, ih]; ring

theorem bigW_length (w : List Bool) : (bigW w).length = 400 * w.length :=
  rep_flatMap_length w 400

theorem getElem?_flatMap_uniformC {α β : Type} (l : List α) (f : α → List β) (m : ℕ)
    (hm : ∀ a, (f a).length = m) (i j : ℕ) (hj : j < m) :
    (l.flatMap f)[i * m + j]? = (l[i]?).bind (fun a => (f a)[j]?) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by rw [hm]; omega)]
      simp
    | succ i =>
      rw [List.getElem?_append_right (by rw [hm]; nlinarith), hm]
      rw [show (i + 1) * m + j - m = i * m + j by rw [Nat.succ_mul]; omega, ih]
      simp

def tblC (n : ℕ) (E : Fin n → Fin n → Fin n → Bool) : List Bool :=
  (List.finRange n).flatMap (fun b =>
    (List.finRange n).flatMap (fun s => (List.finRange n).map (fun d => E b s d)))

theorem encode3DM_eqC (n : ℕ) (E : Fin n → Fin n → Fin n → Bool) :
    encodeThreeDMInstance ⟨n, E⟩ = List.replicate n true ++ false :: tblC n E := by
  simp [encodeThreeDMInstance, tblC]

theorem tblC_length (n : ℕ) (E : Fin n → Fin n → Fin n → Bool) : (tblC n E).length = n * n * n := by
  simp [tblC, List.length_flatMap, List.sum_replicate]; ring

theorem tblC_get (n : ℕ) (E : Fin n → Fin n → Fin n → Bool) (a s d : Fin n) :
    (tblC n E)[a.val * n * n + s.val * n + d.val]? = some (E a s d) := by
  have hn : 0 < n := by have := a.2; omega
  unfold tblC
  rw [show a.val * n * n + s.val * n + d.val = a.val * (n * n) + (s.val * n + d.val) by ring,
    getElem?_flatMap_uniformC _ _ (n * n) (fun b => by simp) _ _ (by nlinarith [s.2, d.2])]
  have ha : (List.finRange n)[a.val]? = some a := by simp
  have hs : (List.finRange n)[s.val]? = some s := by simp
  rw [ha, Option.bind_some, getElem?_flatMap_uniformC _ _ n (fun b => by simp) _ _ d.2, hs,
    Option.bind_some]
  simp

theorem findIdx_repC (k : ℕ) (t : List Bool) :
    (List.replicate k true ++ false :: t).findIdx (fun b => !b) = k := by
  induction k with
  | zero => rw [List.replicate_zero, List.nil_append, List.findIdx_cons]; rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, List.findIdx_cons, ih]; rfl

theorem nC_eq (I : ThreeDMInstance) : nC (encodeThreeDMInstance I) = I.1 := by
  obtain ⟨n, E⟩ := I
  rw [encode3DM_eqC]; exact findIdx_repC n _

theorem wC_length (I : ThreeDMInstance) :
    (encodeThreeDMInstance I).length = I.1 + 1 + I.1 * I.1 * I.1 := by
  obtain ⟨n, E⟩ := I
  rw [encode3DM_eqC]; simp [tblC_length]; ring

theorem presW_eq (I : ThreeDMInstance) : presW (encodeThreeDMInstance I) I.1 = presI I := by
  funext s
  obtain ⟨n, E⟩ := I
  unfold presW presI
  simp only [pow_three']
  by_cases hs : s < n * n * n
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hs
      · exact h
    rw [dif_pos hs]
    simp only [hs, decide_true, Bool.true_and]
    have hw : encodeThreeDMInstance ⟨n, E⟩ = (List.replicate n true ++ [false]) ++ tblC n E := by
      rw [encode3DM_eqC]; simp
    rw [hw, List.drop_left' (by simp)]
    have ha : s / n / n % n = s / n / n := Nat.mod_eq_of_lt (by
      rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]; simpa [Nat.mul_assoc] using hs)
    have key : s = (s / n / n % n) * n * n + (s / n % n) * n + s % n := by
      rw [ha]
      have h1 := Nat.div_add_mod s n
      have h2 := Nat.div_add_mod (s / n) n
      nlinarith [h1, h2]
    have := tblC_get n E ⟨s / n / n % n, Nat.mod_lt _ hn⟩ ⟨s / n % n, Nat.mod_lt _ hn⟩
      ⟨s % n, Nat.mod_lt _ hn⟩
    simp only at this
    rw [← key] at this
    rw [this]; rfl
  · rw [dif_neg hs]; simp [hs]

theorem DlC_congr (R : ℕ → List ℕ) (dv : ℕ → ℕ → ℕ) (pres : ℕ → Bool) (n : ℕ)
    (hR : ∀ m, m ≤ 3 * (n * n * n) + 3 * n + 3 → R m = List.range m)
    (hdv : ∀ x m, x ≤ 3 * (n * n * n) + 3 * n + 2 → dv x m = x / m) :
    DlC R dv pres n = DlC List.range (fun x m => x / m) pres n := by
  unfold DlC cellsL
  rw [hR (3 * n + 1) (by omega), hR (3 * (n * n * n) + 2) (by omega)]
  apply List.flatMap_congr
  intro rc hrc
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hrc
  obtain ⟨r, hr, c, hc, rfl⟩ := hrc
  rw [tauC_congr dv n (n * n * n) pres r c hdv (by omega) (by omega)]

theorem Gsc_correct (I : ThreeDMInstance) :
    Gsc (encodeThreeDMInstance I) =
      encodeDecodingInstance (f := .surfaceCodeXYZ) ⟨KI I, synSC (KI I + 1) (DI I)⟩ := by
  have hwl := wC_length I
  have hBl : (bigW (encodeThreeDMInstance I)).length = 400 * (I.1 + 1 + I.1 * I.1 * I.1) := by
    rw [bigW_length, hwl]
  unfold Gsc
  rw [nC_eq, presW_eq]
  set B := bigW (encodeThreeDMInstance I)
  have hR : ∀ m, m ≤ KN I.1 + 2 → rangeB B m = List.range m := by
    intro m hm; apply rangeB_eq; rw [hBl]; unfold KN at hm; nlinarith
  have hR' : ∀ m, m ≤ 3 * (I.1 * I.1 * I.1) + 3 * I.1 + 3 → rangeB B m = List.range m := by
    intro m hm; apply hR; unfold KN; omega
  have hdv : ∀ x m, x ≤ 3 * (I.1 * I.1 * I.1) + 3 * I.1 + 2 → divR (rangeB B) x m = x / m :=
    fun x m hx => divR_eq (hR' (x + 1) (by omega)) m
  rw [DlC_congr _ _ _ _ hR' hdv]
  have hE : encOutS (rangeB B) (KN I.1) (DlC List.range (fun x m => x / m) (presI I) I.1) =
      encOutS List.range (KN I.1) (DlC List.range (fun x m => x / m) (presI I) I.1) := by
    unfold encOutS checksR qubitsR xChecksR zChecksR
    rw [hR (KN I.1) (by omega), hR (KN I.1 + 1) (by omega), hR (KN I.1 + 1 + 1) (by omega)]
  rw [hE, encOutS_eq (KN I.1) (DI I)]
  · rw [kI_eq]
  · intro p
    rw [memP_eq, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, mem_DlC]

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_EncW

section S_Solutions_SC_EncP

open OAI.MetricKMedian.Binary.Automatic

namespace QECDecodingHardness.AllThree.SC

theorem nC_poly : Poly nC := by unfold nC; fun_prop
theorem bigW_poly : Poly bigW := by unfold bigW; fun_prop

theorem divRB_poly : Poly (fun x : List Bool × ℕ × ℕ => divR (rangeB x.1) x.2.1 x.2.2) := by
  unfold divR; fun_prop
@[fun_prop] theorem divRB_poly' {α : Type} [Coding α] {B : α → List Bool} {a b : α → ℕ}
    (hB : Poly B) (ha : Poly a) (hb : Poly b) : Poly (fun x => divR (rangeB (B x)) (a x) (b x)) :=
  Poly.comp (f := fun x : List Bool × ℕ × ℕ => divR (rangeB x.1) x.2.1 x.2.2)
    (g := fun x => (B x, a x, b x)) divRB_poly (Poly.pair hB (Poly.pair ha hb))

theorem presW_poly : Poly (fun x : List Bool × ℕ × ℕ => presW x.1 x.2.1 x.2.2) := by
  unfold presW; fun_prop
@[fun_prop] theorem presW_poly' {α : Type} [Coding α] {w : α → List Bool} {a b : α → ℕ}
    (hw : Poly w) (ha : Poly a) (hb : Poly b) : Poly (fun x => presW (w x) (a x) (b x)) :=
  Poly.comp (f := fun x : List Bool × ℕ × ℕ => presW x.1 x.2.1 x.2.2)
    (g := fun x => (w x, a x, b x)) presW_poly (Poly.pair hw (Poly.pair ha hb))

@[fun_prop] theorem pcol_poly' {α : Type} [Coding α] {a : α → ℕ} (ha : Poly a) :
    Poly (fun x => pcol (a x)) := by unfold pcol; fun_prop

theorem tauW_poly : Poly (fun x : List Bool × List Bool × ℕ × ℕ × ℕ =>
    tauC (divR (rangeB x.1)) x.2.2.1 (x.2.2.1 * x.2.2.1 * x.2.2.1) (presW x.2.1 x.2.2.1)
      x.2.2.2.1 x.2.2.2.2) := by
  unfold tauC rhoC XC FcC colPB modC; fun_prop

@[fun_prop] theorem tauW_poly' {α : Type} [Coding α] {B w : α → List Bool} {n r c : α → ℕ}
    (hB : Poly B) (hw : Poly w) (hn : Poly n) (hr : Poly r) (hc : Poly c) :
    Poly (fun x => tauC (divR (rangeB (B x))) (n x) (n x * n x * n x) (presW (w x) (n x)) (r x) (c x)) :=
  Poly.comp (f := fun x : List Bool × List Bool × ℕ × ℕ × ℕ =>
    tauC (divR (rangeB x.1)) x.2.2.1 (x.2.2.1 * x.2.2.1 * x.2.2.1) (presW x.2.1 x.2.2.1)
      x.2.2.2.1 x.2.2.2.2)
    (g := fun x => (B x, w x, n x, r x, c x)) tauW_poly
    (Poly.pair hB (Poly.pair hw (Poly.pair hn (Poly.pair hr hc))))

theorem placeP_poly : Poly (fun x : ℕ × ℕ × (ℕ × ℕ) => placeP x.1 x.2.1 x.2.2) := by
  unfold placeP; fun_prop
@[fun_prop] theorem placeP_poly' {α : Type} [Coding α] {r c : α → ℕ} {ab : α → ℕ × ℕ}
    (hr : Poly r) (hc : Poly c) (hab : Poly ab) :
    Poly (fun x => placeP (r x) (c x) (ab x)) :=
  Poly.comp (f := fun x : ℕ × ℕ × (ℕ × ℕ) => placeP x.1 x.2.1 x.2.2)
    (g := fun x => (r x, c x, ab x)) placeP_poly (Poly.pair hr (Poly.pair hc hab))

theorem DlW_poly : Poly (fun x : List Bool × List Bool × ℕ =>
    DlC (rangeB x.1) (divR (rangeB x.1)) (presW x.2.1 x.2.2) x.2.2) := by
  unfold DlC cellsL; fun_prop

theorem eqP_poly : Poly (fun x : (ℕ × ℕ) × (ℕ × ℕ) => eqP x.1 x.2) := by unfold eqP; fun_prop
@[fun_prop] theorem eqP_poly' {α : Type} [Coding α] {p q : α → ℕ × ℕ}
    (hp : Poly p) (hq : Poly q) : Poly (fun x => eqP (p x) (q x)) :=
  Poly.comp (f := fun x : (ℕ × ℕ) × (ℕ × ℕ) => eqP x.1 x.2) (g := fun x => (p x, q x)) eqP_poly
    (Poly.pair hp hq)

theorem memP_poly : Poly (fun x : (ℕ × ℕ) × List (ℕ × ℕ) => memP x.1 x.2) := by unfold memP; fun_prop
@[fun_prop] theorem memP_poly' {α : Type} [Coding α] {p : α → ℕ × ℕ} {l : α → List (ℕ × ℕ)}
    (hp : Poly p) (hl : Poly l) : Poly (fun x => memP (p x) (l x)) :=
  Poly.comp (f := fun x : (ℕ × ℕ) × List (ℕ × ℕ) => memP x.1 x.2) (g := fun x => (p x, l x)) memP_poly
    (Poly.pair hp hl)

theorem fxB_poly : Poly (fun x : (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ) => fxB x.1 x.2) := by
  unfold fxB atFB; fun_prop
@[fun_prop] theorem fxB_poly' {α : Type} [Coding α] {p q : α → Bool × ℕ × ℕ}
    (hp : Poly p) (hq : Poly q) : Poly (fun x => fxB (p x) (q x)) :=
  Poly.comp (f := fun x : (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ) => fxB x.1 x.2) (g := fun x => (p x, q x))
    fxB_poly (Poly.pair hp hq)

theorem fzB_poly : Poly (fun x : (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ) => fzB x.1 x.2) := by
  unfold fzB atVB; fun_prop
@[fun_prop] theorem fzB_poly' {α : Type} [Coding α] {p q : α → Bool × ℕ × ℕ}
    (hp : Poly p) (hq : Poly q) : Poly (fun x => fzB (p x) (q x)) :=
  Poly.comp (f := fun x : (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ) => fzB x.1 x.2) (g := fun x => (p x, q x))
    fzB_poly (Poly.pair hp hq)

theorem chkN_poly : Poly chkN := by unfold chkN; fun_prop
@[fun_prop] theorem chkN_poly' {α : Type} [Coding α] {p : α → Bool × ℕ × ℕ}
    (hp : Poly p) : Poly (fun x => chkN (p x)) := Poly.comp chkN_poly hp

theorem qubitsW_poly : Poly (fun x : List Bool × ℕ => qubitsR (rangeB x.1) x.2) := by
  unfold qubitsR; fun_prop
@[fun_prop] theorem qubitsW_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => qubitsR (rangeB (f x)) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => qubitsR (rangeB x.1) x.2) (g := fun x => (f x, g x))
    qubitsW_poly (Poly.pair hf hg)

theorem checksW_poly : Poly (fun x : List Bool × ℕ => checksR (rangeB x.1) x.2) := by
  unfold checksR xChecksR zChecksR; fun_prop
@[fun_prop] theorem checksW_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => checksR (rangeB (f x)) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => checksR (rangeB x.1) x.2) (g := fun x => (f x, g x))
    checksW_poly (Poly.pair hf hg)

theorem encOutW_poly : Poly (fun x : List Bool × ℕ × List (ℕ × ℕ) => encOutS (rangeB x.1) x.2.1 x.2.2) := by
  unfold encOutS; fun_prop

theorem Gsc_poly : Poly Gsc := by
  have hn := nC_poly
  have hB := bigW_poly
  have hD : Poly (fun w : List Bool => DlC (rangeB (bigW w)) (divR (rangeB (bigW w))) (presW w (nC w)) (nC w)) :=
    Poly.comp (f := fun x : List Bool × List Bool × ℕ =>
      DlC (rangeB x.1) (divR (rangeB x.1)) (presW x.2.1 x.2.2) x.2.2)
      (g := fun w => (bigW w, w, nC w)) DlW_poly (Poly.pair hB (Poly.pair Poly.identity hn))
  have hK : Poly (fun w : List Bool => KN (nC w)) := by unfold KN; fun_prop
  unfold Gsc
  exact Poly.comp (f := fun x : List Bool × ℕ × List (ℕ × ℕ) => encOutS (rangeB x.1) x.2.1 x.2.2)
    (g := fun w => (bigW w, KN (nC w), DlC (rangeB (bigW w)) (divR (rangeB (bigW w))) (presW w (nC w)) (nC w)))
    encOutW_poly (Poly.pair hB (Poly.pair hK hD))

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_EncP

section S_Solutions_SC_Mono

namespace QECDecodingHardness.AllThree.SC

open Finset

theorem sum_mid (L : ℕ) : ∀ n, n ≤ L →
    ((List.range n).map (fun x => if 0 < x ∧ x < L then L else 0)).sum = L * (n - 1) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [if_pos ⟨h, by omega⟩]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring

theorem qubitsR_length (L : ℕ) : (qubitsR List.range L).length = 2 * L * L := by
  unfold qubitsR
  rw [List.length_append, List.length_flatMap, List.length_flatMap]
  have h1 : (List.map (fun x => (List.map (fun y => (false, (x, y))) (List.range (L + 1))).length)
      (List.range L)).sum = L * (L + 1) := by
    simp [List.sum_replicate]
  have h2 : (List.map (fun x => (if 0 < x ∧ x < L then
      List.map (fun y => (true, (x, y))) (List.range L) else []).length) (List.range (L + 1))).sum =
      L * (L - 1) := by
    have : (fun x => (if 0 < x ∧ x < L then
        List.map (fun y => (true, (x, y))) (List.range L) else []).length) =
        (fun x => if 0 < x ∧ x < L then L else 0) := by
      funext x; split_ifs <;> simp
    rw [this, List.range_succ, List.map_append, List.sum_append, sum_mid L L le_rfl]
    simp
  rw [h1, h2]
  rcases Nat.eq_zero_or_pos L with h | h
  · subst h; simp
  · obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring

theorem qubits_length_mono {i j : ℕ} (h : i < j) :
    (qubitsR List.range i).length < (qubitsR List.range j).length := by
  rw [qubitsR_length, qubitsR_length]
  nlinarith

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Mono

section S_Solutions_SC_Dec

open OAI.MetricKMedian.Binary.Automatic

namespace QECDecodingHardness.AllThree.SC

def big4 (r : List Bool) : List Bool := r ++ r ++ r ++ r

def findK (r : List Bool) : ℕ :=
  (rangeB (big4 r) (big4 r).length).findIdx
    (fun k => decide (2 * (qubitsR (rangeB (big4 r)) k).length = r.length))

def pairsC (r : List Bool) (m : ℕ) : List (Bool × Bool) :=
  (rangeB (big4 r) m).map (fun q => (r[2 * q]?.getD false, r[2 * q + 1]?.getD false))

def zsC (r : List Bool) (K : ℕ) : List ((Bool × ℕ × ℕ) × Bool × Bool) :=
  (qubitsR (rangeB (big4 r)) K).zip (pairsC r (qubitsR (rangeB (big4 r)) K).length)

def weightC (r : List Bool) (K : ℕ) : ℕ := ((zsC r K).filter (fun z => z.2.1 || z.2.2)).length

def termB (c : Bool × ℕ × ℕ) (z : (Bool × ℕ × ℕ) × Bool × Bool) : Bool :=
  (fxB c z.1 && z.2.1) || (fzB c z.1 && z.2.2)

def evenC (r : List Bool) (m : ℕ) : Bool :=
  !((rangeB (big4 r) (m + 1)).filter (fun i => decide (2 * i = m))).isEmpty

def defectsC (r : List Bool) (K : ℕ) : ℕ :=
  ((checksR (rangeB (big4 r)) K).filter (fun c =>
    !evenC r ((zsC r K).filter (termB c)).length)).length

def decC (r : List Bool) : Bool := decide (weightC r (findK r) ≤ defectsC r (findK r))

def scDecoder (a : List Bool) : Bool := (a.head?.getD false) && decC a.tail

section PolyProofs

theorem big4_poly : Poly big4 := by unfold big4; fun_prop
@[fun_prop] theorem big4_poly' {α : Type} [Coding α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun x => big4 (f x)) := Poly.comp big4_poly hf

theorem findK_poly : Poly findK := by
  have hf : Poly (fun x : List Bool × ℕ =>
      decide (2 * (qubitsR (rangeB (big4 x.1)) x.2).length = x.1.length)) :=
    Poly.nat_eq_comp (poly_nat_mul (OAI.MetricKMedian.Binary.Automatic.Poly.const 2)
      (poly_length_comp (qubitsW_poly' (big4_poly' Poly.fst) Poly.snd))) (poly_length_comp Poly.fst)
  have ha : Poly (fun r : List Bool => rangeB (big4 r) (big4 r).length) :=
    rangeB_poly (big4_poly' Poly.identity) (poly_length_comp (big4_poly' Poly.identity))
  unfold findK
  exact Poly.list_findIdx (f := fun (r : List Bool) (k : ℕ) =>
    decide (2 * (qubitsR (rangeB (big4 r)) k).length = r.length)) hf ha
@[fun_prop] theorem findK_poly' {α : Type} [Coding α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun x => findK (f x)) := Poly.comp findK_poly hf

theorem zsC_poly : Poly (fun x : List Bool × ℕ => zsC x.1 x.2) := by
  unfold zsC pairsC; fun_prop
@[fun_prop] theorem zsC_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => zsC (f x) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => zsC x.1 x.2) (g := fun x => (f x, g x)) zsC_poly
    (Poly.pair hf hg)

theorem weightC_poly : Poly (fun x : List Bool × ℕ => weightC x.1 x.2) := by
  unfold weightC; fun_prop
@[fun_prop] theorem weightC_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => weightC (f x) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => weightC x.1 x.2) (g := fun x => (f x, g x)) weightC_poly
    (Poly.pair hf hg)

theorem termB_poly : Poly (fun x : (Bool × ℕ × ℕ) × ((Bool × ℕ × ℕ) × Bool × Bool) => termB x.1 x.2) := by
  unfold termB; fun_prop
@[fun_prop] theorem termB_poly' {α : Type} [Coding α] {f : α → Bool × ℕ × ℕ}
    {g : α → (Bool × ℕ × ℕ) × Bool × Bool}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => termB (f x) (g x)) :=
  Poly.comp (f := fun x : (Bool × ℕ × ℕ) × ((Bool × ℕ × ℕ) × Bool × Bool) => termB x.1 x.2)
    (g := fun x => (f x, g x)) termB_poly (Poly.pair hf hg)

theorem evenC_poly : Poly (fun x : List Bool × ℕ => evenC x.1 x.2) := by
  unfold evenC; fun_prop
@[fun_prop] theorem evenC_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => evenC (f x) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => evenC x.1 x.2) (g := fun x => (f x, g x)) evenC_poly
    (Poly.pair hf hg)

theorem defectsC_poly : Poly (fun x : List Bool × ℕ => defectsC x.1 x.2) := by
  unfold defectsC; fun_prop
@[fun_prop] theorem defectsC_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => defectsC (f x) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => defectsC x.1 x.2) (g := fun x => (f x, g x)) defectsC_poly
    (Poly.pair hf hg)

theorem decC_poly : Poly decC := by
  unfold decC
  exact Poly.nat_le_comp (weightC_poly' Poly.identity (findK_poly' Poly.identity))
    (defectsC_poly' Poly.identity (findK_poly' Poly.identity))

theorem scDecoder_poly : Poly scDecoder := by
  unfold scDecoder
  exact poly_bool_and (Poly.list_head false)
    (Poly.comp (f := decC) (g := List.tail) decC_poly Poly.list_tail)

end PolyProofs

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_Dec

section S_Solutions_SC_DecC

namespace QECDecodingHardness.AllThree.SC
open Finset

theorem pairs_getElem?C {β : Type} (l : List β) (f g : β → Bool) (i : ℕ) :
    (l.flatMap (fun a => [f a, g a]))[2*i]? = (l[i]?).map f ∧
    (l.flatMap (fun a => [f a, g a]))[2*i+1]? = (l[i]?).map g := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h := ih i
      rw [show 2 * (i+1) = 2*i+1+1 by ring]
      simp only [List.flatMap_cons, List.cons_append, List.nil_append,
        List.getElem?_cons_succ]
      exact h

theorem pairs_lengthC {β : Type} (l : List β) (f g : β → Bool) :
    (l.flatMap (fun a => [f a, g a])).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; ring

theorem card_univ_filter_finC {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (univ.filter p).card = ((List.finRange n).filter (fun x => decide (p x))).length := by
  rw [Fin.univ_def]; rfl

theorem zip_finRangeC {β γ : Type} {n : ℕ} (l : List β) (hl : l.length = n) (g : Fin n → γ) :
    l.zip ((List.finRange n).map g) =
      (List.finRange n).map (fun q => (l[q.val]'(hl ▸ q.2), g q)) := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2; simp

theorem bit_pair_ne_zeroC (x : LocalFault) :
    decide (x ≠ 0) = (decide (x.1 = 1) || decide (x.2 = 1)) := by
  obtain ⟨a, b⟩ := x; revert a b; decide

theorem term_bitS (x : SquareVertex ⊕ SquareFace) (t : SquareEdge) (a b : Bit) :
    hxS x t * a + hzS x t * b =
      if ((decide (hxS x t = 1) && decide (a = 1)) || (decide (hzS x t = 1) && decide (b = 1))) = true
      then 1 else 0 := by
  rcases bit01 a with rfl | rfl <;> rcases bit01 b with rfl | rfl <;> cases x <;>
    simp only [hxS, hzS] <;> split_ifs <;> simp_all

theorem syn_eqS (L : ℕ) (e : Error (surfaceCodeXYZ L)) (c : Fin (scChecks L).length) :
    syndrome (surfaceCodeXYZ L) e c = ∑ q : Fin (surfaceQubits L).length,
      (if ((decide (hxS ((scChecks L).get c) ((surfaceQubits L).get q) = 1) && decide ((e q).1 = 1)) ||
        (decide (hzS ((scChecks L).get c) ((surfaceQubits L).get q) = 1) && decide ((e q).2 = 1))) = true
        then (1 : Bit) else 0) := by
  unfold syndrome
  apply Finset.sum_congr rfl
  intro q _
  exact term_bitS _ _ (e q).1 (e q).2

theorem card_syn_eqS (L : ℕ) (e : Error (surfaceCodeXYZ L)) (g : SquareVertex ⊕ SquareFace → Bool)
    (hsyn : ∀ c : Fin (scChecks L).length,
      decide (syndrome (surfaceCodeXYZ L) e c = 1) = g ((scChecks L).get c)) :
    (univ.filter (fun c => syndrome (surfaceCodeXYZ L) e c = 1)).card = ((scChecks L).filter g).length := by
  rw [card_univ_filter_finC]
  conv_rhs => rw [← finRange_map_getS (scChecks L)]
  rw [List.filter_map, List.length_map]
  refine congrArg List.length (List.filter_congr ?_)
  intro c _
  exact hsyn c

theorem qubitsR_agree (B : List Bool) (L : ℕ) (h : L + 1 ≤ B.length) :
    qubitsR (rangeB B) L = qubitsR List.range L := by
  unfold qubitsR; rw [rangeB_eq h, rangeB_eq (show L ≤ B.length by omega)]

theorem checksR_agree (B : List Bool) (L : ℕ) (h : L + 1 ≤ B.length) :
    checksR (rangeB B) L = checksR List.range L := by
  unfold checksR xChecksR zChecksR; rw [rangeB_eq h, rangeB_eq (show L ≤ B.length by omega)]

theorem big4_length (r : List Bool) : (big4 r).length = 4 * r.length := by
  simp [big4]; ring

theorem findK_eq (L : ℕ) (hL : 1 ≤ L) (r : List Bool) (hr : r.length = 2 * (surfaceQubits L).length) :
    findK r = L := by
  have hge : (surfaceQubits L).length = 2 * L * L := qubitsR_length L
  have hB := big4_length r
  unfold findK
  rw [rangeB_eq le_rfl, List.findIdx_eq (by simp; nlinarith)]
  refine ⟨?_, ?_⟩
  · simp only [List.getElem_range]
    rw [decide_eq_true_iff, qubitsR_agree _ _ (by nlinarith), qubitsR_eq, hr]
  · intro j hj
    simp only [List.getElem_range, decide_eq_false_iff_not]
    rw [qubitsR_agree _ _ (by nlinarith), hr]
    have := qubits_length_mono hj
    have e : (qubitsR List.range L).length = (surfaceQubits L).length := rfl
    omega

theorem evenC_eq (r : List Bool) (m : ℕ) (h : m + 1 ≤ (big4 r).length) :
    evenC r m = decide (Even m) := by
  unfold evenC
  rw [rangeB_eq h, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, List.filter_eq_nil_iff,
    List.mem_range, decide_eq_true_eq, not_forall, not_not]
  constructor
  · rintro ⟨i, -, hi⟩; exact ⟨i, by omega⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by omega, by omega⟩

theorem decC_correct (L : ℕ) (hL : 1 ≤ L) (e : Error (surfaceCodeXYZ L)) :
    decC (encodeError e) =
      decide (errorWeight e ≤ (univ.filter (fun c => syndrome _ e c = 1)).card) := by
  set nF := (surfaceQubits L).length with hnF
  set r := encodeError e with hr_def
  have hr : r.length = 2 * nF := by
    simp only [hr_def, encodeError]; rw [pairs_lengthC]; simp [surfaceCodeXYZ, systemOfLists, nF]
  have hge : nF = 2 * L * L := qubitsR_length L
  have hBl : (big4 r).length = 8 * nF := by rw [big4_length, hr]; ring
  have hfind : findK r = L := findK_eq L hL r hr
  have hag : L + 1 ≤ (big4 r).length := by rw [hBl, hge]; nlinarith
  set FT' := qubitsR List.range L with hFT'
  have hFTlen : FT'.length = nF := rfl
  set b1 : Fin nF → Bool := fun q => decide ((e q).1 = 1)
  set b2 : Fin nF → Bool := fun q => decide ((e q).2 = 1)
  have hpair : ∀ q : Fin nF, r[2 * q.val]?.getD false = b1 q ∧ r[2 * q.val + 1]?.getD false = b2 q := by
    intro q
    obtain ⟨h1, h2⟩ := pairs_getElem?C (List.finRange nF) b1 b2 q.val
    have hq : (List.finRange nF)[q.val]? = some q := by simp
    refine ⟨?_, ?_⟩
    · show (encodeError e)[2 * q.val]?.getD false = _
      unfold encodeError
      erw [h1, hq]; rfl
    · show (encodeError e)[2 * q.val + 1]?.getD false = _
      unfold encodeError
      erw [h2, hq]; rfl
  have hpairs : pairsC r nF = (List.finRange nF).map (fun q => (b1 q, b2 q)) := by
    unfold pairsC
    rw [rangeB_eq (by omega)]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
      have := hpair ⟨i, by simpa using h2⟩
      rw [this.1, this.2]; rfl
  have hzs : zsC r L = (List.finRange nF).map (fun q => (FT'[q.val]'(by omega), b1 q, b2 q)) := by
    unfold zsC
    rw [qubitsR_agree _ _ hag, ← hFT', show pairsC r FT'.length = pairsC r nF by rw [hFTlen],
      hpairs, zip_finRangeC FT' hFTlen]
  -- weight
  have hw : weightC r L = errorWeight e := by
    rw [errorWeight, errorSupport, card_univ_filter_finC]
    unfold weightC
    rw [hzs, List.filter_map, List.length_map]
    exact congrArg List.length (List.filter_congr (fun q _ => (bit_pair_ne_zeroC (e q)).symm))
  -- defects
  let cnt : SquareVertex ⊕ SquareFace → ℕ := fun x =>
    ((List.finRange nF).filter (fun q =>
      (decide (hxS x ((surfaceQubits L).get q) = 1) && b1 q) ||
      (decide (hzS x ((surfaceQubits L).get q) = 1) && b2 q))).length
  have hcnt : ∀ c : Bool × ℕ × ℕ, ((zsC r L).filter (termB c)).length = cnt (toC c) := by
    intro c
    rw [hzs, List.filter_map, List.length_map]
    refine congrArg List.length (List.filter_congr ?_)
    intro q _
    simp only [Function.comp_apply, termB, fxB_eq, fzB_eq]
    rfl
  have hcntle : ∀ x, cnt x ≤ nF := fun x => by
    refine le_trans (List.length_filter_le _ _) ?_; simp
  have hdef : defectsC r L = ((scChecks L).filter (fun x => !decide (Even (cnt x)))).length := by
    unfold defectsC
    rw [checksR_agree _ _ hag, ← checksR_map, List.filter_map, List.length_map]
    refine congrArg List.length (List.filter_congr ?_)
    intro c _
    rw [hcnt, evenC_eq _ _ (by have := hcntle (toC c); omega)]
    rfl
  have hsyn : ∀ c : Fin (scChecks L).length,
      decide (syndrome (surfaceCodeXYZ L) e c = 1) = !decide (Even (cnt ((scChecks L).get c))) := by
    intro c
    have hs := syn_eqS L e c
    rw [hs, Finset.sum_boole, card_univ_filter_finC]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    refine (ZMod.natCast_eq_one_iff_odd).trans ?_
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_even_iff_odd]
    simp only [cnt, b1, b2, Bool.decide_eq_true]
    exact Iff.rfl
  have hrhs : (univ.filter (fun c => syndrome (surfaceCodeXYZ L) e c = 1)).card =
      ((scChecks L).filter (fun x => !decide (Even (cnt x)))).length :=
    card_syn_eqS L e _ hsyn
  unfold decC
  rw [hfind, hw, hdef, hrhs]

end QECDecodingHardness.AllThree.SC

end S_Solutions_SC_DecC

section S_Solutions_SC_Fam

open OAI.MetricKMedian.Binary

namespace QECDecodingHardness.AllThree.SC
open Finset PricingWithTips

theorem sc_answer (L : ℕ) (hL : 1 ≤ L) (σ : Syndrome (surfaceCodeXYZ L)) (a : List Bool)
    (h : MinimumAnswer (surfaceCodeXYZ L) σ a) :
    scDecoder a = true ↔ ∃ e : Error (surfaceCodeXYZ L), Allowed _ e ∧ syndrome _ e = σ ∧
      errorWeight e ≤ (univ.filter (fun c => σ c = 1)).card := by
  rcases h with ⟨rfl, hno⟩ | ⟨e, ⟨hA, hs, hmin⟩, rfl⟩
  · simp only [scDecoder, List.head?_cons, Option.getD_some, Bool.false_and,
      Bool.false_eq_true, false_iff]
    rintro ⟨e, hA, hs, -⟩; exact hno ⟨e, hA, hs⟩
  · simp only [scDecoder, List.head?_cons, Option.getD_some, Bool.true_and, List.tail_cons]
    rw [decC_correct L hL e, hs, decide_eq_true_iff]
    constructor
    · intro hw; exact ⟨e, hA, hs, hw⟩
    · rintro ⟨e', hA', hs', hw'⟩; exact le_trans (hmin e' hA' hs') hw'

theorem nodup_grid (A B : ℕ) : ((List.range A).flatMap (fun x => (List.range B).map (fun y => (x, y)))).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun x _ => (List.nodup_range).map (fun a b h => by simpa using h), ?_⟩
  refine List.Pairwise.imp (fun {a b} hab => ?_) (List.nodup_range)
  simp only [Function.onFun]
  rw [List.disjoint_left]
  simp only [List.mem_map, List.mem_range]
  rintro _ ⟨y, -, rfl⟩ ⟨y', -, h⟩
  simp only [Prod.mk.injEq] at h
  exact hab h.1.symm

theorem scChecks_nodup (L : ℕ) : (scChecks L).Nodup := by
  unfold scChecks surfaceXChecks surfaceZChecks squareVertices
  rw [List.nodup_append]
  refine ⟨((nodup_grid _ _).filter _).map Sum.inl_injective, (nodup_grid _ _).map Sum.inr_injective, ?_⟩
  intro a ha b hb hab
  subst hab
  simp only [List.mem_map] at ha hb
  obtain ⟨x, -, rfl⟩ := ha
  obtain ⟨y, -, h⟩ := hb
  cases h

theorem chkD_inj : Function.Injective chkD := by
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h <;> simp only [chkD, Prod.mk.injEq] at h
  · have : a = c := by omega
    have : b = d := by omega
    subst a b; rfl
  · omega
  · omega
  · have : a = c := by omega
    have : b = d := by omega
    subst a b; rfl

theorem card_synSC (L : ℕ) (D : Finset Point) (hD : ∀ d ∈ D, ∃ c ∈ scChecks L, chkD c = d) :
    (univ.filter (fun c => synSC L D c = 1)).card = D.card := by
  classical
  have hinj : Function.Injective (fun c : Fin (scChecks L).length => chkD ((scChecks L).get c)) :=
    fun a b h => (List.Nodup.get_inj_iff (scChecks_nodup L)).1 (chkD_inj h)
  rw [← card_image_of_injective _ hinj]
  congr 1
  ext d
  simp only [mem_image, mem_filter, mem_univ, true_and, synSC_one]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact hc
  · intro hd
    obtain ⟨x, hx, rfl⟩ := hD d hd
    obtain ⟨c, hc⟩ := List.get_of_mem hx
    exact ⟨c, hc ▸ hd, by rw [hc]⟩

theorem sc_answer_syn (L : ℕ) (hL : 1 ≤ L) (D : Finset Point)
    (hD : ∀ d ∈ D, ∃ c ∈ scChecks L, chkD c = d) (a : List Bool)
    (h : MinimumAnswer (surfaceCodeXYZ L) (synSC L D) a) :
    scDecoder a = true ↔ ∃ e : Error (surfaceCodeXYZ L), Allowed _ e ∧ syndrome _ e = synSC L D ∧
      errorWeight e ≤ D.card := by
  refine (sc_answer L hL _ a h).trans
    (exists_congr fun e => and_congr_right fun _ => and_congr_right fun _ => ?_)
  have hc := card_synSC L D hD
  constructor
  · intro h1; exact h1.trans (le_of_eq hc)
  · intro h1; exact h1.trans (le_of_eq hc.symm)

theorem DI_chk (I : ThreeDMInstance) : ∀ d ∈ DI I, ∃ c ∈ scChecks (KI I + 1), chkD c = d := by
  intro d hd
  obtain ⟨a1, a2, a3, a4, a5⟩ := DI_pt I hd
  exact chk_of_pt _ _ (by omega) (by omega) (by unfold LI at a3; omega) (by unfold LI at a4; omega) a5

noncomputable def gSC (I : ThreeDMInstance) : DecodingInstance .surfaceCodeXYZ :=
  ⟨KI I, synSC (KI I + 1) (DI I)⟩

theorem gSC_correct (I : ThreeDMInstance) (a : List Bool)
    (h : MinimumAnswer (familySystem .surfaceCodeXYZ (gSC I).1) (gSC I).2 a) :
    scDecoder a = true ↔ ThreeDMYes I :=
  (sc_answer_syn (KI I + 1) (by omega) (DI I) (DI_chk I) a h).trans (sc_decode_iff I)

theorem Gsc_correct' (I : ThreeDMInstance) : Gsc (encodeThreeDMInstance I) = encodeDecodingInstance (gSC I) :=
  Gsc_correct I

noncomputable def scDecoderTM :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) scDecoder :=
  ((BooleanLists.packProgram.comp scDecoder_poly.program).congr scDecoder
    (fun _ => rfl)).stock

noncomputable def gscProgram : PolyProgram id id Gsc :=
  ((BooleanLists.packProgram.comp Gsc_poly.program).comp BooleanLists.unpackProgram).congr Gsc
    (fun _ => rfl)

noncomputable def gSCTM :
    Turing.TM2ComputableInPolyTime encodeThreeDMInstance
      (encodeDecodingInstance (f := .surfaceCodeXYZ)) gSC :=
  (gscProgram.of_word (f := gSC) (fun I => Gsc_correct' I)).stock

theorem sc_family :
    ∃ (g : ThreeDMInstance → DecodingInstance .surfaceCodeXYZ) (D : List Bool → Bool),
      Nonempty (Turing.TM2ComputableInPolyTime encodeThreeDMInstance
        (encodeDecodingInstance (f := .surfaceCodeXYZ)) g) ∧
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) D) ∧
      ∀ (I : ThreeDMInstance) (a : List Bool),
        MinimumAnswer (familySystem .surfaceCodeXYZ (g I).1) (g I).2 a →
          (D a = true ↔ ThreeDMYes I) :=
  ⟨gSC, scDecoder, ⟨gSCTM⟩, ⟨scDecoderTM⟩, fun I a h => gSC_correct I a h⟩

end QECDecodingHardness.AllThree.SC

namespace QECDecodingHardness.AllThree
open PricingWithTips in
theorem solution_sc_check :
    ∃ (g : ThreeDMInstance → DecodingInstance .surfaceCodeXYZ) (D : List Bool → Bool),
      Nonempty (Turing.TM2ComputableInPolyTime encodeThreeDMInstance
        (encodeDecodingInstance (f := .surfaceCodeXYZ)) g) ∧
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) D) ∧
      ∀ (I : ThreeDMInstance) (a : List Bool),
        MinimumAnswer (familySystem .surfaceCodeXYZ (g I).1) (g I).2 a →
          (D a = true ↔ ThreeDMYes I) := SC.sc_family
end QECDecodingHardness.AllThree

end S_Solutions_SC_Fam

open QECDecodingHardness.AllThree in
open PricingWithTips in
theorem solution :
    ∃ (g : ThreeDMInstance → DecodingInstance .surfaceCodeXYZ) (D : List Bool → Bool),
      Nonempty (Turing.TM2ComputableInPolyTime encodeThreeDMInstance
        (encodeDecodingInstance (f := .surfaceCodeXYZ)) g) ∧
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) D) ∧
      ∀ (I : ThreeDMInstance) (a : List Bool),
        MinimumAnswer (familySystem .surfaceCodeXYZ (g I).1) (g I).2 a →
          (D a = true ↔ ThreeDMYes I) := QECDecodingHardness.AllThree.SC.sc_family
