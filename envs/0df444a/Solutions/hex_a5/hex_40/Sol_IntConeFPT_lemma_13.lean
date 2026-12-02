-- Prove2me | solution 1 for IntConeFPT.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @ohnesorgefelix
-- created : 2026-12-01T13:55:27.954695+00:00
-- url     : https://prove2.me/submissions/6ad91613-7c52-4ce6-bf6f-65daeba8da58

import Mathlib
import Definitions.hex_10.hex_1d.Def_OnlineCRS_Combine_Sym
import Definitions.hex_a0.hex_30.Def_OnlineCRS_Combine_bit
import Definitions.hex_a4.hex_d1.Def_OnlineCRS_Combine_encNat
import Definitions.hex_76.hex_57.Def_OnlineCRS_Combine_encRat
import Definitions.hex_7d.hex_b2.Def_IntConeFPT_Machine
import Definitions.hex_79.hex_f4.Def_IntConeFPT_OracleMachine
import Definitions.hex_46.hex_bc.Def_IntConeFPT_Instance
import Definitions.hex_13.hex_0a.Def_IntConeFPT_Problem
import Definitions.hex_29.hex_6f.Def_IntConeFPT_Residue
import Definitions.hex_f5.hex_46.Def_IntConeFPT_Formulation
import Definitions.hex_87.hex_2c.Def_BuhaiPapers_Background_Encoding
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_a2.hex_96.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_IntBinary
import Definitions.hex_b2.hex_86.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Option
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary
import Definitions.hex_e6.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Bits
import Theorems.hex_2f.hex_b8.Thm_ShiTM_exists_stepAux_stack_growth_bound
import Theorems.hex_ed.hex_2e.Thm_ShiTM_outputLength_le_of_outputsInTime
import Theorems.hex_88.hex_56.Thm_IntConeFPT_oracle_substitution
import Theorems.hex_6f.hex_d3.Thm_IntConeFPT_runsWithin_chain
import Theorems.hex_d8.hex_15.Thm_IntConeFPT_runsWithin_case
import Theorems.hex_a1.hex_a3.Thm_IntConeFPT_lemma13_khat_oracle
import Theorems.hex_da.hex_47.Thm_IntConeFPT_int_feasibility_lattice_oracle
import Theorems.hex_50.hex_cd.Thm_IntConeFPT_kannan_lattice_machine

/-!
# Lemma 13 from the children `lemma13_khat_oracle` (A), `runsWithin_case` (C),
`int_feasibility_lattice_oracle` (D1) and `kannan_lattice_machine` (D2).

Machine: `chain(chain(Pre, subst(OM_D1, case(Psep, Plat))), Plift)`.
-/

set_option autoImplicit false

section
namespace IntConeFPT.L13Y
open OnlineCRS.Combine

attribute [local instance] Turing.FinTM2.kDecidableEq Turing.FinTM2.kFin Turing.FinTM2.ΛFin

/-- Outputs are at most the input plus a constant times the time. -/
theorem out_len (M : Machine) : ∃ c : ℕ, ∀ (inp out : List Sym) (T : ℝ), RunsWithin M inp out T →
    (out.length : ℝ) ≤ inp.length + c * T := by
  obtain ⟨c, hc⟩ := ShiTM.exists_stepAux_stack_growth_bound M.tm.m
  refine ⟨c, fun inp out T ⟨m, hm, ⟨h⟩⟩ => ?_⟩
  have := ShiTM.outputLength_le_of_outputsInTime c (fun l v S => hc l v S) _ _ m h
  simp only [List.length_map] at this
  have h1 : ((out.length : ℕ) : ℝ) ≤ ((inp.length + c * m : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at h1
  nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

lemma iter_none {α : Type} (f : α → Option α) (n : ℕ) : (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

/-- Runs are deterministic. -/
theorem det (M : Machine) {inp a b : List Sym} {T T' : ℝ} (ha : RunsWithin M inp a T)
    (hb : RunsWithin M inp b T') : a = b := by
  obtain ⟨m1, -, ⟨h1⟩⟩ := ha
  obtain ⟨m2, -, ⟨h2⟩⟩ := hb
  have e1 := h1.evals_in_steps
  have e2 := h2.evals_in_steps
  simp only [Option.map_some] at e1 e2
  have hhalt : ∀ l, M.tm.step (Turing.haltList M.tm l) = none := fun l => rfl
  have key : ∀ (n1 n2 : ℕ) (x y : List (M.tm.Γ M.tm.k₁)),
      (flip bind M.tm.step)^[n1] (some (Turing.initList M.tm (inp.map M.inputAlphabet.invFun))) =
        some (Turing.haltList M.tm x) →
      (flip bind M.tm.step)^[n2] (some (Turing.initList M.tm (inp.map M.inputAlphabet.invFun))) =
        some (Turing.haltList M.tm y) →
      n1 ≤ n2 → x = y := by
    intro n1 n2 x y hx hy hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm, Function.iterate_add_apply, hx] at hy
    cases d with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hy
      have := congrArg (fun c => c.stk M.tm.k₁) hy
      simpa [Turing.haltList] using this
    | succ d =>
      rw [Function.iterate_succ_apply] at hy
      have : (flip bind M.tm.step) (some (Turing.haltList M.tm x)) = none := by
        show (some (Turing.haltList M.tm x) >>= M.tm.step) = none; exact hhalt x
      rw [this, iter_none] at hy
      cases hy
  have hab : a.map M.outputAlphabet.invFun = b.map M.outputAlphabet.invFun := by
    rcases le_total h1.steps h2.steps with h | h
    · exact key _ _ _ _ e1 e2 h
    · exact (key _ _ _ _ e2 e1 h).symm
  exact List.map_injective_iff.2 M.outputAlphabet.symm.injective hab

/-- An oracle that answers every query with the (unique) output of `M`. -/
theorem exists_oracle (M : Machine) :
    ∃ O : List Sym → List Sym, ∀ q a T, RunsWithin M q a T → O q = a := by
  classical
  refine ⟨fun q => if h : ∃ a : List Sym, ∃ T : ℝ, RunsWithin M q a T then h.choose else [],
    fun q a T hr => ?_⟩
  have h : ∃ a : List Sym, ∃ T : ℝ, RunsWithin M q a T := ⟨a, T, hr⟩
  simp only [dif_pos h]
  exact det M h.choose_spec.choose_spec hr

lemma rw_mono' {M : Machine} {i o : List Sym} {T T' : ℝ} (h : RunsWithin M i o T) (hT : T ≤ T') :
    RunsWithin M i o T' := by
  obtain ⟨m, hm, hr⟩ := h; exact ⟨m, hm.trans hT, hr⟩

lemma natW (W : ℝ) (hW : 2 ≤ W) (c : ℕ) : (c : ℝ) ≤ W ^ c := by
  have h1 : (c : ℝ) ≤ 2 ^ c := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h1.trans (pow_le_pow_left₀ (by norm_num) hW c)

lemma log_le_size (ρ : ℕ) : Nat.log 2 (ρ + 2) ≤ Nat.size ρ + 1 := by
  have h1 := Nat.lt_size_self ρ
  have : ρ + 2 < 2 ^ (Nat.size ρ + 2) := by
    have : 1 ≤ 2 ^ Nat.size ρ := Nat.one_le_two_pow
    rw [pow_add]; omega
  have := Nat.log_lt_of_lt_pow (by omega) this
  omega

lemma selfpow_mono {a b : ℕ} (h : a ≤ b) : a ^ a ≤ b ^ b := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; have : a = 0 := by omega
    subst this; simp
  · exact (Nat.pow_le_pow_left h a).trans (Nat.pow_le_pow_right hb h)

end IntConeFPT.L13Y

namespace IntConeFPT.L13Y

/-- Generic bound shape. -/
noncomputable def G (D X Z : ℝ) (a b c : ℕ) : ℝ := D ^ a * X ^ b * Z ^ c

section G
variable {D X Z : ℝ} (hD : 1 ≤ D) (hX : 2 ≤ X) (hZ : 1 ≤ Z)
include hD hX hZ

lemma G_pos (a b c : ℕ) : 0 < G D X Z a b c := by
  unfold G; have : (0 : ℝ) < D := by linarith
  have : (0 : ℝ) < X := by linarith
  have : (0 : ℝ) < Z := by linarith
  positivity

lemma one_le_G (a b c : ℕ) : 1 ≤ G D X Z a b c := by
  unfold G
  have h1 : 1 ≤ D ^ a := one_le_pow₀ hD
  have h2 : 1 ≤ X ^ b := one_le_pow₀ (by linarith)
  have h3 : 1 ≤ Z ^ c := one_le_pow₀ hZ
  calc (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

lemma G_mono {a b c a' b' c' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    G D X Z a b c ≤ G D X Z a' b' c' := by
  unfold G
  have := pow_le_pow_right₀ hD ha
  have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ X) hb
  have := pow_le_pow_right₀ hZ hc
  have hD0 : (0 : ℝ) ≤ D := by linarith
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have : (0 : ℝ) ≤ D ^ a := pow_nonneg hD0 a
  have : (0 : ℝ) ≤ X ^ b := pow_nonneg hX0 b
  have : (0 : ℝ) ≤ X ^ b' := pow_nonneg hX0 b'
  have : (0 : ℝ) ≤ D ^ a' := pow_nonneg hD0 a'
  have : (0 : ℝ) ≤ Z ^ c := pow_nonneg (by linarith) c
  have h1 : D ^ a * X ^ b ≤ D ^ a' * X ^ b' := mul_le_mul (by assumption) (by assumption) (by assumption) (by assumption)
  exact mul_le_mul h1 (by assumption) (by assumption) (by positivity)

lemma G_add {r s : ℝ} {a b c : ℕ} (hr : r ≤ G D X Z a b c) (hs : s ≤ G D X Z a b c) :
    r + s ≤ G D X Z a (b + 1) c := by
  have : G D X Z a (b + 1) c = X * G D X Z a b c := by unfold G; ring
  rw [this]
  have := G_pos hD hX hZ a b c
  nlinarith

lemma G_mul {r s : ℝ} {a b c a' b' c' : ℕ} (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (hr : r ≤ G D X Z a b c)
    (hs : s ≤ G D X Z a' b' c') : r * s ≤ G D X Z (a + a') (b + b') (c + c') := by
  have : G D X Z (a + a') (b + b') (c + c') = G D X Z a b c * G D X Z a' b' c' := by
    unfold G; ring
  rw [this]
  exact mul_le_mul hr hs hs0 (G_pos hD hX hZ _ _ _).le

lemma G_pow {r : ℝ} {a b c : ℕ} (hr0 : 0 ≤ r) (hr : r ≤ G D X Z a b c) (k : ℕ) :
    r ^ k ≤ G D X Z (a * k) (b * k) (c * k) := by
  have : G D X Z (a * k) (b * k) (c * k) = G D X Z a b c ^ k := by
    unfold G; rw [mul_pow, mul_pow, pow_mul, pow_mul, pow_mul]
  rw [this]
  exact pow_le_pow_left₀ hr0 hr k

lemma G_X (a b c : ℕ) (hb : 1 ≤ b) : X ≤ G D X Z a b c := by
  have h : X ≤ G D X Z 0 1 0 := by unfold G; simp
  exact h.trans (G_mono hD hX hZ (Nat.zero_le _) hb (Nat.zero_le _))

lemma G_nat (k : ℕ) (a b c : ℕ) (hb : k ≤ b) : (k : ℝ) ≤ G D X Z a b c := by
  have h : (k : ℝ) ≤ G D X Z 0 k 0 := by unfold G; simpa using natW X hX k
  exact h.trans (G_mono hD hX hZ (Nat.zero_le _) hb (Nat.zero_le _))

lemma G_Z (a b c : ℕ) (hc : 1 ≤ c) : Z ≤ G D X Z a b c := by
  have h : Z ≤ G D X Z 0 0 1 := by unfold G; simp
  exact h.trans (G_mono hD hX hZ (Nat.zero_le _) (Nat.zero_le _) hc)

lemma G_D (a b c : ℕ) (ha : 1 ≤ a) : D ≤ G D X Z a b c := by
  have h : D ≤ G D X Z 1 0 0 := by unfold G; simp
  exact h.trans (G_mono hD hX hZ ha (Nat.zero_le _) (Nat.zero_le _))

end G

/-! ### The FPT bound -/

lemma two_pow_ge (k : ℕ) : k ≤ 2 ^ k := (Nat.lt_two_pow_self).le

lemma cube_le (d : ℕ) : d ^ 3 ≤ 2 ^ (3 * d) := by
  rw [pow_mul]; have := two_pow_ge d
  calc d ^ 3 ≤ (2 ^ d) ^ 3 := Nat.pow_le_pow_left this 3
    _ = (2 ^ 3) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]

set_option maxHeartbeats 2000000 in
lemma fpt_exp (a b c E : ℕ) (τ d n L : ℕ) (hτ : 1 ≤ τ) (hd : 1 ≤ d) (hL : 1 ≤ L) (hτL : τ < 2 ^ (L + 1))
    (hn : n ≤ τ * 2 ^ d * (d + 1)) :
    (2 ^ (a * d ^ 3) * 4 ^ b * ((E + 1) * (n + 1)) ^ ((E + 1) * (n + 1) * c) : ℕ) ≤
      2 ^ (τ * L * 2 ^ ((a + 2 * b + 2 * c * (E + 1) * (E + 6) + 12) * d)) := by
  set K := a + 2 * b + 2 * c * (E + 1) * (E + 6) + 12 with hK
  have hd1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have hE := two_pow_ge (E + 1)
  -- n + 1 ≤ 2 τ 4^d
  have h4 : (4 : ℕ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
  have hn1 : n + 1 ≤ 2 * τ * 4 ^ d := by
    have : τ * 2 ^ d * (d + 1) ≤ τ * 4 ^ d := by
      rw [h4, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd1)
    have : 1 ≤ τ * 4 ^ d := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  -- (E+1)(n+1) ≤ 2^m
  set m := E + 1 + L + 1 + 2 * d + 1 with hm
  have hmB : (E + 1) * (n + 1) ≤ 2 ^ m := by
    have : 2 * τ * 4 ^ d ≤ 2 ^ (1 + (L + 1) + 2 * d) := by
      rw [pow_add, pow_add, pow_mul]; norm_num
      have : τ ≤ 2 ^ (L + 1) := hτL.le
      nlinarith [Nat.one_le_two_pow (n := L + 1), Nat.one_le_pow d 4 (by norm_num)]
    calc (E + 1) * (n + 1) ≤ 2 ^ (E + 1) * 2 ^ (1 + (L + 1) + 2 * d) :=
          Nat.mul_le_mul hE (hn1.trans this)
      _ = 2 ^ m := by rw [← pow_add]; congr 1; omega
  -- the three factors as powers of two
  have f1 : ((E + 1) * (n + 1)) ^ ((E + 1) * (n + 1) * c) ≤ 2 ^ (m * ((E + 1) * (n + 1) * c)) := by
    calc ((E + 1) * (n + 1)) ^ ((E + 1) * (n + 1) * c) ≤ (2 ^ m) ^ ((E + 1) * (n + 1) * c) :=
          Nat.pow_le_pow_left hmB _
      _ = 2 ^ (m * ((E + 1) * (n + 1) * c)) := by rw [← pow_mul]
  have f2 : (4 : ℕ) ^ b = 2 ^ (2 * b) := by rw [pow_mul]; norm_num
  have hprod : 2 ^ (a * d ^ 3) * 4 ^ b * ((E + 1) * (n + 1)) ^ ((E + 1) * (n + 1) * c) ≤
      2 ^ (a * d ^ 3 + 2 * b + m * ((E + 1) * (n + 1) * c)) := by
    rw [pow_add, pow_add, f2]; exact Nat.mul_le_mul_left _ f1
  refine hprod.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  -- exponent arithmetic
  have hτL1 : 1 ≤ τ * L := Nat.one_le_iff_ne_zero.2 (by positivity)
  have e8 : 8 ^ d ≤ 2 ^ (3 * d) := by rw [pow_mul]; norm_num
  have hK1 : 2 ^ ((K - 0) * d) = 2 ^ (K * d) := rfl
  -- term 1
  have t1 : a * d ^ 3 ≤ a * 2 ^ (3 * d) := Nat.mul_le_mul_left _ (cube_le d)
  -- term 3: m * ((E+1)(n+1)c) ≤ L (E+2d+3) * (E+1) * 2 τ 4^d * c
  have hmL : m ≤ L * (E + 2 * d + 4) := by rw [hm]; nlinarith
  have t3 : m * ((E + 1) * (n + 1) * c) ≤ τ * L * (2 * c * (E + 1) * (E + 2 * d + 4) * 4 ^ d) := by
    have : (E + 1) * (n + 1) * c ≤ (E + 1) * (2 * τ * 4 ^ d) * c :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn1)
    calc m * ((E + 1) * (n + 1) * c) ≤ (L * (E + 2 * d + 4)) * ((E + 1) * (2 * τ * 4 ^ d) * c) :=
          Nat.mul_le_mul hmL this
      _ = τ * L * (2 * c * (E + 1) * (E + 2 * d + 4) * 4 ^ d) := by ring
  -- bound (E + 2d + 4) ≤ (E + 6) 2^d
  have hE2 : E + 2 * d + 4 ≤ (E + 6) * 2 ^ d := by
    have : 2 * d ≤ 2 * 2 ^ d := by have := two_pow_ge d; omega
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    nlinarith
  have h8 : 4 ^ d * 2 ^ d = 8 ^ d := by rw [← mul_pow]; norm_num
  set P := 2 * c * (E + 1) * (E + 6) with hP
  have hPle : P ≤ 2 ^ P := two_pow_ge P
  have t3' : 2 * c * (E + 1) * (E + 2 * d + 4) * 4 ^ d ≤ 2 ^ ((P + 3) * d) := by
    calc 2 * c * (E + 1) * (E + 2 * d + 4) * 4 ^ d ≤ 2 * c * (E + 1) * ((E + 6) * 2 ^ d) * 4 ^ d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hE2)
      _ = P * 8 ^ d := by rw [hP, ← h8]; ring
      _ ≤ 2 ^ P * 2 ^ (3 * d) := Nat.mul_le_mul hPle e8
      _ = 2 ^ (P + 3 * d) := by rw [pow_add]
      _ ≤ 2 ^ ((P + 3) * d) := Nat.pow_le_pow_right (by norm_num) (by have := Nat.le_mul_of_pos_right P hd; rw [add_mul]; omega)
  have t1' : a * 2 ^ (3 * d) ≤ 2 ^ ((a + 3) * d) := by
    calc a * 2 ^ (3 * d) ≤ 2 ^ a * 2 ^ (3 * d) := Nat.mul_le_mul_right _ (two_pow_ge a)
      _ = 2 ^ (a + 3 * d) := by rw [pow_add]
      _ ≤ 2 ^ ((a + 3) * d) := Nat.pow_le_pow_right (by norm_num) (by have := Nat.le_mul_of_pos_right a hd; rw [add_mul]; omega)
  have t2' : 2 * b ≤ 2 ^ ((2 * b) * d) := by
    calc 2 * b ≤ 2 ^ (2 * b) := two_pow_ge _
      _ ≤ 2 ^ ((2 * b) * d) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hd)
  have m1 : 2 ^ ((a + 3) * d) ≤ 2 ^ ((K - 2) * d) := Nat.pow_le_pow_right (by norm_num)
    (Nat.mul_le_mul_right _ (by omega))
  have m2 : 2 ^ ((2 * b) * d) ≤ 2 ^ ((K - 2) * d) := Nat.pow_le_pow_right (by norm_num)
    (Nat.mul_le_mul_right _ (by omega))
  have m3 : 2 ^ ((P + 3) * d) ≤ 2 ^ ((K - 2) * d) := Nat.pow_le_pow_right (by norm_num)
    (Nat.mul_le_mul_right _ (by omega))
  have m4 : 4 * 2 ^ ((K - 2) * d) ≤ 2 ^ (K * d) := by
    have : K * d = (K - 2) * d + 2 * d := by
      rw [← add_mul]; congr 1
    rw [this, pow_add]
    have : 4 ≤ 2 ^ (2 * d) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [mul_comm (2 ^ ((K - 2) * d))]; exact Nat.mul_le_mul_right _ this
  -- combine
  have hQ := Nat.one_le_two_pow (n := (K - 2) * d)
  calc a * d ^ 3 + 2 * b + m * ((E + 1) * (n + 1) * c)
      ≤ τ * L * 2 ^ ((K - 2) * d) + τ * L * 2 ^ ((K - 2) * d) +
          τ * L * 2 ^ ((K - 2) * d) := by
        have e1 : a * d ^ 3 ≤ τ * L * 2 ^ ((K - 2) * d) :=
          (t1.trans (t1'.trans m1)).trans (Nat.le_mul_of_pos_left _ hτL1)
        have e2 : 2 * b ≤ τ * L * 2 ^ ((K - 2) * d) :=
          (t2'.trans m2).trans (Nat.le_mul_of_pos_left _ hτL1)
        have e3 : m * ((E + 1) * (n + 1) * c) ≤ τ * L * 2 ^ ((K - 2) * d) :=
          t3.trans (Nat.mul_le_mul_left _ (t3'.trans m3))
        omega
    _ ≤ τ * L * 2 ^ (K * d) := by
        have := Nat.mul_le_mul_left (τ * L) m4
        nlinarith

end IntConeFPT.L13Y

namespace IntConeFPT.L13Y

theorem fpt_final_explicit (a b c E : ℕ) : ∀ τ d n A : ℕ, 1 ≤ τ → 1 ≤ d → 1 ≤ A →
    n ≤ τ * 2 ^ d * (d + 1) →
    (2 : ℝ) ^ (a * d ^ 3) * ((A : ℝ) + 2) ^ b *
      ((((E + 1) * (n + 1)) ^ ((E + 1) * (n + 1)) : ℕ) : ℝ) ^ c ≤
        fptBound (a + 2 * b + 2 * c * (E + 1) * (E + 6) + 12 + b) τ d A := by
  intro τ d n A hτ hd hA hn
  set K := a + 2 * b + 2 * c * (E + 1) * (E + 6) + 12 with hK
  set L := Nat.log 2 (τ + 1) with hL
  have hL1 : 1 ≤ L := Nat.log_pos (by norm_num) (by omega)
  have hτL : τ < 2 ^ (L + 1) := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (τ + 1)
    rw [Nat.succ_eq_add_one, ← hL] at h; omega
  have hnat := fpt_exp a b c E τ d n L hτ hd hL1 hτL hn
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  -- (A+2)^b ≤ 4^b A^b
  have hA2 : ((A : ℝ) + 2) ^ b ≤ (4 : ℝ) ^ b * (A : ℝ) ^ b := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) b
  have hZ : ((((E + 1) * (n + 1)) ^ ((E + 1) * (n + 1)) : ℕ) : ℝ) ^ c =
      ((((E + 1) * (n + 1)) ^ ((E + 1) * (n + 1) * c) : ℕ) : ℝ) := by
    push_cast; rw [← pow_mul]
  have hnatR : (2 : ℝ) ^ (a * d ^ 3) * (4 : ℝ) ^ b *
      ((((E + 1) * (n + 1)) ^ ((E + 1) * (n + 1) * c) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (τ * L * 2 ^ (K * d)) := by
    exact_mod_cast hnat
  have hexp : ((τ * L * 2 ^ (K * d) : ℕ) : ℝ) ≤
      (τ : ℝ) * Real.logb 2 ((τ : ℝ) + 1) * (2 : ℝ) ^ (((K + b : ℕ) : ℝ) * (d : ℝ)) := by
    have h1 : (L : ℝ) ≤ Real.logb 2 ((τ : ℝ) + 1) := by
      have := Real.natLog_le_logb (τ + 1) 2; push_cast at this; exact this
    have h2 : ((2 ^ (K * d) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((K + b : ℕ) : ℝ) * (d : ℝ)) := by
      rw [← Nat.cast_mul, Real.rpow_natCast]; push_cast
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega))
    push_cast
    have : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (K * d) := by positivity
    calc (τ : ℝ) * L * 2 ^ (K * d) ≤ (τ : ℝ) * Real.logb 2 ((τ : ℝ) + 1) * 2 ^ (K * d) := by gcongr
      _ ≤ _ := by
        gcongr
        · have := Real.logb_nonneg (b := 2) (by norm_num) (show (1 : ℝ) ≤ (τ : ℝ) + 1 by linarith)
          positivity
        · exact_mod_cast h2
  have hpow : (2 : ℝ) ^ (τ * L * 2 ^ (K * d)) ≤
      (2 : ℝ) ^ ((τ : ℝ) * Real.logb 2 ((τ : ℝ) + 1) * (2 : ℝ) ^ (((K + b : ℕ) : ℝ) * (d : ℝ))) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hAb : (A : ℝ) ^ b ≤ (A : ℝ) ^ (K + b) := pow_le_pow_right₀ hA1 (by omega)
  unfold fptBound
  rw [hZ]
  have hAbR : (A : ℝ) ^ (K + b) = (A : ℝ) ^ (((K + b : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
  calc (2 : ℝ) ^ (a * d ^ 3) * ((A : ℝ) + 2) ^ b *
        ((((E + 1) * (n + 1)) ^ ((E + 1) * (n + 1) * c) : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (a * d ^ 3) * ((4 : ℝ) ^ b * (A : ℝ) ^ b) *
        ((((E + 1) * (n + 1)) ^ ((E + 1) * (n + 1) * c) : ℕ) : ℝ) := by gcongr
    _ = ((2 : ℝ) ^ (a * d ^ 3) * (4 : ℝ) ^ b *
        ((((E + 1) * (n + 1)) ^ ((E + 1) * (n + 1) * c) : ℕ) : ℝ)) * (A : ℝ) ^ b := by ring
    _ ≤ (2 : ℝ) ^ (τ * L * 2 ^ (K * d)) * (A : ℝ) ^ (K + b) := by
        gcongr
    _ ≤ _ := by
        rw [hAbR]; gcongr

end IntConeFPT.L13Y

namespace IntConeFPT.L13Y

/-- One-parameter bound shape. -/
noncomputable def H (D X Z : ℝ) (e : ℕ) : ℝ := G D X Z e e e

section H
variable {D X Z : ℝ} (hD : 1 ≤ D) (hX : 2 ≤ X) (hZ : 1 ≤ Z)
include hD hX hZ

lemma H_pos (e : ℕ) : 0 < H D X Z e := G_pos hD hX hZ e e e
lemma one_le_H (e : ℕ) : 1 ≤ H D X Z e := one_le_G hD hX hZ e e e
lemma H_mono {e f : ℕ} (h : e ≤ f) : H D X Z e ≤ H D X Z f := G_mono hD hX hZ h h h

lemma H_add {r s : ℝ} {e f : ℕ} (hr : r ≤ H D X Z e) (hs : s ≤ H D X Z f) :
    r + s ≤ H D X Z (e + f + 1) := by
  have h1 := G_add hD hX hZ (hr.trans (H_mono hD hX hZ (Nat.le_add_right e f)))
    (hs.trans (H_mono hD hX hZ (Nat.le_add_left f e)))
  exact h1.trans (G_mono hD hX hZ (by omega) le_rfl (by omega))

lemma H_mul {r s : ℝ} {e f : ℕ} (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (hr : r ≤ H D X Z e) (hs : s ≤ H D X Z f) :
    r * s ≤ H D X Z (e + f) := G_mul hD hX hZ hr0 hs0 hr hs

lemma H_pow {r : ℝ} {e : ℕ} (hr0 : 0 ≤ r) (hr : r ≤ H D X Z e) (k : ℕ) : r ^ k ≤ H D X Z (e * k) :=
  G_pow hD hX hZ hr0 hr k

lemma H_nat (k : ℕ) : (k : ℝ) ≤ H D X Z k := G_nat hD hX hZ k k k k le_rfl
lemma H_X : X ≤ H D X Z 1 := G_X hD hX hZ 1 1 1 le_rfl
lemma H_Z : Z ≤ H D X Z 1 := G_Z hD hX hZ 1 1 1 le_rfl
lemma H_D : D ≤ H D X Z 1 := G_D hD hX hZ 1 1 1 le_rfl
lemma H_Dpow (k : ℕ) : D ^ k ≤ H D X Z k := by
  have := H_pow hD hX hZ (by linarith) (H_D hD hX hZ) k; simpa using this
lemma H_Xpow (k : ℕ) : X ^ k ≤ H D X Z k := by
  have := H_pow hD hX hZ (by linarith) (H_X hD hX hZ) k; simpa using this
lemma H_one : (1 : ℝ) ≤ H D X Z 0 := one_le_H hD hX hZ 0

end H

lemma H_le_fpt (E CE : ℕ) (τ d n A : ℕ) (hτ : 1 ≤ τ) (hd : 1 ≤ d) (hA : 1 ≤ A)
    (hn : n ≤ τ * 2 ^ d * (d + 1)) :
    H ((2 : ℝ) ^ (d ^ 3)) ((A : ℝ) + 2) ((((CE + 1) * (n + 1)) ^ ((CE + 1) * (n + 1)) : ℕ) : ℝ) E ≤
      fptBound (E + 2 * E + 2 * E * (CE + 1) * (CE + 6) + 12 + E) τ d A := by
  have h := fpt_final_explicit E E E CE τ d n A hτ hd hA hn
  unfold H G; rw [← pow_mul, mul_comm (d ^ 3) E]; exact h

end IntConeFPT.L13Y


namespace IntConeFPT.L13Y

/-- The time bound of the assembled machine, in the `H` calculus. -/
theorem time_calc (CA cpre CE CK c cp cw cm : ℕ) : ∃ e : ℕ,
    ∀ (d A xl cl nn sz Lg S B t Q Ts Tq R Mo : ℕ) (Tm : ℝ),
    (xl : ℝ) ≤ A + cpre * ((A : ℝ) + 2) ^ CA → cl ≤ xl → nn ≤ xl → sz ≤ xl →
    S = (A + nn * (sz + 2) + 2) ^ CA → Lg ≤ sz + 1 →
    B = (CE * (nn + 1)) ^ (CE * (nn + 1)) * (Lg + S + 2) ^ CE →
    t = (cl + 1) ^ CE * B → Q = 2 * cl + 2 + B →
    Ts = 2 ^ (CA * d ^ 3) * (Q + 2) ^ CA + (CK * (nn + 1)) ^ (CK * (nn + 1)) * (Q + 2) ^ CK →
    Tq = c * (Ts + 1) * (2 * Q + cp * Ts + 2) ^ c → R = Q + cw * Tq →
    Tm = 4 * ((t : ℝ) + 1) * ((Tq : ℝ) + Q + R + 4) → (Mo : ℝ) ≤ xl + cm * Tm →
    ((A : ℝ) + 2) ^ CA + Tm + 2 * ((xl : ℝ) + 1) +
        (2 : ℝ) ^ (CA * d ^ 3) * ((Mo : ℝ) + 2) ^ CA + 2 * ((Mo : ℝ) + 1) ≤
      H ((2 : ℝ) ^ (d ^ 3)) ((A : ℝ) + 2)
        ((((CE + CK + 1) * (nn + 1)) ^ ((CE + CK + 1) * (nn + 1)) : ℕ) : ℝ) e := by
  refine ⟨?_, fun d A xl cl nn sz Lg S B t Q Ts Tq R Mo Tm hM0 hcl hnn hsz hS hLg hB ht hQ hTs hTq hR
    hTm hMo => ?_⟩
  rotate_left
  set Zn : ℕ := ((CE + CK + 1) * (nn + 1)) ^ ((CE + CK + 1) * (nn + 1)) with hZn
  have hD : (1 : ℝ) ≤ (2 : ℝ) ^ (d ^ 3) := one_le_pow₀ (by norm_num)
  have hX : (2 : ℝ) ≤ (A : ℝ) + 2 := by have : (0 : ℝ) ≤ A := Nat.cast_nonneg _; linarith
  have hZ : (1 : ℝ) ≤ (Zn : ℝ) := by
    have : 1 ≤ Zn := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
    exact_mod_cast this
  have hZE : (((CE * (nn + 1)) ^ (CE * (nn + 1)) : ℕ) : ℝ) ≤ Zn := by
    exact_mod_cast selfpow_mono (Nat.mul_le_mul_right _ (by omega))
  have hZK : (((CK * (nn + 1)) ^ (CK * (nn + 1)) : ℕ) : ℝ) ≤ Zn := by
    exact_mod_cast selfpow_mono (Nat.mul_le_mul_right _ (by omega))
  have Hn := fun k => H_nat hD hX hZ k
  have H1 := H_one hD hX hZ
  have h2 : (2 : ℝ) ≤ H ((2 : ℝ) ^ (d ^ 3)) ((A : ℝ) + 2) Zn 2 := by exact_mod_cast Hn 2
  have h4 : (4 : ℝ) ≤ H ((2 : ℝ) ^ (d ^ 3)) ((A : ℝ) + 2) Zn 4 := by exact_mod_cast Hn 4
  have a1 : (A : ℝ) ≤ H ((2 : ℝ) ^ (d ^ 3)) ((A : ℝ) + 2) Zn 1 :=
    (by linarith : (A : ℝ) ≤ A + 2).trans (H_X hD hX hZ)
  have a2 := H_Xpow hD hX hZ CA
  have a3 := H_mul hD hX hZ (Nat.cast_nonneg _) (by positivity : (0:ℝ) ≤ ((A:ℝ) + 2) ^ CA) (Hn cpre) a2
  have hxH := hM0.trans (H_add hD hX hZ a1 a3)
  have hclH : (cl : ℝ) ≤ _ := (show (cl : ℝ) ≤ xl by exact_mod_cast hcl).trans hxH
  have hnnH : (nn : ℝ) ≤ _ := (show (nn : ℝ) ≤ xl by exact_mod_cast hnn).trans hxH
  have hszH : (sz : ℝ) ≤ _ := (show (sz : ℝ) ≤ xl by exact_mod_cast hsz).trans hxH
  -- S
  have s1 := H_mul hD hX hZ (Nat.cast_nonneg _) (by positivity : (0:ℝ) ≤ (sz:ℝ) + 2) hnnH
    (H_add hD hX hZ hszH h2)
  have s2 := H_add hD hX hZ (H_add hD hX hZ a1 s1) h2
  have eS : (S : ℝ) = ((A : ℝ) + nn * ((sz : ℝ) + 2) + 2) ^ CA := by rw [hS]; push_cast; ring
  have hSH := (le_of_eq eS).trans <| H_pow hD hX hZ (by positivity) s2 CA
  have hLgH : (Lg : ℝ) ≤ _ := (show (Lg : ℝ) ≤ sz + 1 by exact_mod_cast hLg).trans
    (H_add hD hX hZ hszH H1)
  -- B
  have v1 := H_add hD hX hZ (H_add hD hX hZ hLgH hSH) h2
  have v2 := H_pow hD hX hZ (by positivity : (0:ℝ) ≤ (Lg:ℝ) + S + 2) v1 CE
  have eB : (B : ℝ) = (((CE * (nn + 1)) ^ (CE * (nn + 1)) : ℕ) : ℝ) * ((Lg : ℝ) + S + 2) ^ CE := by
    rw [hB]; push_cast; ring
  have hBH := (le_of_eq eB).trans <| H_mul hD hX hZ (Nat.cast_nonneg _)
    (by positivity : (0:ℝ) ≤ ((Lg:ℝ) + S + 2) ^ CE) (hZE.trans (H_Z hD hX hZ)) v2
  -- t
  have w1 := H_pow hD hX hZ (by positivity : (0:ℝ) ≤ (cl:ℝ) + 1) (H_add hD hX hZ hclH H1) CE
  have et : (t : ℝ) = ((cl : ℝ) + 1) ^ CE * B := by rw [ht]; push_cast; ring
  have htH := (le_of_eq et).trans <| H_mul hD hX hZ (by positivity : (0:ℝ) ≤ ((cl:ℝ) + 1) ^ CE)
    (Nat.cast_nonneg _) w1 hBH
  -- Q
  have eQ : (Q : ℝ) = (cl + cl + 2) + B := by rw [hQ]; push_cast; ring
  have hQH := (le_of_eq eQ).trans <| H_add hD hX hZ (H_add hD hX hZ (H_add hD hX hZ hclH hclH) h2) hBH
  -- Ts
  have x1 := H_pow hD hX hZ (by positivity : (0:ℝ) ≤ (Q:ℝ) + 2) (H_add hD hX hZ hQH h2) CA
  have p1 := H_mul hD hX hZ (by positivity : (0:ℝ) ≤ ((2:ℝ) ^ (d ^ 3)) ^ CA)
    (by positivity : (0:ℝ) ≤ ((Q:ℝ) + 2) ^ CA) (H_Dpow hD hX hZ CA) x1
  have x2 := H_pow hD hX hZ (by positivity : (0:ℝ) ≤ (Q:ℝ) + 2) (H_add hD hX hZ hQH h2) CK
  have p2 := H_mul hD hX hZ (Nat.cast_nonneg _) (by positivity : (0:ℝ) ≤ ((Q:ℝ) + 2) ^ CK)
    (hZK.trans (H_Z hD hX hZ)) x2
  have eTs : (Ts : ℝ) = ((2 : ℝ) ^ (d ^ 3)) ^ CA * ((Q : ℝ) + 2) ^ CA +
      (((CK * (nn + 1)) ^ (CK * (nn + 1)) : ℕ) : ℝ) * ((Q : ℝ) + 2) ^ CK := by
    rw [hTs]; push_cast; rw [← pow_mul, mul_comm (d ^ 3) CA]
  have hTsH := (le_of_eq eTs).trans <| H_add hD hX hZ p1 p2
  -- Tq
  have y1 := H_add hD hX hZ hTsH H1
  have y2 := H_add hD hX hZ (H_add hD hX hZ (H_add hD hX hZ hQH hQH)
    (H_mul hD hX hZ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Hn cp) hTsH)) h2
  have y3 := H_pow hD hX hZ (by positivity : (0:ℝ) ≤ (Q:ℝ) + Q + cp * Ts + 2) y2 c
  have eTq : (Tq : ℝ) = (c : ℝ) * ((Ts : ℝ) + 1) * ((Q : ℝ) + Q + cp * Ts + 2) ^ c := by
    rw [hTq]; push_cast; ring
  have hTqH := (le_of_eq eTq).trans <| H_mul hD hX hZ (by positivity) (by positivity)
    (H_mul hD hX hZ (Nat.cast_nonneg _) (by positivity) (Hn c) y1) y3
  -- R
  have eR : (R : ℝ) = (Q : ℝ) + cw * Tq := by rw [hR]; push_cast; ring
  have hRH := (le_of_eq eR).trans <| H_add hD hX hZ hQH
    (H_mul hD hX hZ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Hn cw) hTqH)
  -- Tm
  have z1 := H_mul hD hX hZ (by norm_num : (0:ℝ) ≤ 4) (by positivity : (0:ℝ) ≤ (t:ℝ) + 1) h4
    (H_add hD hX hZ htH H1)
  have z2 := H_add hD hX hZ (H_add hD hX hZ (H_add hD hX hZ hTqH hQH) hRH) h4
  have hTmH := (le_of_eq hTm).trans <| H_mul hD hX hZ (by positivity) (by positivity) z1 z2
  have hTm0 : 0 ≤ Tm := by rw [hTm]; positivity
  have hMoH := hMo.trans (H_add hD hX hZ hxH (H_mul hD hX hZ (Nat.cast_nonneg _) hTm0 (Hn cm) hTmH))
  have o1 := H_pow hD hX hZ (by positivity : (0:ℝ) ≤ (Mo:ℝ) + 2) (H_add hD hX hZ hMoH h2) CA
  have hTpH := H_mul hD hX hZ (by positivity : (0:ℝ) ≤ ((2:ℝ) ^ (d ^ 3)) ^ CA)
    (by positivity : (0:ℝ) ≤ ((Mo:ℝ) + 2) ^ CA) (H_Dpow hD hX hZ CA) o1
  have e2 : (2 : ℝ) ^ (CA * d ^ 3) = ((2 : ℝ) ^ (d ^ 3)) ^ CA := by rw [← pow_mul, mul_comm CA]
  rw [e2]
  have q1 := H_mul hD hX hZ (by norm_num : (0:ℝ) ≤ 2) (by positivity : (0:ℝ) ≤ (xl:ℝ) + 1) h2
    (H_add hD hX hZ hxH H1)
  have q2 := H_mul hD hX hZ (by norm_num : (0:ℝ) ≤ 2) (by positivity : (0:ℝ) ≤ (Mo:ℝ) + 1) h2
    (H_add hD hX hZ hMoH H1)
  exact H_add hD hX hZ (H_add hD hX hZ (H_add hD hX hZ (H_add hD hX hZ a2 hTmH) q1) hTpH) q2

end IntConeFPT.L13Y

namespace IntConeFPT.L13Y
open OnlineCRS.Combine

/-- The frame of the context. -/
def frm (x y : List Sym) : List Sym := x.flatMap (fun s => [(0 : Sym), s]) ++ 1 :: y

lemma frm_length (c y : List Sym) : (frm c y).length = 2 * c.length + 1 + y.length := by
  unfold frm; simp [List.length_flatMap]; ring

lemma frm_head (c y : List Sym) : (frm c y).head? ≠ some 3 := by
  cases c <;> simp [frm]

lemma inW_len (n ρ : ℕ) :
    ((Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat (n, ρ)).map
      bit).length = 2 * n + 1 + Nat.size ρ := by
  simp [Turing.MultiTapeTM.length_encPair, Nat.size_eq_bits_len]

/-- The engine layout of child A. -/
def e13 (I : Instance) (R : Cand I) :
    (Σ t : Fin I.τ, Fin (R t).length) × Fin (I.d + 1) ≃ Fin ((∑ t, (R t).length) * (I.d + 1)) :=
  (Equiv.prodCongr finSigmaFinEquiv (Equiv.refl _)).trans finProdFinEquiv

/-- Block view of an engine vector. -/
def blk13 (I : Instance) (R : Cand I) (x : Fin ((∑ t, (R t).length) * (I.d + 1)) → ℝ) :
    (t : Fin I.τ) → Fin (R t).length → (Fin I.d → ℝ) × ℝ :=
  fun t i => (fun j => x (e13 I R (⟨t, i⟩, Fin.castSucc j)), x (e13 I R (⟨t, i⟩, Fin.last I.d)))

/-- The engine set. -/
def K13 (I : Instance) (R : Cand I) (Nmax : ℕ) (γ : ℚ) :
    Set (Fin ((∑ t, (R t).length) * (I.d + 1)) → ℝ) :=
  {x | blk13 I R x ∈ Khat I R Nmax γ}

lemma box13 (I : Instance) (R : Cand I) (Nmax : ℕ) (γ : ℚ) (ρ : ℝ)
    (hbox : ∀ zn ∈ Khat I R Nmax γ, ∀ t i, 0 ≤ (zn t i).2 ∧ (zn t i).2 ≤ ρ ∧
      ∀ j, |(zn t i).1 j| ≤ ρ) :
    ∀ v ∈ K13 I R Nmax γ, ∀ l, |v l| ≤ ρ := by
  intro v hv l
  obtain ⟨⟨⟨t, i⟩, j⟩, rfl⟩ := (e13 I R).surjective l
  have h := hbox _ hv t i
  rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
  · exact h.2.2 j'
  · show |(blk13 I R v t i).2| ≤ ρ
    exact abs_le.2 ⟨by linarith [h.1, h.2.1], h.2.1⟩

lemma int13 (I : Instance) (R : Cand I)
    (zn : (t : Fin I.τ) → Fin (R t).length → (Fin I.d → ℝ) × ℝ) (hz : IsIntegral zn) :
    ∃ x : Fin ((∑ t, (R t).length) * (I.d + 1)) → ℤ, blk13 I R (fun l => (x l : ℝ)) = zn := by
  choose zI hzI using fun t i => (hz t i).1
  choose nI hnI using fun t i => (hz t i).2
  let f : (Σ t : Fin I.τ, Fin (R t).length) × Fin (I.d + 1) → ℤ := fun p =>
    Fin.lastCases (motive := fun _ => ℤ) (nI p.1.1 p.1.2) (fun j => zI p.1.1 p.1.2 j) p.2
  refine ⟨fun l => f ((e13 I R).symm l), ?_⟩
  funext t i
  refine Prod.ext (funext fun j => ?_) ?_
  · show ((f ((e13 I R).symm (e13 I R (⟨t, i⟩, Fin.castSucc j))) : ℤ) : ℝ) = _
    rw [Equiv.symm_apply_apply]
    simp only [f, Fin.lastCases_castSucc]; exact (hzI t i j).symm
  · show ((f ((e13 I R).symm (e13 I R (⟨t, i⟩, Fin.last I.d))) : ℤ) : ℝ) = _
    rw [Equiv.symm_apply_apply]
    simp only [f, Fin.lastCases_last]; exact (hnI t i).symm

lemma case_bound (cc cp cpi xl ol Q Ts : ℕ) (T : ℝ) (hT0 : 0 ≤ T) (hT : T ≤ Ts) (hx : xl ≤ Q)
    (hol : (ol : ℝ) ≤ xl + cpi * T) (hcpi : cpi ≤ cp) :
    (cc : ℝ) * (T + 1) * ((xl : ℝ) + ol + 2) ^ cc ≤
      ((cc * (Ts + 1) * (2 * Q + cp * Ts + 2) ^ cc : ℕ) : ℝ) := by
  push_cast
  have hxQ : (xl : ℝ) ≤ Q := by exact_mod_cast hx
  have hc : (cpi : ℝ) ≤ cp := by exact_mod_cast hcpi
  have h1 : (cpi : ℝ) * T ≤ cp * Ts :=
    mul_le_mul hc hT hT0 (Nat.cast_nonneg _)
  have h0 : (0 : ℝ) ≤ ol := Nat.cast_nonneg _
  have h2 : (xl : ℝ) + ol + 2 ≤ 2 * Q + cp * Ts + 2 := by linarith
  have h3 : ((xl : ℝ) + ol + 2) ^ cc ≤ (2 * (Q : ℝ) + cp * Ts + 2) ^ cc :=
    pow_le_pow_left₀ (by positivity) h2 cc
  have h4 : (cc : ℝ) * (T + 1) ≤ cc * ((Ts : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  exact mul_le_mul h4 h3 (by positivity) (by positivity)

set_option maxHeartbeats 4000000 in
theorem main :
    ∃ C : ℕ, ∃ M : Machine, ∀ I : Instance, I.Valid →
      ∀ (Nmax : ℕ) (R : Cand I), IsCandidate I R → ∀ γ : ℚ,
        let inp := encInstance I ++ encNat Nmax ++ [3] ++ encCand R ++ encRat γ ++ [3]
        ∃ o : Option ((t : Fin I.τ) → Fin (R t).length → (Fin I.d → ℤ) × (Fin I.k → ℚ) × ℕ),
          (o = none ↔ ¬ ∃ zn ∈ Khat I R Nmax γ, IsIntegral zn) ∧
          (∀ s, o = some s →
            (fun t i => ((fun j => ((s t i).1 j : ℝ)), (fun j => ((s t i).2.1 j : ℝ)),
              ((s t i).2.2 : ℝ))) ∈ K I R Nmax γ) ∧
          RunsWithin M inp (encLift (R := R) o) (fptBound C I.τ I.d inp.length) := by
  obtain ⟨CA, Pre, Psep, Plift, hA⟩ := IntConeFPT.lemma13_khat_oracle
  obtain ⟨CK, Plat, hK⟩ := IntConeFPT.kannan_lattice_machine
  obtain ⟨cc, Wc, hWc⟩ := IntConeFPT.runsWithin_case Psep Plat
  obtain ⟨CE, OM, hE⟩ := IntConeFPT.int_feasibility_lattice_oracle
  obtain ⟨Wm, hWm⟩ := IntConeFPT.oracle_substitution OM Wc
  obtain ⟨W1, hW1⟩ := IntConeFPT.runsWithin_chain Pre Wm
  obtain ⟨W, hW⟩ := IntConeFPT.runsWithin_chain W1 Plift
  obtain ⟨cpre, hcpre⟩ := out_len Pre
  obtain ⟨cs, hcs⟩ := out_len Psep
  obtain ⟨ck, hck⟩ := out_len Plat
  obtain ⟨cw, hcw⟩ := out_len Wc
  obtain ⟨cm, hcm⟩ := out_len Wm
  obtain ⟨O, hO⟩ := exists_oracle Wc
  obtain ⟨e, he⟩ := time_calc CA cpre CE CK cc (cs + ck) cw cm
  refine ⟨e + 2 * e + 2 * e * (CE + CK + 1) * (CE + CK + 6) + 12 + e, W,
    fun I hI Nmax R hR γ => ?_⟩
  intro inp
  obtain ⟨Mb, -, -, hA1⟩ := hA I hI
  obtain ⟨hbox, hpre, sep, hsN, hsS, hht, hPsep, hPl0, hPl1⟩ := hA1 Nmax R hR γ
  -- abbreviations
  obtain ⟨ctx, hctx⟩ : ∃ c, c = frm inp (OnlineCRS.Combine.encNat Mb) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ m, m = max 1 (Nmax * Mb) := ⟨_, rfl⟩
  have hPsep' : ∀ y : List ℤ, RunsWithin Psep (frm ctx ((Turing.MultiTapeTM.encList Turing.MultiTapeTM.encIntBin y).map bit))
      (0 :: (Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encList Encoding.encRat) ((sep (fun l => y.getD l 0)).map List.ofFn)).map bit)
      ((2 : ℝ) ^ (CA * I.d ^ 3) * (((frm ctx ((Turing.MultiTapeTM.encList Turing.MultiTapeTM.encIntBin y).map bit)).length : ℝ) + 2) ^ CA) := by
    intro y; rw [hctx]; have h := hPsep y; beta_reduce at h; exact h
  obtain ⟨S, hS⟩ : ∃ m, m = (inp.length + (∑ t, (R t).length) * (I.d + 1) * (Nat.size ρ + 2) + 2) ^ CA :=
    ⟨_, rfl⟩
  have hht' : ∀ (y : Fin ((∑ t, (R t).length) * (I.d + 1)) → ℤ) c, sep y = some c → ∀ l,
      |(c l).num| ≤ ((2 ^ S : ℕ) : ℤ) ∧ (c l).den ≤ 2 ^ S := by
    intro y c h l; have := hht y c h l; beta_reduce at this; rw [hS, hρ]; exact this
  have hsep' : ∀ y : Fin ((∑ t, (R t).length) * (I.d + 1)) → ℤ,
      (sep y = none → (fun i => (y i : ℝ)) ∈ K13 I R Nmax γ) ∧
      ∀ c, sep y = some c → ∀ x ∈ K13 I R Nmax γ, ∑ i, (c i : ℝ) * x i < ∑ i, (c i : ℝ) * (y i : ℝ) := by
    intro y
    refine ⟨fun h => ?_, fun c h x hx => ?_⟩
    · have := hsN y h; beta_reduce at this; exact this
    · have := hsS y c h x; beta_reduce at this; exact this hx
  have hbox' : ∀ v ∈ K13 I R Nmax γ, ∀ i, |v i| ≤ (ρ : ℝ) := by
    rw [hρ]; exact box13 I R Nmax γ _ hbox
  have hpre' : RunsWithin Pre inp (frm ctx ((Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encNat ((∑ t, (R t).length) * (I.d + 1), ρ)).map bit))
      (((inp.length : ℝ) + 2) ^ CA) := by
    have h := hpre; beta_reduce at h; rw [hctx, hρ]; exact h
  have hPl0' : RunsWithin Plift (frm ctx [0]) (encLift (R := R) none)
      ((2 : ℝ) ^ (CA * I.d ^ 3) * (((frm ctx [0]).length : ℝ) + 2) ^ CA) := by
    have h := hPl0; beta_reduce at h; rw [hctx]; exact h
  have hPl1' : ∀ y : Fin ((∑ t, (R t).length) * (I.d + 1)) → ℤ,
      (fun l => (y l : ℝ)) ∈ K13 I R Nmax γ →
      ∃ s : (t : Fin I.τ) → Fin (R t).length → (Fin I.d → ℤ) × (Fin I.k → ℚ) × ℕ,
        (fun t i => ((fun j => ((s t i).1 j : ℝ)), (fun j => ((s t i).2.1 j : ℝ)),
          ((s t i).2.2 : ℝ))) ∈ K I R Nmax γ ∧
        RunsWithin Plift (frm ctx (1 :: (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encIntBin
          (List.ofFn y)).map bit)) (encLift (R := R) (some s))
          ((2 : ℝ) ^ (CA * I.d ^ 3) * (((frm ctx (1 :: (Turing.MultiTapeTM.encList
            Turing.MultiTapeTM.encIntBin (List.ofFn y)).map bit)).length : ℝ) + 2) ^ CA) := by
    intro y hy
    obtain ⟨s, -, hsK, hr⟩ := hPl1 y hy
    refine ⟨s, hsK, ?_⟩
    beta_reduce at hr; rw [hctx]; exact hr
  have hD := hE ctx _ ρ S (K13 I R Nmax γ) sep
  dsimp only at hD
  obtain ⟨out, hrun, hres⟩ := hD hht' hsep' hbox' O
    (fun y => hO _ _ _ ((hWc _ _ _ (by positivity)).1 (frm_head _ _) (hPsep' y))) (by
      intro k G bZ hG hdet
      have h2 := hK k G bZ; dsimp only at h2
      obtain ⟨⟨b', hU, hH, hSR, hr0⟩, h1⟩ := h2 hG hdet
      refine ⟨⟨b', hU, hH, hSR, hO _ _ _ ((hWc _ _ _ (by positivity)).2 hr0)⟩, ?_⟩
      rintro p i R2 ⟨hHKZ, hik, ht⟩
      obtain ⟨L, hL1, hL2, hr1⟩ := h1 hHKZ p i R2 hik ht
      exact ⟨L, hL1, hL2, hO _ _ _ ((hWc _ _ _ (by positivity)).2 hr1)⟩)
  -- sizes
  obtain ⟨N, hN⟩ : ∃ m, m = (∑ t, (R t).length) * (I.d + 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ m, m = (CE * (N + 1)) ^ (CE * (N + 1)) * (Nat.log 2 (ρ + 2) + S + 2) ^ CE :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ m, m = 2 * ctx.length + 2 + B := ⟨_, rfl⟩
  obtain ⟨Ts, hTs⟩ : ∃ m, m = 2 ^ (CA * I.d ^ 3) * (Q + 2) ^ CA +
      (CK * (N + 1)) ^ (CK * (N + 1)) * (Q + 2) ^ CK := ⟨_, rfl⟩
  obtain ⟨Tq, hTq⟩ : ∃ m, m = cc * (Ts + 1) * (2 * Q + (cs + ck) * Ts + 2) ^ cc := ⟨_, rfl⟩
  obtain ⟨Rn, hRn⟩ : ∃ m, m = Q + cw * Tq := ⟨_, rfl⟩
  have hQ2 : ((Q : ℝ) + 2) ^ CA * 2 ^ (CA * I.d ^ 3) ≤ (Ts : ℝ) := by
    rw [hTs]; push_cast
    have : (0 : ℝ) ≤ ((CK : ℝ) * (N + 1)) ^ (CK * (N + 1)) * ((Q : ℝ) + 2) ^ CK := by positivity
    linarith
  have hsub := hWm O _ _ _ _ Q Rn (Tq : ℝ) (Nat.cast_nonneg _) hrun (by
    intro q hq
    rcases hq with ⟨y, rfl, hy⟩ | ⟨w, rfl, hw, k, G, bZ, hk, hG, hdet, hw'⟩
    · have hy' : ((Turing.MultiTapeTM.encList Turing.MultiTapeTM.encIntBin y).map bit).length ≤ B := by
        rw [hB, hN]; exact hy
      have r := (hWc _ _ _ (by positivity)).1 (frm_head _ _) (hPsep' y)
      have hOq := hO _ _ _ r
      have hlen := hcs _ _ _ (hPsep' y)
      have hxl : (frm ctx ((Turing.MultiTapeTM.encList Turing.MultiTapeTM.encIntBin y).map bit)).length
          ≤ Q := by rw [frm_length, hQ]; omega
      have hxlR : ((frm ctx ((Turing.MultiTapeTM.encList Turing.MultiTapeTM.encIntBin y).map bit)).length
          : ℝ) ≤ Q := by exact_mod_cast hxl
      have hT1 : (2 : ℝ) ^ (CA * I.d ^ 3) * (((frm ctx ((Turing.MultiTapeTM.encList
          Turing.MultiTapeTM.encIntBin y).map bit)).length : ℝ) + 2) ^ CA ≤ Ts := by
        refine le_trans ?_ hQ2
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) CA)
          (by positivity)
      have hb := case_bound cc (cs + ck) cs _ _ Q Ts _ (by positivity) hT1 hxl hlen (by omega)
      rw [← hTq] at hb
      have r' := rw_mono' r hb
      show _ ∧ (O (frm ctx ((Turing.MultiTapeTM.encList Turing.MultiTapeTM.encIntBin y).map bit))).length
        ≤ Rn ∧ RunsWithin Wc _ (O (frm ctx ((Turing.MultiTapeTM.encList Turing.MultiTapeTM.encIntBin y).map
          bit))) _
      rw [hOq]
      have hol := hcw _ _ _ r'
      refine ⟨hxl, ?_, r'⟩
      have : ((0 :: (Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encList Encoding.encRat)
          ((sep (fun l => y.getD l 0)).map List.ofFn)).map bit).length : ℝ) ≤ (Rn : ℝ) := by
        rw [hRn]; push_cast; linarith
      exact_mod_cast this
    · have hex : ∃ a, RunsWithin Plat w a
          (((CK * (k + 1) : ℕ) : ℝ) ^ (CK * (k + 1)) * ((w.length : ℝ) + 2) ^ CK) := by
        have h2 := hK k G bZ; dsimp only at h2
        rcases hw' with rfl | ⟨p, i, R2, ⟨hHKZ, hik, ht⟩, rfl⟩
        · obtain ⟨⟨b', -, -, -, hr0⟩, -⟩ := h2 hG hdet; exact ⟨_, hr0⟩
        · obtain ⟨L, -, -, hr1⟩ := (h2 hG hdet).2 hHKZ p i R2 hik ht; exact ⟨_, hr1⟩
      obtain ⟨a, ha⟩ := hex
      have hw2 : w.length ≤ B := by rw [hB, hN]; exact hw
      have hwQ : w.length ≤ Q := by omega
      have r := (hWc w a _ (by positivity)).2 ha
      have hOq := hO _ _ _ r
      have hlen := hck _ _ _ ha
      have hT1 : ((CK * (k + 1) : ℕ) : ℝ) ^ (CK * (k + 1)) * ((w.length : ℝ) + 2) ^ CK ≤ Ts := by
        rw [hTs]; push_cast
        have hkN : k ≤ N := by rw [hN]; exact hk
        have h1 : (((CK * (k + 1)) ^ (CK * (k + 1)) : ℕ) : ℝ) ≤
            (((CK * (N + 1)) ^ (CK * (N + 1)) : ℕ) : ℝ) := by
          exact_mod_cast selfpow_mono (Nat.mul_le_mul_left _ (by omega))
        push_cast at h1
        have h3 : ((w.length : ℝ) + 2) ^ CK ≤ ((Q : ℝ) + 2) ^ CK :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : w.length + 2 ≤ Q + 2)) CK
        have h4 := mul_le_mul h1 h3 (by positivity) (by positivity)
        have : (0 : ℝ) ≤ 2 ^ (CA * I.d ^ 3) * ((Q : ℝ) + 2) ^ CA := by positivity
        linarith
      have hb := case_bound cc (cs + ck) ck _ _ Q Ts _ (by positivity) hT1 hwQ hlen (by omega)
      rw [← hTq] at hb
      have r' := rw_mono' r hb
      rw [hOq]
      have hol := hcw _ _ _ r'
      simp only [List.length_cons] at hol
      refine ⟨by simp only [List.length_cons]; omega, ?_, r'⟩
      have : (a.length : ℝ) ≤ (Rn : ℝ) := by
        rw [hRn]; push_cast
        have : ((w.length : ℝ) + 1) ≤ Q := by exact_mod_cast (by omega : w.length + 1 ≤ Q)
        push_cast at hol; linarith
      exact_mod_cast this)
  obtain ⟨t, ht⟩ : ∃ m, m = (ctx.length + 1) ^ CE * B := ⟨_, rfl⟩
  obtain ⟨Tm, hTm⟩ : ∃ T : ℝ, T = 4 * ((t : ℝ) + 1) * ((Tq : ℝ) + Q + Rn + 4) := ⟨_, rfl⟩
  rw [← hN] at hpre'
  have hsub' : RunsWithin Wm (frm ctx ((Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encNat (N, ρ)).map bit)) (frm ctx out) Tm := by
    rw [hTm, ht, hB, hN]; exact hsub
  have hx0 : (frm ctx ((Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encNat (N, ρ)).map bit)).length = 2 * ctx.length + 1 + (2 * N + 1 + Nat.size ρ) := by
    rw [frm_length, inW_len]
  have hM0 := hcpre _ _ _ hpre'
  have hnB : N ≤ I.τ * 2 ^ I.d * (I.d + 1) := by
    rw [hN]
    apply Nat.mul_le_mul_right
    calc (∑ t, (R t).length) ≤ ∑ _t : Fin I.τ, 2 ^ I.d := Finset.sum_le_sum fun t _ => (hR t).2
      _ = I.τ * 2 ^ I.d := by simp
  have hA1 : 1 ≤ inp.length := by
    show 1 ≤ (encInstance I ++ encNat Nmax ++ [3] ++ encCand R ++ encRat γ ++ [3]).length
    simp; omega
  have htime : ∀ Mo : ℕ, (Mo : ℝ) ≤ (frm ctx ((Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encNat (N, ρ)).map bit)).length + cm * Tm →
      ((inp.length : ℝ) + 2) ^ CA + Tm + 2 * (((frm ctx ((Turing.MultiTapeTM.encPair
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat (N, ρ)).map bit)).length : ℝ) + 1) +
        (2 : ℝ) ^ (CA * I.d ^ 3) * ((Mo : ℝ) + 2) ^ CA + 2 * ((Mo : ℝ) + 1) ≤
      fptBound (e + 2 * e + 2 * e * (CE + CK + 1) * (CE + CK + 6) + 12 + e) I.τ I.d inp.length := by
    intro Mo hMo
    exact (he I.d inp.length _ ctx.length N (Nat.size ρ) (Nat.log 2 (ρ + 2)) S B t Q Ts Tq Rn Mo Tm
      hM0 (by omega) (by omega) (by omega) (by rw [hS, hN]) (log_le_size ρ) hB ht hQ hTs hTq hRn
      hTm hMo).trans
      (H_le_fpt e (CE + CK) I.τ I.d N inp.length hI.one_le_τ hI.one_le_d hA1 hnB)
  rcases hres with ⟨y, hy, hyK⟩ | ⟨hy, hx⟩
  · obtain ⟨s, hsK, hrl⟩ := hPl1' y hyK
    refine ⟨some s, ⟨fun h => absurd h (by simp), fun h => absurd
      ⟨_, hyK, fun t i => ⟨fun j => ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩ h⟩, ?_, ?_⟩
    · intro s' hs'; cases hs'; exact hsK
    · rw [hy] at hsub'
      have r := hW _ _ _ _ _ (hW1 _ _ _ _ _ hpre' hsub') hrl
      exact rw_mono' r (htime _ (hcm _ _ _ hsub'))
  · refine ⟨none, ⟨fun _ => ?_, fun _ => rfl⟩, fun s hs => absurd hs (by simp), ?_⟩
    · rintro ⟨zn, hzn, hint⟩
      obtain ⟨x, hxz⟩ := int13 I R zn hint
      exact hx x (show blk13 I R _ ∈ _ from hxz ▸ hzn)
    · rw [hy] at hsub'
      have r := hW _ _ _ _ _ (hW1 _ _ _ _ _ hpre' hsub') hPl0'
      exact rw_mono' r (htime _ (hcm _ _ _ hsub'))


end IntConeFPT.L13Y
end

open OnlineCRS.Combine IntConeFPT in
theorem solution :
    ∃ C : ℕ, ∃ M : Machine, ∀ I : Instance, I.Valid →
      ∀ (Nmax : ℕ) (R : Cand I), IsCandidate I R → ∀ γ : ℚ,
        let inp := encInstance I ++ encNat Nmax ++ [3] ++ encCand R ++ encRat γ ++ [3]
        ∃ o : Option ((t : Fin I.τ) → Fin (R t).length → (Fin I.d → ℤ) × (Fin I.k → ℚ) × ℕ),
          (o = none ↔ ¬ ∃ zn ∈ Khat I R Nmax γ, IsIntegral zn) ∧
          (∀ s, o = some s →
            (fun t i => ((fun j => ((s t i).1 j : ℝ)), (fun j => ((s t i).2.1 j : ℝ)),
              ((s t i).2.2 : ℝ))) ∈ K I R Nmax γ) ∧
          RunsWithin M inp (encLift (R := R) o) (fptBound C I.τ I.d inp.length) :=
  IntConeFPT.L13Y.main
