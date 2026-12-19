-- Prove2me | solution 1 for TrapClifford.lemma_2_9
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-18T12:42:02.095682+00:00
-- url     : https://prove2.me/submissions/e126a19f-c473-4837-9ef8-a354c9b0606a

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN
import Definitions.hex_ad.hex_fe.Def_TrapClifford_Matrix_Trapdoored
import Definitions.hex_20.hex_33.Def_TrapClifford_Matrix_Constructions

set_option autoImplicit false

open scoped ENNReal
open Matrix

open TrapClifford

namespace L29

/-! ### Two runs that differ only in input words that agree modulo `2^w` -/

/-- `s` and `s'` agree in program counter, registers, halting flag and time; every memory cell
either agrees, or holds `B` in `s` and a multiple of `2^w` in `s'`. -/
def Rel (B w : ℕ) (s s' : RAMState) : Prop :=
  s.pc = s'.pc ∧ s.reg = s'.reg ∧ s.halted = s'.halted ∧ s.time = s'.time ∧
    ∀ i, s.mem i = s'.mem i ∨ (s.mem i = B ∧ s'.mem i % 2 ^ w = 0)

lemma load_eq {B w : ℕ} (hB : B % 2 ^ w = 0) {m m' : ℕ → ℕ}
    (hmem : ∀ i, m i = m' i ∨ (m i = B ∧ m' i % 2 ^ w = 0)) (j : ℕ) :
    m j % 2 ^ w = m' j % 2 ^ w := by
  rcases hmem j with h | ⟨h1, h2⟩
  · rw [h]
  · rw [h1, hB, h2]

lemma store_rel {B w : ℕ} {m m' : ℕ → ℕ}
    (hmem : ∀ i, m i = m' i ∨ (m i = B ∧ m' i % 2 ^ w = 0)) (a v : ℕ) :
    ∀ i, Function.update m a v i = Function.update m' a v i ∨
      (Function.update m a v i = B ∧ Function.update m' a v i % 2 ^ w = 0) := by
  intro i
  by_cases hi : i = a
  · subst hi; left; simp
  · simp only [Function.update_of_ne hi]; exact hmem i

lemma rel_step (P : Program) (w r B : ℕ) (hB : B % 2 ^ w = 0) (s s' : RAMState)
    (h : Rel B w s s') : Rel B w (s.step P w r) (s'.step P w r) := by
  obtain ⟨hpc, hreg, hhalt, htime, hmem⟩ := h
  unfold RAMState.step
  rw [← hhalt, ← hpc, ← hreg, ← htime]
  by_cases hh : s.halted = true
  · simp only [hh, if_true]; exact ⟨hpc, hreg, hhalt, htime, hmem⟩
  · simp only [hh, Bool.false_eq_true, if_false]
    rcases hP : P[s.pc]? with _ | ins
    · exact ⟨rfl, rfl, rfl, rfl, hmem⟩
    · cases ins with
      | const d v => exact ⟨rfl, rfl, rfl, rfl, hmem⟩
      | add d a b => exact ⟨rfl, rfl, rfl, rfl, hmem⟩
      | sub d a b => exact ⟨rfl, rfl, rfl, rfl, hmem⟩
      | mul d a b => exact ⟨rfl, rfl, rfl, rfl, hmem⟩
      | div d a b => exact ⟨rfl, rfl, rfl, rfl, hmem⟩
      | lt d a b => exact ⟨rfl, rfl, rfl, rfl, hmem⟩
      | load d a =>
        refine ⟨rfl, ?_, rfl, rfl, hmem⟩
        show Function.update s.reg d (s.mem (s.reg a) % 2 ^ w) =
          Function.update s.reg d (s'.mem (s.reg a) % 2 ^ w)
        rw [load_eq hB hmem (s.reg a)]
      | store a v => exact ⟨rfl, rfl, rfl, rfl, store_rel hmem _ _⟩
      | rand d => exact ⟨rfl, rfl, rfl, rfl, hmem⟩
      | jz c t =>
        by_cases hc : s.reg c = 0
        · simp only [hc, if_true]; exact ⟨rfl, rfl, rfl, rfl, hmem⟩
        · simp only [hc, if_false]; exact ⟨rfl, rfl, rfl, rfl, hmem⟩
      | halt => exact ⟨rfl, rfl, rfl, rfl, hmem⟩

lemma rel_run (P : Program) (w B : ℕ) (hB : B % 2 ^ w = 0) (tape : ℕ → ℕ) (x x' : List ℕ)
    (hx : Rel B w (RAMState.init x) (RAMState.init x')) (t : ℕ) :
    Rel B w (run P w tape x t) (run P w tape x' t) := by
  induction t with
  | zero => exact hx
  | succ t ih => exact rel_step P w (tape t) B hB _ _ ih

lemma rel_init (w B : ℕ) : Rel B w (RAMState.init [2, B]) (RAMState.init [2, 0]) := by
  refine ⟨rfl, rfl, rfl, rfl, fun i => ?_⟩
  simp only [RAMState.init]
  rcases i with _ | _ | i
  · left; rfl
  · right; simp
  · left; simp

lemma rel_output {B w : ℕ} {s s' : RAMState} (h : Rel B w s s') (hB : B ∉ s.output) :
    s'.output = s.output := by
  obtain ⟨_, hreg, _, _, hmem⟩ := h
  unfold RAMState.output at *
  rw [← hreg]
  apply List.map_congr_left
  intro i hi
  rcases hmem (s.reg 1 + i) with h1 | ⟨h1, _⟩
  · exact h1.symm
  · exfalso; apply hB; rw [← h1]; exact List.mem_map.mpr ⟨i, hi, rfl⟩

/-! ### From probabilities to runs and back -/

lemma exists_run_of_prob_ne_zero (P : Program) (w : ℕ) (x : List ℕ) (E : List ℕ → Prop)
    (h : prob P w x E ≠ 0) : ∃ (t : ℕ) (τ : Fin t → Fin (2 ^ w)),
      (run P w (tapeOf τ) x t).halted = true ∧ E (run P w (tapeOf τ) x t).output := by
  classical
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  apply h
  unfold prob
  apply ENNReal.iSup_eq_zero.mpr
  intro t
  unfold probWithin
  rw [ENNReal.div_eq_zero_iff]
  left
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro τ _ hτ
  exact hcon t τ hτ.1 hτ.2

lemma prob_ne_zero_of_run (P : Program) (w : ℕ) (x : List ℕ) (E : List ℕ → Prop) (t : ℕ)
    (τ : Fin t → Fin (2 ^ w)) (h1 : (run P w (tapeOf τ) x t).halted = true)
    (h2 : E (run P w (tapeOf τ) x t).output) : prob P w x E ≠ 0 := by
  classical
  intro h0
  have hle : probWithin P w x t E ≤ prob P w x E := le_iSup (fun t => probWithin P w x t E) t
  rw [h0, nonpos_iff_eq_zero] at hle
  unfold probWithin at hle
  rw [ENNReal.div_eq_zero_iff] at hle
  rcases hle with hc | ht
  · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
    exact hc (Finset.mem_univ τ) ⟨h1, h2⟩
  · exact absurd ht (ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num)))

/-! ### The law of Algorithm 1 at `n = 2` -/

lemma alg1_leaf_pos (c B : ℕ) (hB : 2 ≤ B) :
    alg1 (F := ZMod 2) 2 c B 2 (Alg1Tree.leaf 2 0) ≠ 0 := by
  rw [alg1, dif_pos (Or.inl hB), ← PMF.mem_support_iff, PMF.support_map]
  refine ⟨0, ?_, rfl⟩
  unfold unifStrictUpper
  refine (PMF.mem_support_map_iff _ _ _).mpr ⟨fun _ => 0, by simp [PMF.support_uniformOfFintype], ?_⟩
  funext i j
  simp

lemma alg1_node_zero (c : ℕ) (U : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    alg1 (F := ZMod 2) 2 c 0 2 (Alg1Tree.leaf 2 U) = 0 := by
  rw [alg1, dif_neg (by omega), PMF.apply_eq_zero_iff]
  simp [PMF.support_bind, PMF.support_map]

/-! ### An admissible base dimension -/

lemma cube_le_pow (L : ℕ) (hL : 20 ≤ L) : 16 * (L + 1) ^ 3 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have hL2 : 20 * 20 ≤ L * L := Nat.mul_le_mul hL hL
    have h6 : 6 * L + 6 ≤ L ^ 3 := by
      have e : L ^ 3 = L * L * L := by ring
      rw [e]; nlinarith
    calc 16 * (L + 1 + 1) ^ 3 ≤ 2 * (16 * (L + 1) ^ 3) := by nlinarith
      _ ≤ 2 * 2 ^ L := by omega
      _ = 2 ^ (L + 1) := by ring

lemma b_bound : ∃ N : ℕ, ∀ n ≥ N, ⌈8 * Real.logb 2 (n : ℝ) ^ 3⌉₊ ≤ n / 2 ∧ n / 2 ≤ n := by
  refine ⟨2 ^ 20, fun n hn => ⟨?_, Nat.div_le_self _ _⟩⟩
  set L := Nat.log 2 n with hL
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hL20 : 20 ≤ L := by
    rw [hL]; exact Nat.le_log_of_pow_le (by norm_num) hn
  have hpow : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlog : Real.logb 2 (n : ℝ) < L + 1 := by
    have h1 : (n : ℝ) < 2 ^ (L + 1 : ℕ) := by exact_mod_cast hlt
    have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn0) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
    push_cast at h2; exact h2
  have hlog0 : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn0)
  have hcube : 8 * Real.logb 2 (n : ℝ) ^ 3 ≤ ((8 * (L + 1) ^ 3 : ℕ) : ℝ) := by
    push_cast
    have := pow_le_pow_left₀ hlog0 hlog.le 3
    linarith
  calc ⌈8 * Real.logb 2 (n : ℝ) ^ 3⌉₊ ≤ 8 * (L + 1) ^ 3 := Nat.ceil_le.mpr hcube
    _ ≤ 2 ^ L / 2 := by
      have := cube_le_pow L hL20
      rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
    _ ≤ n / 2 := Nat.div_le_div_right hpow

end L29

/-- **Disproof of Lemma 2.9 as formalized.** The base dimension `b(n)` is constrained only for
large `n`, and one machine must work for every such `b`. At `n = 2` the input word `b(2)` is read
only modulo `2^w`; the inputs `[2, B]` with `B = 2^w (S + 2)` (Algorithm 1 outputs a leaf) and
`[2, 0]` (Algorithm 1 outputs an internal node) produce the same output on every random tape
whenever that output does not contain the word `B`. -/
theorem solution : ¬ (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (c : ℕ), 2 < c →
    ∃ (K : ℕ) (circMul : CircMulBuilder F) (P : Machine) (C₀ : ℕ),
      CircMulCorrect circMul ∧ CircMulSize K circMul ∧
      ∀ b : ℕ → ℕ, (∃ N : ℕ, ∀ n ≥ N, ⌈8 * Real.logb 2 n ^ c⌉₊ ≤ b n ∧ b n ≤ n) →
        (∀ n : ℕ, IsPow2 n → ∀ t : Alg1Tree F,
          prob P.prog (wordSize P.κ n) [n, b n]
              (· = t.encode ++ (t.multCircuit circMul).encode) = alg1 n c (b n) n t) ∧
        ∃ μ : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible μ ∧ ∀ n : ℕ, IsPow2 n →
          1 - μ n ≤ (P.probWithin n [n, b n]
            ⌊(C₀ : ℝ) * (n * Real.logb 2 n ^ (c + 1) + n * b n)⌋₊ (fun _ => True)).toReal) := by
  intro h
  obtain ⟨K, circMul, P, C₀, -, -, hP⟩ := h (ZMod 2) 3 (by norm_num)
  obtain ⟨N, hN⟩ := L29.b_bound
  obtain ⟨w, hw⟩ : ∃ w, w = wordSize P.κ 2 := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : List ℕ, o = (Alg1Tree.leaf 2 (0 : Matrix (Fin 2) (Fin 2) (ZMod 2))).encode ++
      ((Alg1Tree.leaf 2 (0 : Matrix (Fin 2) (Fin 2) (ZMod 2))).multCircuit circMul).encode :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ w * (o.sum + 2) := ⟨_, rfl⟩
  have hBmod : B % 2 ^ w = 0 := by rw [hB]; exact Nat.mul_mod_right _ _
  have hBge : o.sum + 2 ≤ B := by
    rw [hB]
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    nlinarith
  have hB2 : 2 ≤ B := by omega
  have hBo : B ∉ o := by
    intro hmem
    have := List.le_sum_of_mem hmem
    omega
  obtain ⟨bB, hbB⟩ : ∃ f : ℕ → ℕ, f = fun n => if n = 2 then B else n / 2 := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ f : ℕ → ℕ, f = fun n => if n = 2 then 0 else n / 2 := ⟨_, rfl⟩
  have hcondB : ∃ N : ℕ, ∀ n ≥ N, ⌈8 * Real.logb 2 n ^ 3⌉₊ ≤ bB n ∧ bB n ≤ n := by
    refine ⟨N + 3, fun n hn => ?_⟩
    have hn2 : n ≠ 2 := by omega
    rw [hbB]
    simp only [hn2, if_false]
    exact hN n (by omega)
  have hcond0 : ∃ N : ℕ, ∀ n ≥ N, ⌈8 * Real.logb 2 n ^ 3⌉₊ ≤ b0 n ∧ b0 n ≤ n := by
    refine ⟨N + 3, fun n hn => ?_⟩
    have hn2 : n ≠ 2 := by omega
    rw [hb0]
    simp only [hn2, if_false]
    exact hN n (by omega)
  have hbB2 : bB 2 = B := by rw [hbB]; simp
  have hb02 : b0 2 = 0 := by rw [hb0]; simp
  have hlawB := (hP bB hcondB).1 2 ⟨1, by norm_num⟩ (Alg1Tree.leaf 2 0)
  have hlaw0 := (hP b0 hcond0).1 2 ⟨1, by norm_num⟩ (Alg1Tree.leaf 2 0)
  rw [hbB2, ← hw, ← ho] at hlawB
  rw [hb02, ← hw, ← ho] at hlaw0
  have hpos : prob P.prog w [2, B] (· = o) ≠ 0 := by
    rw [hlawB]; exact L29.alg1_leaf_pos 3 B hB2
  obtain ⟨t, τ, hhalt, hout⟩ := L29.exists_run_of_prob_ne_zero _ _ _ _ hpos
  have hrel := L29.rel_run P.prog w B hBmod (tapeOf τ) [2, B] [2, 0] (L29.rel_init w B) t
  have hhalt' : (run P.prog w (tapeOf τ) [2, 0] t).halted = true := by
    rw [← hrel.2.2.1]; exact hhalt
  have hout0 : (run P.prog w (tapeOf τ) [2, B] t).output = o := hout
  have hout' : (run P.prog w (tapeOf τ) [2, 0] t).output = o := by
    rw [L29.rel_output hrel (by rw [hout0]; exact hBo)]; exact hout0
  have hne := L29.prob_ne_zero_of_run P.prog w [2, 0] (· = o) t τ hhalt' hout'
  rw [hlaw0] at hne
  exact hne (L29.alg1_node_zero 3 0)
