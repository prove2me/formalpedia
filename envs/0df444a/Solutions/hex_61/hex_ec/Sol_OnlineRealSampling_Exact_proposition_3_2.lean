-- Prove2me | solution 1 for OnlineRealSampling.Exact.proposition_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:04:56.669953+00:00
-- url     : https://prove2.me/submissions/0981540a-af7f-4e29-8ee7-02d245cedd2b

import Mathlib
import Definitions.hex_d5.hex_23.Def_OnlineRealSampling_Exact_Algorithms

open MeasureTheory
open scoped ENNReal
open OnlineRealSampling.Exact

namespace F5P32

variable (w : ℕ)

def testComp (s : EstState) : Charged EstState := do
      let d ← subZ w s.aHi s.aLo
      let u ← subZ w d 2
      let lhs ← mulZ w 4 s.ν
      let ok ← leZ w lhs u
      pure (if ok then { s with u := u, pc := .done } else { s with j := s.j + 1, pc := .qHi })

lemma testComp_val (s : EstState) : (testComp w s).val =
    if 4 * (s.ν : ℤ) ≤ s.aHi - s.aLo - 2 then { s with u := s.aHi - s.aLo - 2, pc := .done }
    else { s with j := s.j + 1, pc := .qHi } := by
  simp [testComp, bind, pure, subZ, mulZ, leZ, bigOp]

lemma testComp_led (s : EstState) : (testComp w s).led.ops = 4 ∧ (testComp w s).led.time =
    (limbs w s.aHi + limbs w s.aLo) + (limbs w (s.aHi - s.aLo) + limbs w 2) +
    (limbs w 4 * limbs w s.ν + limbs w 4 + limbs w s.ν) + (limbs w (4 * s.ν) + limbs w (s.aHi - s.aLo - 2)) := by
  simp [testComp, bind, pure, subZ, mulZ, leZ, bigOp, Ledger.add, Ledger.zero]; ring

variable (O : OracleAccess) (ω : ℕ → Bool)

lemma adv_qHi (c : Config EstState) (h : c.st.pc = .qHi) :
    (estimatePMF w).advance O w ω c = c.apply (estimatePMF w)
      (pure { c.st with aHi := O.φ c.st.x (c.st.j + 1), pc := .qLo }) 0 (O.cost c.st.x (c.st.j + 1) + 1) 1 := by
  simp [Machine.advance, estimatePMF, estStep, h]

lemma adv_qLo0 (c : Config EstState) (h : c.st.pc = .qLo) (hx : c.st.x = 0) :
    (estimatePMF w).advance O w ω c = c.apply (estimatePMF w)
      (pure { c.st with aLo := 0, pc := .test }) 0 0 0 := by
  simp [Machine.advance, estimatePMF, estStep, h, hx]

lemma adv_qLo (c : Config EstState) (h : c.st.pc = .qLo) (hx : c.st.x ≠ 0) :
    (estimatePMF w).advance O w ω c = c.apply (estimatePMF w)
      (pure { c.st with aLo := O.φ (c.st.x - 1) (c.st.j + 1), pc := .test }) 0
        (O.cost (c.st.x - 1) (c.st.j + 1) + 1) 1 := by
  simp [Machine.advance, estimatePMF, estStep, h, hx]

lemma adv_test (c : Config EstState) (h : c.st.pc = .test) :
    (estimatePMF w).advance O w ω c = c.apply (estimatePMF w) (testComp w c.st) 0 0 0 := by
  simp [Machine.advance, estimatePMF, estStep, h, testComp]

lemma isHalt_iff (s : EstState) : (estStep w s).isHalt = true ↔ s.pc = .done := by
  rcases s with ⟨x, ν, j, a, b, u, pc⟩
  cases pc <;> simp only [estStep] <;> (try split_ifs) <;> simp [Action.isHalt]


/-! ### apply projections -/
section proj
variable {σ : Type} (A : Machine σ) (c : Config σ) (r : Charged σ) (b e n : ℕ)
@[simp] lemma ap_st : (c.apply A r b e n).st = r.val := rfl
@[simp] lemma ap_calls : (c.apply A r b e n).calls = c.calls + n := rfl
@[simp] lemma ap_ops : (c.apply A r b e n).ops = c.ops + r.led.ops := rfl
@[simp] lemma ap_time : (c.apply A r b e n).time = c.time + 1 + e + r.led.time := rfl
@[simp] lemma pure_val {α : Type} (a : α) : (pure a : Charged α).val = a := rfl
@[simp] lemma pure_led_ops {α : Type} (a : α) : (pure a : Charged α).led.ops = 0 := rfl
@[simp] lemma pure_led_time {α : Type} (a : α) : (pure a : Charged α).led.time = 0 := rfl
end proj

def Aj (x j : ℕ) : ℤ := O.φ x (j + 1)
def Bj (x j : ℕ) : ℤ := if x = 0 then 0 else O.φ (x - 1) (j + 1)
def Uj (x j : ℕ) : ℤ := Aj O x j - Bj O x j - 2
def cpi (x : ℕ) : ℕ := if x = 0 then 1 else 2
def testT (a b : ℤ) (ν : ℕ) : ℕ :=
  (limbs w a + limbs w b) + (limbs w (a - b) + limbs w 2) +
    (limbs w 4 * limbs w ν + limbs w 4 + limbs w ν) + (limbs w (4 * ν) + limbs w (a - b - 2))
def tt (x ν j : ℕ) : ℕ :=
  (O.cost x (j + 1) + 2) + (if x = 0 then 1 else O.cost (x - 1) (j + 1) + 2) +
    (1 + testT w (Aj O x j) (Bj O x j) ν)

def Inv (x ν j : ℕ) (c : Config EstState) : Prop :=
  c.st.x = x ∧ c.st.ν = ν ∧ c.st.j = j ∧ c.st.pc = .qHi ∧ c.calls = j * cpi x ∧
    c.ops = 4 * j ∧ c.time = ∑ i ∈ Finset.range j, tt w O x ν i

lemma three (x ν j : ℕ) (c : Config EstState) (hc : Inv w O x ν j c) :
    ((estimatePMF w).advance O w ω c).st.pc = .qLo ∧
    ((estimatePMF w).advance O w ω ((estimatePMF w).advance O w ω c)).st.pc = .test ∧
    (let c3 := (estimatePMF w).advance O w ω ((estimatePMF w).advance O w ω
        ((estimatePMF w).advance O w ω c))
     c3.calls = (j + 1) * cpi x ∧ c3.ops = 4 * (j + 1) ∧
     c3.time = ∑ i ∈ Finset.range (j + 1), tt w O x ν i ∧
     (4 * (ν : ℤ) ≤ Uj O x j → c3.st.pc = .done ∧ c3.st.u = Uj O x j ∧ c3.st.j = j) ∧
     (¬ 4 * (ν : ℤ) ≤ Uj O x j → Inv w O x ν (j + 1) c3)) := by
  obtain ⟨hx, hν, hj, hpc, hcalls, hops, htime⟩ := hc
  set c1 := (estimatePMF w).advance O w ω c with hc1
  have e1 := adv_qHi w O ω c hpc
  have h1st : c1.st = { c.st with aHi := O.φ c.st.x (c.st.j + 1), pc := .qLo } := by
    rw [hc1, e1]; rfl
  have h1calls : c1.calls = c.calls + 1 := by rw [hc1, e1]; rfl
  have h1ops : c1.ops = c.ops := by rw [hc1, e1]; rfl
  have h1time : c1.time = c.time + 1 + (O.cost c.st.x (c.st.j + 1) + 1) := by rw [hc1, e1]; rfl
  have h1pc : c1.st.pc = .qLo := by rw [h1st]
  set c2 := (estimatePMF w).advance O w ω c1 with hc2
  have h2 : c2.st = { c1.st with aLo := Bj O x j, pc := .test } ∧
      c2.calls = c1.calls + (cpi x - 1) ∧ c2.ops = c1.ops ∧
      c2.time = c1.time + (if x = 0 then 1 else O.cost (x - 1) (j + 1) + 2) := by
    by_cases hx0 : x = 0
    · have hx1 : c1.st.x = 0 := by rw [h1st]; simp [hx, hx0]
      have e2 := adv_qLo0 w O ω c1 h1pc hx1
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hc2, e2] <;> simp [Bj, cpi, hx0]
    · have hx1 : c1.st.x ≠ 0 := by rw [h1st]; simp [hx, hx0]
      have e2 := adv_qLo w O ω c1 h1pc hx1
      have hx1' : c1.st.x = x := by rw [h1st]; simp [hx]
      have hj1' : c1.st.j = j := by rw [h1st]; simp [hj]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hc2, e2] <;> simp [Bj, cpi, hx0, hx1', hj1'] <;> ring
  obtain ⟨h2st, h2calls, h2ops, h2time⟩ := h2
  have h2pc : c2.st.pc = .test := by rw [h2st]
  refine ⟨h1pc, h2pc, ?_⟩
  have e3 := adv_test w O ω c2 h2pc
  have hT := testComp_led w c2.st
  have hV := testComp_val w c2.st
  have hfa : c2.st.aHi = Aj O x j := by rw [h2st, h1st]; simp [Aj, hx, hj]
  have hfb : c2.st.aLo = Bj O x j := by rw [h2st]
  have hfν : c2.st.ν = ν := by rw [h2st, h1st]; simp [hν]
  have hfj : c2.st.j = j := by rw [h2st, h1st]; simp [hj]
  have hfx : c2.st.x = x := by rw [h2st, h1st]; simp [hx]
  have hcpi : 1 ≤ cpi x := by unfold cpi; split_ifs <;> omega
  simp only []
  rw [e3]
  simp only [ap_calls, ap_ops, ap_time, ap_st]
  rw [hV, hT.1, hT.2, hfa, hfb, hfν]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h2calls, h1calls, hcalls]; simp; rw [Nat.succ_mul]; omega
  · rw [h2ops, h1ops, hops]; ring
  · rw [h2time, h1time, htime, Finset.sum_range_succ, hx, hj]
    simp only [tt, testT]; ring
  · intro hs
    rw [if_pos (by simpa [Uj] using hs)]
    simp [hfj, Uj]
  · intro hs
    unfold Inv
    simp only [ap_calls, ap_ops, ap_time, ap_st]
    rw [hV, hT.1, hT.2, hfa, hfb, hfν, if_neg (by simp only [Uj] at hs; exact hs)]
    refine ⟨by simp [hfx], by simp [hfν], by simp [hfj], rfl, ?_, ?_, ?_⟩
    · rw [h2calls, h1calls, hcalls]; simp; rw [Nat.succ_mul]; omega
    · rw [h2ops, h1ops, hops]; ring
    · rw [h2time, h1time, htime, Finset.sum_range_succ, hx, hj]
      simp only [tt, testT]; ring

end F5P32

namespace F5P32

section loop
variable (w : ℕ) (O : OracleAccess) (ω : ℕ → Bool)

lemma iter_succ (s : EstState) (n : ℕ) :
    (estimatePMF w).iter O w ω s (n + 1) =
      (estimatePMF w).advance O w ω ((estimatePMF w).iter O w ω s n) := by
  unfold Machine.iter; exact Function.iterate_succ_apply' _ _ _

lemma iter_succ3 (s : EstState) (j : ℕ) :
    (estimatePMF w).iter O w ω s (3 * (j + 1)) =
      (estimatePMF w).advance O w ω ((estimatePMF w).advance O w ω
        ((estimatePMF w).advance O w ω ((estimatePMF w).iter O w ω s (3 * j)))) := by
  rw [show 3 * (j + 1) = 3 * j + 1 + 1 + 1 by ring, iter_succ, iter_succ, iter_succ]

lemma inv_loop (x ν : ℕ) : ∀ j, (∀ i < j, ¬ 4 * (ν : ℤ) ≤ Uj O x i) →
    Inv w O x ν j ((estimatePMF w).iter O w ω (EstState.init x ν) (3 * j)) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> simp [Machine.iter, Config.init]
  | succ j ih =>
    intro h
    have hj := ih (fun i hi => h i (by omega))
    rw [iter_succ3]
    exact (three w O ω x ν j _ hj).2.2.2.2.2.2 (h j (by omega))

lemma pc_ne_done (x ν j r : ℕ) (hr : r < 3) (h : ∀ i < j, ¬ 4 * (ν : ℤ) ≤ Uj O x i) :
    ((estimatePMF w).iter O w ω (EstState.init x ν) (3 * j + r)).st.pc ≠ .done := by
  have hI := inv_loop w O ω x ν j h
  have h3 := three w O ω x ν j _ hI
  interval_cases r
  · simp [hI.2.2.2.1]
  · rw [iter_succ, h3.1]; simp
  · rw [show 3 * j + 2 = 3 * j + 1 + 1 by ring, iter_succ, iter_succ, h3.2.1]; simp

lemma haltsBy_iff (x ν n : ℕ) :
    (estimatePMF w).HaltsBy O w ω (EstState.init x ν) n ↔
      ((estimatePMF w).iter O w ω (EstState.init x ν) n).st.pc = .done := by
  unfold Machine.HaltsBy
  exact isHalt_iff w _

end loop

/-! ### arithmetic bookkeeping -/

lemma div_add3 (S w : ℕ) (hw : 1 ≤ w) : (S + 3) / w ≤ S / w + 3 := by
  have h1 := Nat.lt_div_mul_add (a := S) (b := w) (by omega)
  have : (S + 3) / w < S / w + 4 := by
    rw [Nat.div_lt_iff_lt_mul (by omega), add_mul]; omega
  omega

lemma limbs_small (w : ℕ) (hw : 1 ≤ w) (z : ℤ) (N : ℕ) (h : z.natAbs ≤ 8 * N) :
    limbs w z ≤ limbs w (N : ℤ) + 3 := by
  unfold limbs bitLen
  simp only [Int.natAbs_natCast]
  have hs : Nat.size z.natAbs ≤ Nat.size N + 3 := by
    apply Nat.size_le.2
    have := Nat.lt_size_self N
    rw [pow_add]; omega
  have := Nat.div_le_div_right (c := w) hs
  have := div_add3 (Nat.size N) w hw
  omega

lemma testT_le (w : ℕ) (hw : 1 ≤ w) (a b : ℤ) (ν N : ℕ) (hN : 1 ≤ N)
    (ha0 : 0 ≤ a) (ha : a ≤ 2 * N) (hb0 : 0 ≤ b) (hb : b ≤ 2 * N) (hνN : ν ≤ N) :
    testT w a b ν ≤ 33 * arithCost w N := by
  unfold testT arithCost
  have l1 := limbs_small w hw a N (by omega)
  have l2 := limbs_small w hw b N (by omega)
  have l3 := limbs_small w hw (a - b) N (by omega)
  have l4 := limbs_small w hw 2 N (by omega)
  have l5 := limbs_small w hw 4 N (by omega)
  have l6 := limbs_small w hw (ν : ℤ) N (by omega)
  have l7 := limbs_small w hw (4 * (ν : ℤ)) N (by omega)
  have l8 := limbs_small w hw (a - b - 2) N (by omega)
  set L := limbs w (N : ℤ)
  have hp : limbs w 4 * limbs w (ν : ℤ) ≤ (L + 3) * (L + 3) := Nat.mul_le_mul l5 l6
  nlinarith

section analysis
variable {O : CDFOracle} (hO : O.Valid)
include hO

lemma F_bounds (y : ℕ) : 0 ≤ O.F y ∧ O.F y ≤ 1 :=
  ⟨le_trans hO.cdf.nonneg_zero (hO.cdf.mono (Nat.zero_le y)),
    hO.cdf.mono.ge_of_tendsto hO.cdf.tendsto_one y⟩

lemma approx_mul (y k : ℕ) :
    (O.φ y k : ℝ) < 2 ^ k * O.F y + 1 ∧ 2 ^ k * O.F y - 1 < O.φ y k := by
  have h := hO.approx_err y k
  unfold CDFOracle.approx at h
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have he : (0:ℝ) < 2 ^ k := by positivity
  have q : (O.φ y k : ℝ) / 2 ^ k * 2 ^ k = O.φ y k := div_mul_cancel₀ _ he.ne'
  have i1 : 1 / (2:ℝ) ^ k * 2 ^ k = 1 := by field_simp
  have m1 := mul_lt_mul_of_pos_right h1 he
  have m2 := mul_lt_mul_of_pos_right h2 he
  constructor <;> nlinarith

lemma phi_bounds (y k : ℕ) : 0 ≤ O.φ y k ∧ O.φ y k ≤ 2 ^ k := by
  obtain ⟨h1, h2⟩ := approx_mul hO y k
  obtain ⟨f0, f1⟩ := F_bounds hO y
  have he : (0:ℝ) < 2 ^ k := by positivity
  have a1 : (-1 : ℝ) < O.φ y k := by nlinarith
  have a2 : (O.φ y k : ℝ) < 2 ^ k + 1 := by nlinarith
  constructor
  · have : (-1 : ℤ) < O.φ y k := by exact_mod_cast a1
    omega
  · have : O.φ y k < 2 ^ k + 1 := by exact_mod_cast a2
    omega

lemma pmf_le_one (x : ℕ) : pmf O.F x ≤ 1 := by
  unfold pmf cdfPrev
  have := F_bounds hO x
  split_ifs with h
  · linarith
  · have := F_bounds hO (x - 1); linarith

lemma U_bounds (x j : ℕ) :
    ((Uj O.toOracleAccess x j : ℤ) : ℝ) < 2 ^ (j + 1) * pmf O.F x ∧
      2 ^ (j + 1) * pmf O.F x - 4 < ((Uj O.toOracleAccess x j : ℤ) : ℝ) := by
  have hA := approx_mul hO x (j + 1)
  by_cases hx : x = 0
  · simp only [Uj, Aj, Bj, pmf, cdfPrev, hx, if_true]
    subst hx
    push_cast
    constructor <;> nlinarith
  · have hB := approx_mul hO (x - 1) (j + 1)
    simp only [Uj, Aj, Bj, pmf, cdfPrev, hx, if_false]
    push_cast
    constructor <;> nlinarith

end analysis

end F5P32

namespace F5P32

lemma tt_le (w : ℕ) (hw : 1 ≤ w) (O : CDFOracle) (hO : O.Valid) (C : ℝ → ℝ → ℝ)
    (hC : CostBound w O.toOracleAccess C) (x ν : ℕ) (hν : 1 ≤ ν) (hp : 0 < pmf O.F x)
    (i : ℕ) (hi : (2:ℝ) ^ i ≤ 8 * ν / pmf O.F x) :
    (tt w O.toOracleAccess x ν i : ℝ) ≤ 37 * C x (8 * ν / pmf O.F x) := by
  set p := pmf O.F x with hpdef
  set ν' : ℝ := 8 * ν / p with hν'
  have hp1 : p ≤ 1 := pmf_le_one hO x
  have hνr : (1:ℝ) ≤ ν := by exact_mod_cast hν
  have hνν' : (ν:ℝ) ≤ ν' := by
    rw [hν', le_div_iff₀ hp]; nlinarith
  have hν'1 : (1:ℝ) ≤ ν' := le_trans hνr hνν'
  have hx0 : (0:ℝ) ≤ x := by positivity
  -- precision bound
  have hlg : (i : ℝ) ≤ lg ν' := by
    unfold lg
    have : Real.logb 2 ((2:ℝ) ^ i) = i := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    rw [← this]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hi
  have hk : (((i + 1 : ℕ) : ℤ)) ≤ ⌈lg ν'⌉ + 1 := by
    have : (i : ℤ) ≤ ⌈lg ν'⌉ := by
      rw [Int.le_ceil_iff]; push_cast; linarith
    push_cast; linarith
  have hc1 : (O.cost x (i + 1) : ℝ) ≤ C x ν' :=
    hC.eval_le x ν' hx0 hν'1 x (i + 1) (by simp) hk
  have hc2 : (O.cost (x - 1) (i + 1) : ℝ) ≤ C x ν' :=
    hC.eval_le x ν' hx0 hν'1 (x - 1) (i + 1) (by rw [Int.ceil_natCast]; omega) hk
  set N := max ⌈(x:ℝ)⌉₊ ⌈ν'⌉₊ with hN
  have hA := hC.arith_le x ν' hx0 hν'1
  rw [← hN] at hA
  have hN1 : ν' ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
  have hNge : 1 ≤ N := by
    have : (1:ℝ) ≤ N := le_trans hν'1 hN1
    exact_mod_cast this
  have h2i : 2 ^ i ≤ N := by
    have : (2:ℝ) ^ i ≤ N := le_trans hi hN1
    exact_mod_cast this
  have hνN : ν ≤ N := by
    have : (ν:ℝ) ≤ N := le_trans hνν' hN1
    exact_mod_cast this
  have hArB := phi_bounds hO x (i + 1)
  have hTT : testT w (Aj O.toOracleAccess x i) (Bj O.toOracleAccess x i) ν ≤ 33 * arithCost w N := by
    apply testT_le w hw _ _ ν N hNge
    · exact hArB.1
    · have : (2:ℤ) ^ (i + 1) ≤ 2 * N := by rw [pow_succ]; exact_mod_cast (by omega : 2 ^ i * 2 ≤ 2 * N)
      exact le_trans hArB.2 this
    · unfold Bj; split_ifs
      · exact le_rfl
      · exact (phi_bounds hO (x - 1) (i + 1)).1
    · have : (2:ℤ) ^ (i + 1) ≤ 2 * N := by rw [pow_succ]; exact_mod_cast (by omega : 2 ^ i * 2 ≤ 2 * N)
      unfold Bj; split_ifs
      · omega
      · exact le_trans (phi_bounds hO (x - 1) (i + 1)).2 this
    · exact hνN
  have hTTr : (testT w (Aj O.toOracleAccess x i) (Bj O.toOracleAccess x i) ν : ℝ) ≤ 33 * C x ν' := by
    have : (testT w (Aj O.toOracleAccess x i) (Bj O.toOracleAccess x i) ν : ℝ) ≤ 33 * (arithCost w N : ℝ) := by
      exact_mod_cast hTT
    linarith
  have hC4 : (4:ℝ) ≤ C x ν' := by
    have : 4 ≤ arithCost w N := by
      unfold arithCost limbs
      have h2 : 2 ≤ bitLen (N:ℤ) / w + 1 + 1 := Nat.le_add_left 2 _
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left h2 2
    have : (4:ℝ) ≤ arithCost w N := by exact_mod_cast this
    linarith
  unfold tt
  push_cast
  split_ifs with hx
  · push_cast; linarith
  · push_cast; linarith

end F5P32

open F5P32 in
theorem solution :
    ∃ K : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ (O : CDFOracle) (C : ℝ → ℝ → ℝ), O.Valid →
      CostBound w O.toOracleAccess C → ∀ x ν : ℕ, 1 ≤ ν → ∀ ω : ℕ → Bool,
        (pmf O.F x = 0 → ¬ (estimatePMF w).Halts O.toOracleAccess w ω (EstState.init x ν)) ∧
        (0 < pmf O.F x → ∃ c : Config EstState,
          (estimatePMF w).run O.toOracleAccess w ω (EstState.init x ν) = some c ∧
          c.st.estimate ≤ pmf O.F x ∧ pmf O.F x ≤ (1 + 1 / (ν : ℝ)) * c.st.estimate ∧
          (c.calls : ℝ) ≤ K * slog (ν / pmf O.F x) ∧
          (c.ops : ℝ) ≤ K * slog (ν / pmf O.F x) ∧
          (c.time : ℝ) ≤ K * slog (ν / pmf O.F x) * C x (8 * ν / pmf O.F x)) := by
  refine ⟨240, fun w hw O C hO hC x ν hν ω => ⟨?_, ?_⟩⟩
  · intro hp hH
    have hall : ∀ j, ¬ 4 * (ν : ℤ) ≤ Uj O.toOracleAccess x j := by
      intro j hj
      have h1 := (U_bounds hO x j).1
      rw [hp, mul_zero] at h1
      have : ((4 * (ν : ℤ) : ℤ) : ℝ) ≤ Uj O.toOracleAccess x j := by exact_mod_cast hj
      push_cast at this
      have : (0:ℝ) ≤ ν := by positivity
      linarith
    obtain ⟨n, hn⟩ := hH
    rw [haltsBy_iff] at hn
    have := pc_ne_done w O.toOracleAccess ω x ν (n / 3) (n % 3) (Nat.mod_lt _ (by norm_num))
      (fun i _ => hall i)
    rw [Nat.div_add_mod] at this
    exact this hn
  · intro hp
    set p := pmf O.F x with hpdef
    have hp1 : p ≤ 1 := pmf_le_one hO x
    have hνr : (1:ℝ) ≤ ν := by exact_mod_cast hν
    have hex : ∃ j, 4 * (ν : ℤ) ≤ Uj O.toOracleAccess x j := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (8 * ν / p) (by norm_num : (1:ℝ) < 2)
      refine ⟨j, ?_⟩
      have hb := (U_bounds hO x j).2
      have h8 : (8 * ν : ℝ) < 2 ^ j * p := by rwa [div_lt_iff₀ hp] at hj
      have h2 : (2:ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
      have : ((4 * (ν : ℤ) : ℤ) : ℝ) ≤ Uj O.toOracleAccess x j := by
        push_cast; rw [h2] at hb; nlinarith
      exact_mod_cast this
    classical
    set J := Nat.find hex with hJdef
    have hJ : 4 * (ν : ℤ) ≤ Uj O.toOracleAccess x J := Nat.find_spec hex
    have hbefore : ∀ i < J, ¬ 4 * (ν : ℤ) ≤ Uj O.toOracleAccess x i :=
      fun i hi => Nat.find_min hex hi
    have hI := inv_loop w O.toOracleAccess ω x ν J hbefore
    obtain ⟨_, _, hcalls, hops, htime, hdone, _⟩ := three w O.toOracleAccess ω x ν J _ hI
    obtain ⟨hpcd, hu, hjj⟩ := hdone hJ
    have hc3 := iter_succ3 w O.toOracleAccess ω (EstState.init x ν) J
    set c3 := (estimatePMF w).advance O.toOracleAccess w ω ((estimatePMF w).advance O.toOracleAccess w ω
        ((estimatePMF w).advance O.toOracleAccess w ω
          ((estimatePMF w).iter O.toOracleAccess w ω (EstState.init x ν) (3 * J)))) with hc3def
    have hHB : (estimatePMF w).HaltsBy O.toOracleAccess w ω (EstState.init x ν) (3 * (J + 1)) := by
      rw [haltsBy_iff, hc3]; exact hpcd
    have hHalts : (estimatePMF w).Halts O.toOracleAccess w ω (EstState.init x ν) := ⟨_, hHB⟩
    have hrun : (estimatePMF w).run O.toOracleAccess w ω (EstState.init x ν) = some c3 := by
      unfold Machine.run
      rw [dif_pos hHalts]
      congr 1
      convert hc3 using 2
      have hno : ∀ m < 3 * (J + 1),
          ¬ (estimatePMF w).HaltsBy O.toOracleAccess w ω (EstState.init x ν) m := by
        intro m hm hmh
        rw [haltsBy_iff] at hmh
        have := pc_ne_done w O.toOracleAccess ω x ν (m / 3) (m % 3) (Nat.mod_lt _ (by norm_num))
          (fun i hi => hbefore i (by omega))
        rw [Nat.div_add_mod] at this
        exact this hmh
      apply le_antisymm (Nat.find_min' hHalts hHB)
      by_contra hlt
      exact hno _ (lt_of_not_ge hlt) (Nat.find_spec hHalts)
    -- real quantities
    have hUb := U_bounds hO x J
    set U : ℝ := ((Uj O.toOracleAccess x J : ℤ) : ℝ) with hU
    have hU4 : 4 * (ν:ℝ) ≤ U := by
      have : ((4 * (ν : ℤ) : ℤ) : ℝ) ≤ ((Uj O.toOracleAccess x J : ℤ) : ℝ) := Int.cast_le.2 hJ
      push_cast at this; exact this
    have he : (0:ℝ) < 2 ^ (J + 1) := by positivity
    have hest : c3.st.estimate = U / 2 ^ (J + 1) := by
      unfold EstState.estimate; rw [hu, hjj]
    -- 2^J ≤ 8ν/p
    have h2J : (2:ℝ) ^ J ≤ 8 * ν / p := by
      rw [le_div_iff₀ hp]
      rcases Nat.eq_zero_or_pos J with h0 | hpos
      · rw [h0]; nlinarith
      · have hprev := hbefore (J - 1) (by omega)
        have hb := (U_bounds hO x (J - 1)).2
        rw [show J - 1 + 1 = J by omega] at hb
        have : (Uj O.toOracleAccess x (J - 1) : ℝ) < 4 * ν := by
          have : Uj O.toOracleAccess x (J - 1) < 4 * (ν : ℤ) := lt_of_not_ge hprev
          exact_mod_cast this
        nlinarith
    -- J + 1 ≤ 6 slog (ν/p)
    have hνp : 1 ≤ (ν:ℝ) / p := by rw [le_div_iff₀ hp]; linarith
    have hs1 : 1 ≤ slog (ν / p) := by
      unfold slog
      calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (le_max_right _ _)
    have hls : Real.log (ν / p) ≤ slog (ν / p) :=
      Real.log_le_log (by linarith) (le_max_left _ _)
    have hJlog : (J:ℝ) * Real.log 2 ≤ 3 * Real.log 2 + Real.log (ν / p) := by
      have h := Real.log_le_log (by positivity) h2J
      rw [Real.log_pow, show (8:ℝ) * ν / p = 2 ^ 3 * (ν / p) by ring,
        Real.log_mul (by positivity) (by linarith), Real.log_pow] at h
      push_cast at h; linarith
    have hl2 := Real.log_two_gt_d9
    have hJs : (J:ℝ) + 1 ≤ 6 * slog (ν / p) := by
      by_cases hJ3 : (J:ℝ) ≤ 3
      · linarith
      · nlinarith
    refine ⟨c3, hrun, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hest, div_le_iff₀ he]; linarith [hUb.1]
    · rw [hest]
      have hνpos : (0:ℝ) < ν := by linarith
      rw [show (1 + 1 / (ν:ℝ)) * (U / 2 ^ (J + 1)) = (U + U / ν) / 2 ^ (J + 1) by ring,
        le_div_iff₀ he]
      have : 4 ≤ U / ν := by rw [le_div_iff₀ hνpos]; linarith
      linarith [hUb.2]
    · rw [hcalls]
      have : cpi x ≤ 2 := by unfold cpi; split_ifs <;> omega
      have : ((J + 1) * cpi x : ℝ) ≤ (J + 1) * 2 := by
        have : (cpi x : ℝ) ≤ 2 := by exact_mod_cast this
        nlinarith
      push_cast; nlinarith
    · rw [hops]; push_cast; nlinarith
    · rw [htime]
      have hC0 : 0 ≤ C x (8 * ν / p) := by
        have := hC.arith_le x (8 * ν / p) (by positivity) (by rw [le_div_iff₀ hp]; nlinarith)
        exact le_trans (by positivity) this
      have hsum : ((∑ i ∈ Finset.range (J + 1), tt w O.toOracleAccess x ν i : ℕ) : ℝ) ≤
          (J + 1) * (37 * C x (8 * ν / p)) := by
        push_cast
        have : ∀ i ∈ Finset.range (J + 1), (tt w O.toOracleAccess x ν i : ℝ) ≤ 37 * C x (8 * ν / p) := by
          intro i hi
          apply tt_le w hw O hO C hC x ν hν hp i
          have : i ≤ J := by simp at hi; omega
          exact le_trans (pow_le_pow_right₀ (by norm_num) this) h2J
        calc _ ≤ ∑ i ∈ Finset.range (J + 1), 37 * C x (8 * ν / p) := Finset.sum_le_sum this
          _ = _ := by simp
      calc _ ≤ ((J:ℝ) + 1) * (37 * C x (8 * ν / p)) := hsum
        _ ≤ (6 * slog (ν / p)) * (37 * C x (8 * ν / p)) := by gcongr
        _ ≤ 240 * slog (ν / p) * C x (8 * ν / p) := by nlinarith
