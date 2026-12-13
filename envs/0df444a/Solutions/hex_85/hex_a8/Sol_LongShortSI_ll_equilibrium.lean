-- Prove2me | solution 1 for LongShortSI.ll_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T20:08:12.392562+00:00
-- url     : https://prove2.me/submissions/7d41ea19-033d-4a55-a64d-bf3bf4613714

import Mathlib
import Definitions.hex_26.hex_77.Def_LongShortSI_Model
import Definitions.hex_ec.hex_97.Def_LongShortSI_ClosedForms
import Theorems.hex_eb.hex_fe.Thm_LongShortSI_lemma_EC_1

open scoped NNReal
open LongShortSI

namespace LongShortSI.LLAux

/-! ### Helper: zero-inventory period profit and reseller optimality characterization -/

def zeroFun : Product → ℝ := fun _ => 0

lemma nonneg_zeroFun : Nonneg zeroFun := fun _ => le_rfl

lemma nonneg_pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : Nonneg (pair x y) := by
  intro i; cases i <;> assumption

def effPrice (h : ℝ) (w : Prices) (i : Product) : ℝ := min (w.w1 i + h) (w.w2 i)

lemma nonneg_effPrice {h : ℝ} (hh : 0 ≤ h) {w : Prices} (hw : w.Nonneg) :
    Nonneg (effPrice h w) := by
  intro i
  exact le_min (add_nonneg (hw i).1 hh) (hw i).2

lemma resellerProfit_decomp (a d h : ℝ) (w : Prices) (x : Plan) :
    resellerProfit a d h w x =
      resellerProfit2 a d zeroFun w.w1 x.s1 +
      resellerProfit2 a d zeroFun (effPrice h w) x.s2 -
      ((w.w1 .A + h - effPrice h w .A) * x.inv .A + (w.w2 .A - effPrice h w .A) * x.q2 .A) -
      ((w.w1 .B + h - effPrice h w .B) * x.inv .B + (w.w2 .B - effPrice h w .B) * x.q2 .B) := by
  simp only [resellerProfit, resellerTerm, resellerProfit2, marketPrice, Plan.q1, Plan.s2,
    zeroFun, Product.other, add_zero]
  ring

lemma slack_nonneg {h : ℝ} {w : Prices} {x : Plan} (hx : x.Feasible) (i : Product) :
    0 ≤ (w.w1 i + h - effPrice h w i) * x.inv i + (w.w2 i - effPrice h w i) * x.q2 i := by
  apply add_nonneg
  · exact mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (hx i).2.1
  · exact mul_nonneg (sub_nonneg.mpr (min_le_right _ _)) (hx i).2.2

/-- Canonical optimal reseller response for LL. -/
noncomputable def optResp (a d h : ℝ) (w : Prices) : Plan where
  s1 := q2EC2 a d zeroFun w.w1
  inv := fun i => if w.w2 i ≤ w.w1 i + h then 0 else q2EC2 a d zeroFun (effPrice h w) i
  q2 := fun i => if w.w2 i ≤ w.w1 i + h then q2EC2 a d zeroFun (effPrice h w) i else 0

lemma optResp_s2 (a d h : ℝ) (w : Prices) :
    (optResp a d h w).s2 = q2EC2 a d zeroFun (effPrice h w) := by
  funext i
  simp only [Plan.s2, optResp]
  split_ifs <;> ring

lemma optResp_slack_zero (a d h : ℝ) (w : Prices) (i : Product) :
    (w.w1 i + h - effPrice h w i) * (optResp a d h w).inv i +
      (w.w2 i - effPrice h w i) * (optResp a d h w).q2 i = 0 := by
  simp only [optResp, effPrice]
  split_ifs with hc
  · rw [min_eq_right hc]; ring
  · push Not at hc; rw [min_eq_left hc.le]; ring

lemma optResp_feasible {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) (hh : 0 ≤ h)
    {w : Prices} (hw : w.Nonneg) : (optResp a d h w).Feasible := by
  have h1 := (lemma_EC_1 a d ha hd0 hd1 zeroFun w.w1 nonneg_zeroFun (fun i => (hw i).1)).1
  have h2 := (lemma_EC_1 a d ha hd0 hd1 zeroFun (effPrice h w) nonneg_zeroFun
    (nonneg_effPrice hh hw)).1
  intro i
  refine ⟨h1 i, ?_, ?_⟩ <;> simp only [optResp] <;> split_ifs <;>
    [exact le_rfl; exact h2 i; exact h2 i; exact le_rfl]

lemma optResp_optimal {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) (hh : 0 ≤ h)
    {w : Prices} (hw : w.Nonneg) :
    (optResp a d h w).Feasible ∧
    ∀ x : Plan, x.Feasible →
      resellerProfit a d h w x ≤ resellerProfit a d h w (optResp a d h w) := by
  refine ⟨optResp_feasible ha hd0 hd1 hh hw, fun x hx => ?_⟩
  have h1 := (lemma_EC_1 a d ha hd0 hd1 zeroFun w.w1 nonneg_zeroFun (fun i => (hw i).1)).2.1
    x.s1 (fun i => (hx i).1)
  have h2 := (lemma_EC_1 a d ha hd0 hd1 zeroFun (effPrice h w) nonneg_zeroFun
    (nonneg_effPrice hh hw)).2.1 x.s2 (fun i => add_nonneg (hx i).2.2 (hx i).2.1)
  rw [resellerProfit_decomp a d h w x, resellerProfit_decomp a d h w (optResp a d h w),
    optResp_s2, optResp_slack_zero a d h w .A, optResp_slack_zero a d h w .B]
  have hsA := slack_nonneg (h := h) (w := w) hx .A
  have hsB := slack_nonneg (h := h) (w := w) hx .B
  change resellerProfit2 a d zeroFun w.w1 x.s1 + resellerProfit2 a d zeroFun (effPrice h w) x.s2 - _ - _ ≤
    resellerProfit2 a d zeroFun w.w1 (q2EC2 a d zeroFun w.w1) +
    resellerProfit2 a d zeroFun (effPrice h w) (q2EC2 a d zeroFun (effPrice h w)) - 0 - 0
  linarith

lemma optimal_plan_characterization {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh : 0 ≤ h) {w : Prices} (hw : w.Nonneg) {x : Plan}
    (hx : x.Feasible)
    (hopt : ∀ z : Plan, z.Feasible → resellerProfit a d h w z ≤ resellerProfit a d h w x) :
    x.s1 = q2EC2 a d zeroFun w.w1 ∧
    x.s2 = q2EC2 a d zeroFun (effPrice h w) ∧
    (∀ i, (w.w1 i + h - effPrice h w i) * x.inv i = 0 ∧
      (w.w2 i - effPrice h w i) * x.q2 i = 0) := by
  have hge := hopt (optResp a d h w) (optResp_feasible ha hd0 hd1 hh hw)
  have h1 := lemma_EC_1 a d ha hd0 hd1 zeroFun w.w1 nonneg_zeroFun (fun i => (hw i).1)
  have h2 := lemma_EC_1 a d ha hd0 hd1 zeroFun (effPrice h w) nonneg_zeroFun
    (nonneg_effPrice hh hw)
  have hs1le := h1.2.1 x.s1 (fun i => (hx i).1)
  have hs2le := h2.2.1 x.s2 (fun i => add_nonneg (hx i).2.2 (hx i).2.1)
  have hslA := slack_nonneg (h := h) (w := w) hx .A
  have hslB := slack_nonneg (h := h) (w := w) hx .B
  rw [resellerProfit_decomp a d h w (optResp a d h w), resellerProfit_decomp a d h w x,
    optResp_s2, optResp_slack_zero a d h w .A, optResp_slack_zero a d h w .B] at hge
  change resellerProfit2 a d zeroFun w.w1 (q2EC2 a d zeroFun w.w1) +
      resellerProfit2 a d zeroFun (effPrice h w) (q2EC2 a d zeroFun (effPrice h w)) - 0 - 0 ≤ _ at hge
  have hs1eq : resellerProfit2 a d zeroFun w.w1 x.s1 =
      resellerProfit2 a d zeroFun w.w1 (q2EC2 a d zeroFun w.w1) := by linarith
  have hs2eq : resellerProfit2 a d zeroFun (effPrice h w) x.s2 =
      resellerProfit2 a d zeroFun (effPrice h w) (q2EC2 a d zeroFun (effPrice h w)) := by linarith
  refine ⟨h1.2.2 x.s1 (fun i => (hx i).1) hs1eq,
    h2.2.2 x.s2 (fun i => add_nonneg (hx i).2.2 (hx i).2.1) hs2eq, ?_⟩
  intro i
  have hsum : (w.w1 i + h - effPrice h w i) * x.inv i + (w.w2 i - effPrice h w i) * x.q2 i = 0 := by
    cases i <;> linarith
  have ha1 : 0 ≤ (w.w1 i + h - effPrice h w i) * x.inv i :=
    mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (hx i).2.1
  have ha2 : 0 ≤ (w.w2 i - effPrice h w i) * x.q2 i :=
    mul_nonneg (sub_nonneg.mpr (min_le_right _ _)) (hx i).2.2
  exact ⟨by linarith, by linarith⟩

lemma supplier_p2_le {h : ℝ} (hh : 0 ≤ h) {w : Prices} {x : Plan} (i : Product)
    (hx : x.Feasible)
    (hslack : (w.w1 i + h - effPrice h w i) * x.inv i = 0 ∧
      (w.w2 i - effPrice h w i) * x.q2 i = 0) :
    w.w1 i * x.inv i + w.w2 i * x.q2 i ≤ effPrice h w i * x.s2 i := by
  have h1 : (w.w1 i + h) * x.inv i = effPrice h w i * x.inv i := by linarith [hslack.1]
  have h2 : w.w2 i * x.q2 i = effPrice h w i * x.q2 i := by linarith [hslack.2]
  have hi : 0 ≤ h * x.inv i := mul_nonneg hh (hx i).2.1
  simp only [Plan.s2]
  linarith

lemma supplier_p2_eq_of_lt {h : ℝ} {w : Prices} {x : Plan} (i : Product)
    (hslack : (w.w1 i + h - effPrice h w i) * x.inv i = 0 ∧
      (w.w2 i - effPrice h w i) * x.q2 i = 0)
    (hlt : w.w2 i < w.w1 i + h) :
    x.inv i = 0 ∧ w.w1 i * x.inv i + w.w2 i * x.q2 i = effPrice h w i * x.s2 i := by
  have heff : effPrice h w i = w.w2 i := min_eq_right hlt.le
  have hpos : 0 < w.w1 i + h - effPrice h w i := by linarith
  have hinv : x.inv i = 0 := (mul_eq_zero.mp hslack.1).resolve_left hpos.ne'
  refine ⟨hinv, ?_⟩
  simp only [Plan.s2, hinv, heff]
  ring

lemma supplier_p2_eq_of_h0_eq {w : Prices} {x : Plan} (i : Product) (heq : w.w2 i = w.w1 i) :
    w.w1 i * x.inv i + w.w2 i * x.q2 i = effPrice 0 w i * x.s2 i := by
  have heff : effPrice 0 w i = w.w1 i := by simp [effPrice, heq]
  simp only [Plan.s2, heq, heff]
  ring

lemma supplier_p2_eq_of_h0_le {w : Prices} {x : Plan} (i : Product)
    (hslack : (w.w1 i + 0 - effPrice 0 w i) * x.inv i = 0 ∧
      (w.w2 i - effPrice 0 w i) * x.q2 i = 0) :
    w.w1 i * x.inv i + w.w2 i * x.q2 i = effPrice 0 w i * x.s2 i := by
  have h1 : w.w1 i * x.inv i = effPrice 0 w i * x.inv i := by linarith [hslack.1]
  have h2 : w.w2 i * x.q2 i = effPrice 0 w i * x.q2 i := by linarith [hslack.2]
  simp only [Plan.s2]
  linarith

/-! ### Single-period supplier pricing game (at `I = 0`) -/

noncomputable def spU (a d p w : ℝ) : ℝ :=
  p * q2EC2 a d zeroFun (pair p w) .A

noncomputable def spF1 (a d p w : ℝ) : ℝ :=
  p * (a * (1 - d) - p + d * w) / (2 * (1 - d ^ 2))

noncomputable def spF2 (a p : ℝ) : ℝ :=
  p * (a - p) / 2

lemma q2EC2_symm (a d p w : ℝ) :
    q2EC2 a d zeroFun (pair w p) .B = q2EC2 a d zeroFun (pair p w) .A := rfl

lemma spF2_sub_spF1 (a d p w : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    spF2 a p - spF1 a d p w = p * d * (a * (1 - d) + d * p - w) / (2 * (1 - d ^ 2)) := by
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  simp only [spF2, spF1]
  field_simp
  ring

lemma spU_le_f1_f2 {a d p w : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hp : 0 ≤ p)
    (hpos : 0 < spU a d p w) : spU a d p w ≤ spF1 a d p w ∧ spU a d p w ≤ spF2 a p := by
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have hdiff := spF2_sub_spF1 a d p w hd0 hd1
  unfold spU q2EC2 at hpos ⊢
  simp only [pair, Product.other, wbar2, what2, zeroFun, mul_zero, sub_zero, add_zero] at hpos ⊢
  split_ifs at hpos ⊢ with h1 h2
  · have hEq : p * ((a * (1 - d) - p + d * w) / (2 * (1 - d ^ 2))) = spF1 a d p w := by
      simp only [spF1]; ring
    rw [hEq]
    refine ⟨le_rfl, ?_⟩
    have hge : 0 ≤ p * d * (a * (1 - d) + d * p - w) / (2 * (1 - d ^ 2)) := by
      apply div_nonneg _ (by linarith)
      exact mul_nonneg (mul_nonneg hp hd0) (by linarith [h1.2])
    linarith
  · have hEq : p * ((a - p) / 2) = spF2 a p := by simp only [spF2]; ring
    rw [hEq]
    refine ⟨?_, le_rfl⟩
    have hle : p * d * (a * (1 - d) + d * p - w) / (2 * (1 - d ^ 2)) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp hd0) (by linarith [h2.2])
    linarith
  · exfalso; linarith

/-- Unique single-period best response function `BR(w)` at `I = 0`. -/
noncomputable def spBR (a d w : ℝ) : ℝ :=
  if w ≤ a * (1 - d) * (2 + d) / (2 - d ^ 2) then
    (a * (1 - d) + d * w) / 2
  else if w < a * (2 - d) / 2 then
    (w - a * (1 - d)) / d
  else
    a / 2

lemma spBR_pos {a d w : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) (hw : 0 ≤ w) :
    0 < spBR a d w := by
  have h2d2 : 0 < 2 - d ^ 2 := by nlinarith
  unfold spBR
  split_ifs with h1 h2
  · have : 0 < a * (1 - d) := mul_pos ha (by linarith)
    nlinarith
  · have hdpos : 0 < d := by
      by_contra h
      have hd0' : d = 0 := le_antisymm (not_lt.mp h) hd0
      subst hd0'; simp at h1 h2; linarith
    have hwgt : a * (1 - d) < w := by
      have : a * (1 - d) < a * (1 - d) * (2 + d) / (2 - d ^ 2) := by
        rw [lt_div_iff₀ h2d2]
        nlinarith [mul_pos ha (show 0 < 1 - d by linarith)]
      linarith
    exact div_pos (by linarith) hdpos
  · linarith

lemma spBR_unique_max {a d w : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) (hw : 0 ≤ w) :
    (∀ p : ℝ, 0 ≤ p → spU a d p w ≤ spU a d (spBR a d w) w) ∧
    (∀ p : ℝ, 0 ≤ p → spU a d p w = spU a d (spBR a d w) w → p = spBR a d w) := by
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h2d2 : 0 < 2 - d ^ 2 := by nlinarith
  unfold spBR
  split_ifs with h1 h2
  · -- Branch 1: p* = (a(1-d) + d w)/2
    set p0 := (a * (1 - d) + d * w) / 2 with hp0_def
    have h1' : w * (2 - d ^ 2) ≤ a * (1 - d) * (2 + d) := (le_div_iff₀ h2d2).mp h1
    have hp0pos : 0 < p0 := by
      rw [hp0_def]
      have : 0 < a * (1 - d) := mul_pos ha (by linarith)
      nlinarith
    have hc1 : p0 ≤ a * (1 - d) + d * w := by rw [hp0_def]; linarith
    have hc2 : w ≤ a * (1 - d) + d * p0 := by
      rw [hp0_def]; nlinarith
    have hU0 : spU a d p0 w = spF1 a d p0 w := by
      unfold spU q2EC2 spF1
      simp only [pair, Product.other, wbar2, what2, zeroFun, mul_zero, sub_zero, add_zero]
      rw [if_pos ⟨hc1, hc2⟩]; ring
    have hF1pos : 0 < spF1 a d p0 w := by
      unfold spF1
      apply div_pos _ (by linarith)
      have : a * (1 - d) - p0 + d * w = p0 := by rw [hp0_def]; ring
      rw [this]; exact mul_pos hp0pos hp0pos
    have hquad : ∀ p, spF1 a d p0 w - spF1 a d p w = (p - p0) ^ 2 / (2 * (1 - d ^ 2)) := by
      intro p; unfold spF1; rw [hp0_def]; field_simp; ring
    refine ⟨fun p hp => ?_, fun p hp heq => ?_⟩
    · by_cases hpos : 0 < spU a d p w
      · have hle := (spU_le_f1_f2 hd0 hd1 hp hpos).1
        have hsq : 0 ≤ (p - p0) ^ 2 / (2 * (1 - d ^ 2)) := div_nonneg (sq_nonneg _) (by linarith)
        linarith [hquad p]
      · linarith
    · have hpos : 0 < spU a d p w := by linarith
      have hle := (spU_le_f1_f2 hd0 hd1 hp hpos).1
      have hsq : (p - p0) ^ 2 / (2 * (1 - d ^ 2)) ≤ 0 := by linarith [hquad p]
      have hsq0 : (p - p0) ^ 2 = 0 := by
        have hle0 : (p - p0) ^ 2 ≤ 0 := by
          rcases div_nonpos_iff.mp hsq with ⟨_, h⟩ | ⟨h, _⟩
          · linarith
          · exact h
        linarith [sq_nonneg (p - p0)]
      linarith [sq_eq_zero_iff.mp hsq0]
  · -- Branch 2: p* = (w - a(1-d))/d
    push Not at h1
    have hdpos : 0 < d := by
      by_contra h
      have hd0' : d = 0 := le_antisymm (not_lt.mp h) hd0
      subst hd0'; simp at h1 h2; linarith
    have h1' : a * (1 - d) * (2 + d) < w * (2 - d ^ 2) := (div_lt_iff₀ h2d2).mp h1
    set pk := (w - a * (1 - d)) / d with hpk_def
    have hwk : w = a * (1 - d) + d * pk := by
      rw [hpk_def]; field_simp [hdpos.ne']; ring
    have hp1_lt_pk : (a * (1 - d) + d * w) / 2 < pk := by
      rw [hpk_def, lt_div_iff₀ hdpos]; nlinarith
    have hpk_lt_p2 : pk < a / 2 := by
      rw [hpk_def, div_lt_iff₀ hdpos]; linarith
    have hpk_pos : 0 < pk := by
      have : 0 < a * (1 - d) + d * w := by nlinarith [mul_pos ha (show 0 < 1 - d by linarith)]
      linarith
    have hc1 : pk ≤ a * (1 - d) + d * w := by
      have : a * (1 - d) + d * w - pk = (1 - d ^ 2) * (a - pk) := by rw [hwk]; ring
      nlinarith
    have hU0_f1 : spU a d pk w = spF1 a d pk w := by
      unfold spU q2EC2 spF1
      simp only [pair, Product.other, wbar2, what2, zeroFun, mul_zero, sub_zero, add_zero]
      rw [if_pos ⟨hc1, by linarith⟩]; ring
    have hU0_f2 : spU a d pk w = spF2 a pk := by
      have hdiff := spF2_sub_spF1 a d pk w hd0 hd1
      have h0 : a * (1 - d) + d * pk - w = 0 := by linarith [hwk]
      rw [h0, mul_zero, zero_div] at hdiff
      linarith
    have hU0_pos : 0 < spU a d pk w := by
      rw [hU0_f2]; unfold spF2; nlinarith
    have hstrict : ∀ p : ℝ, 0 ≤ p → p ≠ pk → spU a d p w < spU a d pk w := by
      intro p hp hne
      by_cases hpos : 0 < spU a d p w
      · have hle := spU_le_f1_f2 hd0 hd1 hp hpos
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hlt2 : spF2 a p < spF2 a pk := by
            have : spF2 a pk - spF2 a p = (pk - p) * (a - pk - p) / 2 := by unfold spF2; ring
            have : 0 < (pk - p) * (a - pk - p) / 2 := by nlinarith
            linarith
          linarith
        · have hlt1 : spF1 a d p w < spF1 a d pk w := by
            have : spF1 a d pk w - spF1 a d p w =
                (p - pk) * (p + pk - (a * (1 - d) + d * w)) / (2 * (1 - d ^ 2)) := by
              unfold spF1; ring
            have : 0 < (p - pk) * (p + pk - (a * (1 - d) + d * w)) / (2 * (1 - d ^ 2)) := by
              apply div_pos _ (by linarith); nlinarith
            linarith
          linarith
      · linarith
    refine ⟨fun p hp => ?_, fun p hp heq => ?_⟩
    · by_cases hEq : p = pk
      · rw [hEq]
      · exact (hstrict p hp hEq).le
    · by_contra hne
      linarith [hstrict p hp hne]
  · -- Branch 3: p* = a/2
    push Not at h2
    set p2 := a / 2 with hp2_def
    have hU0 : spU a d p2 w = spF2 a p2 := by
      unfold spU q2EC2 spF2
      simp only [pair, Product.other, wbar2, what2, zeroFun, mul_zero, sub_zero, add_zero]
      by_cases hwgt : a * (1 - d) + d * p2 < w
      · rw [if_neg (fun h => not_lt.mpr h.2 hwgt), if_pos ⟨by rw [hp2_def]; linarith, hwgt⟩]; ring
      · have hweq : w = a * (1 - d) + d * p2 := by rw [hp2_def] at hwgt ⊢; linarith
        have hc1 : p2 ≤ a * (1 - d) + d * w := by
          have : a * (1 - d) + d * w - p2 = (1 - d ^ 2) * (a - p2) := by rw [hweq]; ring
          have : p2 < a := by rw [hp2_def]; linarith
          nlinarith
        rw [if_pos ⟨hc1, by linarith⟩, hweq]
        field_simp [show (1 : ℝ) - d ^ 2 ≠ 0 by nlinarith]
        ring
    have hF2pos : 0 < spF2 a p2 := by unfold spF2; rw [hp2_def]; nlinarith
    have hquad : ∀ p, spF2 a p2 - spF2 a p = (p - p2) ^ 2 / 2 := by
      intro p; unfold spF2; rw [hp2_def]; ring
    refine ⟨fun p hp => ?_, fun p hp heq => ?_⟩
    · by_cases hpos : 0 < spU a d p w
      · have hle := (spU_le_f1_f2 hd0 hd1 hp hpos).2
        linarith [hquad p, sq_nonneg (p - p2)]
      · linarith
    · have hpos : 0 < spU a d p w := by linarith
      have hle := (spU_le_f1_f2 hd0 hd1 hp hpos).2
      have hsq0 : (p - p2) ^ 2 = 0 := by nlinarith [hquad p, sq_nonneg (p - p2)]
      linarith [sq_eq_zero_iff.mp hsq0]

lemma spBR_mono {a d w1 w2 : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hw12 : w1 ≤ w2) : spBR a d w1 ≤ spBR a d w2 := by
  have h2d2 : 0 < 2 - d ^ 2 := by nlinarith
  have ht_le : a * (1 - d) * (2 + d) / (2 - d ^ 2) ≤ a * (2 - d) / 2 := by
    rw [div_le_div_iff₀ h2d2 (by norm_num : (0 : ℝ) < 2)]
    have : 0 ≤ a * d ^ 3 := mul_nonneg ha.le (pow_nonneg hd0 3)
    nlinarith
  unfold spBR
  split_ifs with h1 h2 h3 h4 h5 h6
  · nlinarith
  · have hdpos : 0 < d := by
      by_contra h; have hd0' : d = 0 := le_antisymm (not_lt.mp h) hd0
      subst hd0'; simp at h2 h3; linarith
    have h1' : w1 * (2 - d ^ 2) ≤ a * (1 - d) * (2 + d) := (le_div_iff₀ h2d2).mp h1
    have h2' : a * (1 - d) * (2 + d) < w2 * (2 - d ^ 2) := (div_lt_iff₀ h2d2).mp (not_le.mp h2)
    rw [le_div_iff₀ hdpos]; nlinarith
  · have h1' : w1 * (2 - d ^ 2) ≤ a * (1 - d) * (2 + d) := (le_div_iff₀ h2d2).mp h1
    have : (a * (1 - d) + d * w1) / 2 ≤ a / 2 := by
      have : w1 ≤ a * (2 - d) / 2 := le_trans h1 ht_le
      nlinarith
    exact this
  · linarith
  · have hdpos : 0 < d := by
      by_contra h; have hd0' : d = 0 := le_antisymm (not_lt.mp h) hd0
      subst hd0'; simp at h1 h4; linarith
    exact div_le_div_of_nonneg_right (by linarith) hdpos.le
  · have hdpos : 0 < d := by
      by_contra h; have hd0' : d = 0 := le_antisymm (not_lt.mp h) hd0
      subst hd0'; simp at h1 h4; linarith
    rw [div_le_iff₀ hdpos]; linarith
  · linarith
  · linarith
  · exact le_rfl

lemma wLL_lt_thresh {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    wLL a d < a * (1 - d) * (2 + d) / (2 - d ^ 2) := by
  have h2d : 0 < 2 - d := by linarith
  have h2d2 : 0 < 2 - d ^ 2 := by nlinarith
  unfold wLL
  rw [mul_div_assoc', div_lt_div_iff₀ h2d h2d2]
  have : 0 < a * (1 - d) := mul_pos ha (by linarith)
  nlinarith

lemma spBR_at_wLL {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    spBR a d (wLL a d) = wLL a d := by
  have hlt := wLL_lt_thresh ha hd0 hd1
  unfold spBR
  rw [if_pos hlt.le]
  unfold wLL
  have h2d : 2 - d ≠ 0 := by linarith
  field_simp; ring

lemma spBR_lt_self_of_gt {a d w : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hgt : wLL a d < w) : spBR a d w < w := by
  have h2d : 0 < 2 - d := by linarith
  have h2d2 : 0 < 2 - d ^ 2 := by nlinarith
  unfold spBR
  split_ifs with h1 h2
  · unfold wLL at hgt
    rw [mul_div_assoc', div_lt_iff₀ h2d] at hgt
    linarith
  · have hdpos : 0 < d := by
      by_contra h; have hd0' : d = 0 := le_antisymm (not_lt.mp h) hd0
      subst hd0'; simp at h1 h2; linarith
    rw [div_lt_iff₀ hdpos]
    have hwa : w < a := by nlinarith
    nlinarith
  · push Not at h2
    have : a / 2 < a * (2 - d) / 2 := by nlinarith
    linarith

lemma spBR_gt_self_of_lt {a d w : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hlt : w < wLL a d) : w < spBR a d w := by
  have h2d : 0 < 2 - d := by linarith
  have ht := wLL_lt_thresh ha hd0 hd1
  unfold spBR
  rw [if_pos (lt_trans hlt ht).le]
  unfold wLL at hlt
  rw [mul_div_assoc', lt_div_iff₀ h2d] at hlt
  linarith

/-! ### Closed-form evaluations at `(wLL, wLL)` -/

lemma q2EC2_at_wLL {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) (i : Product) :
    q2EC2 a d zeroFun (pair (wLL a d) (wLL a d)) i = qLL a d := by
  have h2d : 0 < 2 - d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have hcond : wLL a d ≤ a * (1 - d) + d * wLL a d := by
    unfold wLL
    rw [mul_div_assoc', ← sub_nonneg]
    have : a * (1 - d) + d * (a * (1 - d) / (2 - d)) - a * (1 - d) / (2 - d) =
        a * (1 - d) / (2 - d) := by field_simp [h2d.ne']; ring
    rw [this]
    exact div_nonneg (mul_nonneg ha.le (by linarith)) h2d.le
  cases i <;>
  · unfold q2EC2 qLL wLL
    simp only [pair, Product.other, wbar2, what2, zeroFun, mul_zero, sub_zero, add_zero]
    rw [if_pos ⟨hcond, hcond⟩]
    have h1 : 2 - d ≠ 0 := h2d.ne'
    have h2 : 1 + d ≠ 0 := by linarith
    have h3 : 1 - d ^ 2 ≠ 0 := h1d2.ne'
    field_simp
    ring

lemma wLL_nonneg {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 ≤ wLL a d := by
  unfold wLL
  exact mul_nonneg ha.le (div_nonneg (by linarith) (by linarith))

lemma resellerProfit_at_wLL {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    {w : Prices} {x : Plan}
    (hw1 : ∀ i, w.w1 i = wLL a d)
    (heff : ∀ i, effPrice h w i = wLL a d)
    (hs1 : ∀ i, x.s1 i = qLL a d)
    (hs2 : ∀ i, x.s2 i = qLL a d)
    (hslack : ∀ i, (w.w1 i + h - effPrice h w i) * x.inv i = 0 ∧
      (w.w2 i - effPrice h w i) * x.q2 i = 0) :
    resellerProfit a d h w x = piLL a d := by
  rw [resellerProfit_decomp a d h w x]
  have hA := hslack .A
  have hB := hslack .B
  rw [hA.1, hA.2, hB.1, hB.2]
  simp only [resellerProfit2, marketPrice, zeroFun, Product.other, add_zero, hw1, heff, hs1, hs2]
  unfold wLL qLL piLL
  have h2d : 2 - d ≠ 0 := by linarith
  have h1d : 1 + d ≠ 0 := by linarith
  field_simp
  ring

lemma PiLL_eq {a d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    wLL a d * qLL a d + wLL a d * qLL a d = PiLL a d := by
  unfold wLL qLL PiLL
  have h2d : 2 - d ≠ 0 := by linarith
  have h1d : 1 + d ≠ 0 := by linarith
  field_simp; ring

lemma sumqLL_eq {a d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    qLL a d + qLL a d = sumqLL a d := by
  unfold qLL sumqLL
  have h2d : 2 - d ≠ 0 := by linarith
  have h1d : 1 + d ≠ 0 := by linarith
  field_simp; ring

/-- Helper: payoff of supplier A in any ResellerOptimal LL profile. -/
lemma payoff_A_le {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) (hh : 0 ≤ h)
    {τ : LLProfile} (hres : τ.ResellerOptimal a d h) (xA xB : LLOffer) :
    τ.payoff .A xA xB ≤
      spU a d (xA.1 : ℝ) (xB.1 : ℝ) +
      spU a d (min ((xA.1 : ℝ) + h) (xA.2 : ℝ)) (min ((xB.1 : ℝ) + h) (xB.2 : ℝ)) := by
  set w := llPrices xA xB
  have hw : w.Nonneg := fun i => by cases i <;> exact ⟨NNReal.coe_nonneg _, NNReal.coe_nonneg _⟩
  have hopt := hres w hw
  have hchar := optimal_plan_characterization ha hd0 hd1 hh hw hopt.1 hopt.2
  have hp2 := supplier_p2_le hh .A hopt.1 (hchar.2.2 .A)
  unfold LLProfile.payoff supplierProfit Plan.q1
  have hs1 : (τ.resp w).s1 .A = q2EC2 a d zeroFun (pair (xA.1 : ℝ) (xB.1 : ℝ)) .A := by
    rw [hchar.1]; rfl
  have hs2 : (τ.resp w).s2 .A =
      q2EC2 a d zeroFun (pair (min ((xA.1 : ℝ) + h) (xA.2 : ℝ)) (min ((xB.1 : ℝ) + h) (xB.2 : ℝ))) .A := by
    rw [hchar.2.1]
    congr 1; funext i; cases i <;> rfl
  have hwA1 : w.w1 .A = (xA.1 : ℝ) := rfl
  have heffA : effPrice h w .A = min ((xA.1 : ℝ) + h) (xA.2 : ℝ) := rfl
  unfold spU
  rw [← hs1, ← hs2, ← heffA, ← hwA1]
  linarith

lemma payoff_B_le {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) (hh : 0 ≤ h)
    {τ : LLProfile} (hres : τ.ResellerOptimal a d h) (xA xB : LLOffer) :
    τ.payoff .B xA xB ≤
      spU a d (xB.1 : ℝ) (xA.1 : ℝ) +
      spU a d (min ((xB.1 : ℝ) + h) (xB.2 : ℝ)) (min ((xA.1 : ℝ) + h) (xA.2 : ℝ)) := by
  set w := llPrices xA xB
  have hw : w.Nonneg := fun i => by cases i <;> exact ⟨NNReal.coe_nonneg _, NNReal.coe_nonneg _⟩
  have hopt := hres w hw
  have hchar := optimal_plan_characterization ha hd0 hd1 hh hw hopt.1 hopt.2
  have hp2 := supplier_p2_le hh .B hopt.1 (hchar.2.2 .B)
  unfold LLProfile.payoff supplierProfit Plan.q1
  have hs1 : (τ.resp w).s1 .B = q2EC2 a d zeroFun (pair (xB.1 : ℝ) (xA.1 : ℝ)) .A := by
    rw [hchar.1]; exact q2EC2_symm a d (xB.1 : ℝ) (xA.1 : ℝ)
  have hs2 : (τ.resp w).s2 .B =
      q2EC2 a d zeroFun (pair (min ((xB.1 : ℝ) + h) (xB.2 : ℝ)) (min ((xA.1 : ℝ) + h) (xA.2 : ℝ))) .A := by
    rw [hchar.2.1]
    have : effPrice h w = pair (min ((xA.1 : ℝ) + h) (xA.2 : ℝ)) (min ((xB.1 : ℝ) + h) (xB.2 : ℝ)) := by
      funext i; cases i <;> rfl
    rw [this]; exact q2EC2_symm a d _ _
  have hwB1 : w.w1 .B = (xB.1 : ℝ) := rfl
  have heffB : effPrice h w .B = min ((xB.1 : ℝ) + h) (xB.2 : ℝ) := rfl
  unfold spU
  rw [← hs1, ← hs2, ← heffB, ← hwB1]
  linarith

lemma payoff_A_eq_of_lt {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) (hh : 0 ≤ h)
    {τ : LLProfile} (hres : τ.ResellerOptimal a d h) (xA xB : LLOffer)
    (hlt : (xA.2 : ℝ) < (xA.1 : ℝ) + h) :
    τ.payoff .A xA xB =
      spU a d (xA.1 : ℝ) (xB.1 : ℝ) +
      spU a d (xA.2 : ℝ) (min ((xB.1 : ℝ) + h) (xB.2 : ℝ)) := by
  set w := llPrices xA xB
  have hw : w.Nonneg := fun i => by cases i <;> exact ⟨NNReal.coe_nonneg _, NNReal.coe_nonneg _⟩
  have hopt := hres w hw
  have hchar := optimal_plan_characterization ha hd0 hd1 hh hw hopt.1 hopt.2
  have hp2 := (supplier_p2_eq_of_lt .A (hchar.2.2 .A) hlt).2
  unfold LLProfile.payoff supplierProfit Plan.q1
  have heffA : effPrice h w .A = (xA.2 : ℝ) := min_eq_right hlt.le
  have hs1 : (τ.resp w).s1 .A = q2EC2 a d zeroFun (pair (xA.1 : ℝ) (xB.1 : ℝ)) .A := by
    rw [hchar.1]; rfl
  have hs2 : (τ.resp w).s2 .A =
      q2EC2 a d zeroFun (pair (xA.2 : ℝ) (min ((xB.1 : ℝ) + h) (xB.2 : ℝ))) .A := by
    rw [hchar.2.1]
    congr 1; funext i; cases i
    · exact heffA
    · rfl
  have hwA1 : w.w1 .A = (xA.1 : ℝ) := rfl
  unfold spU
  rw [← hs1, ← hs2, ← hwA1, ← heffA]
  linarith

lemma payoff_B_eq_of_lt {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) (hh : 0 ≤ h)
    {τ : LLProfile} (hres : τ.ResellerOptimal a d h) (xA xB : LLOffer)
    (hlt : (xB.2 : ℝ) < (xB.1 : ℝ) + h) :
    τ.payoff .B xA xB =
      spU a d (xB.1 : ℝ) (xA.1 : ℝ) +
      spU a d (xB.2 : ℝ) (min ((xA.1 : ℝ) + h) (xA.2 : ℝ)) := by
  set w := llPrices xA xB
  have hw : w.Nonneg := fun i => by cases i <;> exact ⟨NNReal.coe_nonneg _, NNReal.coe_nonneg _⟩
  have hopt := hres w hw
  have hchar := optimal_plan_characterization ha hd0 hd1 hh hw hopt.1 hopt.2
  have hp2 := (supplier_p2_eq_of_lt .B (hchar.2.2 .B) hlt).2
  unfold LLProfile.payoff supplierProfit Plan.q1
  have heffB : effPrice h w .B = (xB.2 : ℝ) := min_eq_right hlt.le
  have hs1 : (τ.resp w).s1 .B = q2EC2 a d zeroFun (pair (xB.1 : ℝ) (xA.1 : ℝ)) .A := by
    rw [hchar.1]; exact q2EC2_symm a d _ _
  have hs2 : (τ.resp w).s2 .B =
      q2EC2 a d zeroFun (pair (xB.2 : ℝ) (min ((xA.1 : ℝ) + h) (xA.2 : ℝ))) .A := by
    rw [hchar.2.1]
    have : effPrice h w = pair (min ((xA.1 : ℝ) + h) (xA.2 : ℝ)) (xB.2 : ℝ) := by
      funext i; cases i
      · rfl
      · exact heffB
    rw [this]; exact q2EC2_symm a d _ _
  have hwB1 : w.w1 .B = (xB.1 : ℝ) := rfl
  unfold spU
  rw [← hs1, ← hs2, ← hwB1, ← heffB]
  linarith

lemma payoff_A_eq_of_h0_eq {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    {τ : LLProfile} (hres : τ.ResellerOptimal a d 0) (xA xB : LLOffer)
    (heq : (xA.2 : ℝ) = (xA.1 : ℝ)) :
    τ.payoff .A xA xB =
      spU a d (xA.1 : ℝ) (xB.1 : ℝ) +
      spU a d (xA.2 : ℝ) (min (xB.1 : ℝ) (xB.2 : ℝ)) := by
  set w := llPrices xA xB
  have hw : w.Nonneg := fun i => by cases i <;> exact ⟨NNReal.coe_nonneg _, NNReal.coe_nonneg _⟩
  have hopt := hres w hw
  have hchar := optimal_plan_characterization ha hd0 hd1 le_rfl hw hopt.1 hopt.2
  have hp2 := supplier_p2_eq_of_h0_eq (w := w) (x := τ.resp w) .A heq
  unfold LLProfile.payoff supplierProfit Plan.q1
  have heffA : effPrice 0 w .A = (xA.2 : ℝ) := by simp [effPrice, w, llPrices, pair, heq]
  have hs1 : (τ.resp w).s1 .A = q2EC2 a d zeroFun (pair (xA.1 : ℝ) (xB.1 : ℝ)) .A := by
    rw [hchar.1]; rfl
  have hs2 : (τ.resp w).s2 .A =
      q2EC2 a d zeroFun (pair (xA.2 : ℝ) (min (xB.1 : ℝ) (xB.2 : ℝ))) .A := by
    rw [hchar.2.1]
    congr 1; funext i; cases i
    · exact heffA
    · simp [effPrice, w, llPrices, pair]
  have hwA1 : w.w1 .A = (xA.1 : ℝ) := rfl
  unfold spU
  rw [← hs1, ← hs2, ← hwA1, ← heffA]
  linarith

lemma payoff_B_eq_of_h0_eq {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    {τ : LLProfile} (hres : τ.ResellerOptimal a d 0) (xA xB : LLOffer)
    (heq : (xB.2 : ℝ) = (xB.1 : ℝ)) :
    τ.payoff .B xA xB =
      spU a d (xB.1 : ℝ) (xA.1 : ℝ) +
      spU a d (xB.2 : ℝ) (min (xA.1 : ℝ) (xA.2 : ℝ)) := by
  set w := llPrices xA xB
  have hw : w.Nonneg := fun i => by cases i <;> exact ⟨NNReal.coe_nonneg _, NNReal.coe_nonneg _⟩
  have hopt := hres w hw
  have hchar := optimal_plan_characterization ha hd0 hd1 le_rfl hw hopt.1 hopt.2
  have hp2 := supplier_p2_eq_of_h0_eq (w := w) (x := τ.resp w) .B heq
  unfold LLProfile.payoff supplierProfit Plan.q1
  have heffB : effPrice 0 w .B = (xB.2 : ℝ) := by simp [effPrice, w, llPrices, pair, heq]
  have hs1 : (τ.resp w).s1 .B = q2EC2 a d zeroFun (pair (xB.1 : ℝ) (xA.1 : ℝ)) .A := by
    rw [hchar.1]; exact q2EC2_symm a d _ _
  have hs2 : (τ.resp w).s2 .B =
      q2EC2 a d zeroFun (pair (xB.2 : ℝ) (min (xA.1 : ℝ) (xA.2 : ℝ))) .A := by
    rw [hchar.2.1]
    have : effPrice 0 w = pair (min (xA.1 : ℝ) (xA.2 : ℝ)) (xB.2 : ℝ) := by
      funext i; cases i
      · simp [effPrice, w, llPrices, pair]
      · exact heffB
    rw [this]; exact q2EC2_symm a d _ _
  have hwB1 : w.w1 .B = (xB.1 : ℝ) := rfl
  unfold spU
  rw [← hs1, ← hs2, ← hwB1, ← heffB]
  linarith

end LongShortSI.LLAux

theorem solution (a d h : ℝ) (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) (hh : 0 ≤ h) :
    (∃ τ : LLProfile, τ.IsSPE a d h ∧ MatchesLL a d (τ.outcome a d h)) ∧
    (∀ τ : LLProfile, τ.IsSPE a d h →
      (∀ i, (τ.outcome a d h).w1 i = wLL a d ∧ wLL a d ≤ (τ.outcome a d h).w2 i ∧
        (τ.outcome a d h).s1 i = qLL a d ∧ (τ.outcome a d h).s2 i = qLL a d ∧
        (τ.outcome a d h).supplier i = PiLL a d) ∧
      (τ.outcome a d h).reseller = piLL a d ∧
      (0 < h → MatchesLL a d (τ.outcome a d h))) := by
  open LongShortSI.LLAux in
  have hwLL_nn : 0 ≤ wLL a d := wLL_nonneg ha hd0 hd1
  set wstar : ℝ≥0 := (wLL a d).toNNReal
  have hwstar : (wstar : ℝ) = wLL a d := Real.coe_toNNReal _ hwLL_nn
  constructor
  · -- Part 1: Existence of an LL SPE matching Table 2's LL column
    let τ : LLProfile := ⟨(wstar, wstar), (wstar, wstar), optResp a d h⟩
    have hτ_res : τ.ResellerOptimal a d h := fun w hw => optResp_optimal ha hd0 hd1 hh hw
    refine ⟨τ, ⟨hτ_res, ?_, ?_⟩, ?_⟩
    · -- Supplier A Nash condition
      intro yA
      have hle := payoff_A_le ha hd0 hd1 hh hτ_res yA (wstar, wstar)
      have hminB : min ((wstar : ℝ) + h) (wstar : ℝ) = wLL a d := by rw [hwstar]; exact min_eq_right (by linarith)
      rw [hminB, hwstar] at hle
      have hmax1 := (spBR_unique_max ha hd0 hd1 hwLL_nn).1 (yA.1 : ℝ) (NNReal.coe_nonneg _)
      have hmax2 := (spBR_unique_max ha hd0 hd1 hwLL_nn).1
        (min ((yA.1 : ℝ) + h) (yA.2 : ℝ))
        (le_min (add_nonneg (NNReal.coe_nonneg _) hh) (NNReal.coe_nonneg _))
      rw [spBR_at_wLL ha hd0 hd1] at hmax1 hmax2
      have hpay : τ.payoff .A (wstar, wstar) (wstar, wstar) =
          spU a d (wLL a d) (wLL a d) + spU a d (wLL a d) (wLL a d) := by
        unfold LLProfile.payoff supplierProfit Plan.q1 spU
        simp only [τ, optResp, llPrices, pair, hwstar]
        have hle' : wLL a d ≤ wLL a d + h := by linarith
        have heff : effPrice h { w1 := pair (wLL a d) (wLL a d), w2 := pair (wLL a d) (wLL a d) } =
            pair (wLL a d) (wLL a d) := by
          funext i; cases i <;> simp [effPrice, pair, min_eq_right hle']
        rw [if_pos hle', if_pos hle', heff]
        ring
      linarith
    · -- Supplier B Nash condition
      intro yB
      have hle := payoff_B_le ha hd0 hd1 hh hτ_res (wstar, wstar) yB
      have hminA : min ((wstar : ℝ) + h) (wstar : ℝ) = wLL a d := by rw [hwstar]; exact min_eq_right (by linarith)
      rw [hminA, hwstar] at hle
      have hmax1 := (spBR_unique_max ha hd0 hd1 hwLL_nn).1 (yB.1 : ℝ) (NNReal.coe_nonneg _)
      have hmax2 := (spBR_unique_max ha hd0 hd1 hwLL_nn).1
        (min ((yB.1 : ℝ) + h) (yB.2 : ℝ))
        (le_min (add_nonneg (NNReal.coe_nonneg _) hh) (NNReal.coe_nonneg _))
      rw [spBR_at_wLL ha hd0 hd1] at hmax1 hmax2
      have hpay : τ.payoff .B (wstar, wstar) (wstar, wstar) =
          spU a d (wLL a d) (wLL a d) + spU a d (wLL a d) (wLL a d) := by
        unfold LLProfile.payoff supplierProfit Plan.q1 spU
        simp only [τ, optResp, llPrices, pair, hwstar]
        have hle' : wLL a d ≤ wLL a d + h := by linarith
        have heff : effPrice h { w1 := pair (wLL a d) (wLL a d), w2 := pair (wLL a d) (wLL a d) } =
            pair (wLL a d) (wLL a d) := by
          funext i; cases i <;> simp [effPrice, pair, min_eq_right hle']
        rw [if_pos hle', if_pos hle', heff]
        have hsym := q2EC2_symm a d (wLL a d) (wLL a d)
        rw [hsym]; ring
      linarith
    · -- MatchesLL
      set w0 := llPrices (wstar, wstar) (wstar, wstar)
      have hw1 : ∀ i, w0.w1 i = wLL a d := fun i => by cases i <;> simp [w0, llPrices, pair, hwstar]
      have hw2 : ∀ i, w0.w2 i = wLL a d := fun i => by cases i <;> simp [w0, llPrices, pair, hwstar]
      have hle' : wLL a d ≤ wLL a d + h := by linarith
      have heff : effPrice h w0 = pair (wLL a d) (wLL a d) := by
        funext i; cases i <;> simp [effPrice, w0, llPrices, pair, hwstar, min_eq_right hle']
      have hw1fun : w0.w1 = pair (wLL a d) (wLL a d) := by
        funext i; cases i <;> simp [w0, llPrices, pair, hwstar]
      have hs1 : ∀ i, (optResp a d h w0).s1 i = qLL a d := fun i => by
        simp only [optResp, hw1fun]; exact q2EC2_at_wLL ha hd0 hd1 i
      have hinv : ∀ i, (optResp a d h w0).inv i = 0 := fun i => by
        simp only [optResp, hw1, hw2, if_pos hle']
      have hq2 : ∀ i, (optResp a d h w0).q2 i = qLL a d := fun i => by
        simp only [optResp, hw1, hw2, if_pos hle', heff]; exact q2EC2_at_wLL ha hd0 hd1 i
      have hs2 : ∀ i, (optResp a d h w0).s2 i = qLL a d := fun i => by
        simp only [Plan.s2, hq2 i, hinv i, add_zero]
      have hq1 : ∀ i, (optResp a d h w0).q1 i = qLL a d := fun i => by
        simp only [Plan.q1, hs1 i, hinv i, add_zero]
      refine ⟨fun i => ?_, ?_⟩
      · refine ⟨hw1 i, hw2 i, hq1 i, hq2 i, hs1 i, hs2 i, ?_, hinv i, ?_⟩
        · change (optResp a d h w0).q1 i + (optResp a d h w0).q2 i = sumqLL a d
          rw [hq1 i, hq2 i]; exact sumqLL_eq hd0 hd1
        · change supplierProfit w0 (optResp a d h w0) i = PiLL a d
          unfold supplierProfit; rw [hw1 i, hw2 i, hq1 i, hq2 i]; exact PiLL_eq hd0 hd1
      · change resellerProfit a d h w0 (optResp a d h w0) = piLL a d
        have hslack : ∀ i, (w0.w1 i + h - effPrice h w0 i) * (optResp a d h w0).inv i = 0 ∧
            (w0.w2 i - effPrice h w0 i) * (optResp a d h w0).q2 i = 0 := by
          intro i
          rw [hinv i, mul_zero]
          refine ⟨rfl, ?_⟩
          have : effPrice h w0 i = wLL a d := by rw [heff]; cases i <;> rfl
          rw [hw2 i, this, sub_self, zero_mul]
        exact resellerProfit_at_wLL ha hd0 hd1 hw1 (fun i => by rw [heff]; cases i <;> rfl) hs1 hs2 hslack
  · -- Part 2 & 3: Uniqueness for any LL SPE `τ`
    intro τ hSPE
    rcases hSPE with ⟨hres, hNashA, hNashB⟩
    set wA1 : ℝ := (τ.offerA.1 : ℝ)
    set wA2 : ℝ := (τ.offerA.2 : ℝ)
    set wB1 : ℝ := (τ.offerB.1 : ℝ)
    set wB2 : ℝ := (τ.offerB.2 : ℝ)
    set eA : ℝ := min (wA1 + h) wA2
    set eB : ℝ := min (wB1 + h) wB2
    have hwA1_nn : 0 ≤ wA1 := NNReal.coe_nonneg _
    have hwA2_nn : 0 ≤ wA2 := NNReal.coe_nonneg _
    have hwB1_nn : 0 ≤ wB1 := NNReal.coe_nonneg _
    have hwB2_nn : 0 ≤ wB2 := NNReal.coe_nonneg _
    have heA_nn : 0 ≤ eA := le_min (add_nonneg hwA1_nn hh) hwA2_nn
    have heB_nn : 0 ≤ eB := le_min (add_nonneg hwB1_nn hh) hwB2_nn
    -- Step 1: wA1 ≥ BR(wB1) and wB1 ≥ BR(wA1)
    have hwA1_ge : spBR a d wB1 ≤ wA1 := by
      by_contra hlt
      push Not at hlt
      set p1 : ℝ≥0 := (spBR a d wB1).toNNReal
      set p2 : ℝ≥0 := eA.toNNReal
      have hp1 : (p1 : ℝ) = spBR a d wB1 := Real.coe_toNNReal _ (spBR_pos ha hd0 hd1 hwB1_nn).le
      have hp2 : (p2 : ℝ) = eA := Real.coe_toNNReal _ heA_nn
      have hstrict_lt : (p2 : ℝ) < (p1 : ℝ) + h := by
        rw [hp1, hp2]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hdev := payoff_A_eq_of_lt ha hd0 hd1 hh hres (p1, p2) τ.offerB hstrict_lt
      rw [hp1, hp2] at hdev
      have hcur := payoff_A_le ha hd0 hd1 hh hres τ.offerA τ.offerB
      have hne := hNashA (p1, p2)
      have hmax1 := spBR_unique_max ha hd0 hd1 hwB1_nn
      have hu1_lt : spU a d wA1 wB1 < spU a d (spBR a d wB1) wB1 :=
        lt_of_le_of_ne (hmax1.1 wA1 hwA1_nn) (fun heq => hlt.ne (hmax1.2 wA1 hwA1_nn heq))
      linarith
    have hwB1_ge : spBR a d wA1 ≤ wB1 := by
      by_contra hlt
      push Not at hlt
      set p1 : ℝ≥0 := (spBR a d wA1).toNNReal
      set p2 : ℝ≥0 := eB.toNNReal
      have hp1 : (p1 : ℝ) = spBR a d wA1 := Real.coe_toNNReal _ (spBR_pos ha hd0 hd1 hwA1_nn).le
      have hp2 : (p2 : ℝ) = eB := Real.coe_toNNReal _ heB_nn
      have hstrict_lt : (p2 : ℝ) < (p1 : ℝ) + h := by
        rw [hp1, hp2]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hdev := payoff_B_eq_of_lt ha hd0 hd1 hh hres τ.offerA (p1, p2) hstrict_lt
      rw [hp1, hp2] at hdev
      have hcur := payoff_B_le ha hd0 hd1 hh hres τ.offerA τ.offerB
      have hne := hNashB (p1, p2)
      have hmax1 := spBR_unique_max ha hd0 hd1 hwA1_nn
      have hu1_lt : spU a d wB1 wA1 < spU a d (spBR a d wA1) wA1 :=
        lt_of_le_of_ne (hmax1.1 wB1 hwB1_nn) (fun heq => hlt.ne (hmax1.2 wB1 hwB1_nn heq))
      linarith
    -- Step 2: eA ≤ BR(eB) and eB ≤ BR(eA)
    have heA_le : eA ≤ spBR a d eB := by
      by_contra hgt
      push Not at hgt
      set p2 : ℝ≥0 := (spBR a d eB).toNNReal
      have hp2 : (p2 : ℝ) = spBR a d eB := Real.coe_toNNReal _ (spBR_pos ha hd0 hd1 heB_nn).le
      have hstrict_lt : (p2 : ℝ) < wA1 + h := by
        rw [hp2]; exact lt_of_lt_of_le hgt (min_le_left _ _)
      have hdev := payoff_A_eq_of_lt ha hd0 hd1 hh hres (τ.offerA.1, p2) τ.offerB hstrict_lt
      rw [hp2] at hdev
      have hcur := payoff_A_le ha hd0 hd1 hh hres τ.offerA τ.offerB
      have hne := hNashA (τ.offerA.1, p2)
      have hmax2 := spBR_unique_max ha hd0 hd1 heB_nn
      have hu2_lt : spU a d eA eB < spU a d (spBR a d eB) eB :=
        lt_of_le_of_ne (hmax2.1 eA heA_nn) (fun heq => hgt.ne' (hmax2.2 eA heA_nn heq))
      linarith
    have heB_le : eB ≤ spBR a d eA := by
      by_contra hgt
      push Not at hgt
      set p2 : ℝ≥0 := (spBR a d eA).toNNReal
      have hp2 : (p2 : ℝ) = spBR a d eA := Real.coe_toNNReal _ (spBR_pos ha hd0 hd1 heA_nn).le
      have hstrict_lt : (p2 : ℝ) < wB1 + h := by
        rw [hp2]; exact lt_of_lt_of_le hgt (min_le_left _ _)
      have hdev := payoff_B_eq_of_lt ha hd0 hd1 hh hres τ.offerA (τ.offerB.1, p2) hstrict_lt
      rw [hp2] at hdev
      have hcur := payoff_B_le ha hd0 hd1 hh hres τ.offerA τ.offerB
      have hne := hNashB (τ.offerB.1, p2)
      have hmax2 := spBR_unique_max ha hd0 hd1 heA_nn
      have hu2_lt : spU a d eB eA < spU a d (spBR a d eA) eA :=
        lt_of_le_of_ne (hmax2.1 eB heB_nn) (fun heq => hgt.ne' (hmax2.2 eB heB_nn heq))
      linarith
    -- Step 3: Deduce wA1 ≥ wLL, wB1 ≥ wLL, eA ≤ wLL, eB ≤ wLL
    have hw1_ge_wLL : wLL a d ≤ wA1 ∧ wLL a d ≤ wB1 := by
      have hm : wLL a d ≤ min wA1 wB1 := by
        by_contra hlt; push Not at hlt
        have hbr : min wA1 wB1 < spBR a d (min wA1 wB1) := spBR_gt_self_of_lt ha hd0 hd1 hlt
        rcases le_total wA1 wB1 with hAB | hBA
        · have h1 : spBR a d (min wA1 wB1) ≤ spBR a d wB1 := spBR_mono ha hd0 hd1 (min_le_right _ _)
          rw [min_eq_left hAB] at hbr h1; linarith
        · have h1 : spBR a d (min wA1 wB1) ≤ spBR a d wA1 := spBR_mono ha hd0 hd1 (min_le_left _ _)
          rw [min_eq_right hBA] at hbr h1; linarith
      exact ⟨le_trans hm (min_le_left _ _), le_trans hm (min_le_right _ _)⟩
    have he_le_wLL : eA ≤ wLL a d ∧ eB ≤ wLL a d := by
      have hM : max eA eB ≤ wLL a d := by
        by_contra hgt; push Not at hgt
        have hbr : spBR a d (max eA eB) < max eA eB := spBR_lt_self_of_gt ha hd0 hd1 hgt
        rcases le_total eA eB with hAB | hBA
        · have h1 : spBR a d eA ≤ spBR a d (max eA eB) := spBR_mono ha hd0 hd1 (le_max_left _ _)
          rw [max_eq_right hAB] at hbr h1; linarith
        · have h1 : spBR a d eB ≤ spBR a d (max eA eB) := spBR_mono ha hd0 hd1 (le_max_right _ _)
          rw [max_eq_left hBA] at hbr h1; linarith
      exact ⟨le_trans (le_max_left _ _) hM, le_trans (le_max_right _ _) hM⟩
    -- Step 4: Since BR(eB) ≤ wLL ≤ BR(wB1) ≤ BR(wB1) + h, unconstrained best response is achievable!
    have hA_eq : wA1 = spBR a d wB1 ∧ eA = spBR a d eB := by
      have hbr_le : spBR a d eB ≤ spBR a d wB1 := by
        calc spBR a d eB ≤ spBR a d (wLL a d) := spBR_mono ha hd0 hd1 he_le_wLL.2
        _ = wLL a d := spBR_at_wLL ha hd0 hd1
        _ = spBR a d (wLL a d) := (spBR_at_wLL ha hd0 hd1).symm
        _ ≤ spBR a d wB1 := spBR_mono ha hd0 hd1 hw1_ge_wLL.2
      set p1 : ℝ≥0 := (spBR a d wB1).toNNReal
      set p2 : ℝ≥0 := (spBR a d eB).toNNReal
      have hp1 : (p1 : ℝ) = spBR a d wB1 := Real.coe_toNNReal _ (spBR_pos ha hd0 hd1 hwB1_nn).le
      have hp2 : (p2 : ℝ) = spBR a d eB := Real.coe_toNNReal _ (spBR_pos ha hd0 hd1 heB_nn).le
      have hdev : τ.payoff .A (p1, p2) τ.offerB =
          spU a d (spBR a d wB1) wB1 + spU a d (spBR a d eB) eB := by
        by_cases hlt : (p2 : ℝ) < (p1 : ℝ) + h
        · have := payoff_A_eq_of_lt ha hd0 hd1 hh hres (p1, p2) τ.offerB hlt
          rw [hp1, hp2] at this; exact this
        · have hh0 : h = 0 := by linarith
          have heq : (p2 : ℝ) = (p1 : ℝ) := by linarith
          subst hh0
          have := payoff_A_eq_of_h0_eq ha hd0 hd1 hres (p1, p2) τ.offerB heq
          rw [hp1, hp2] at this
          simpa [eB] using this
      have hcur := payoff_A_le ha hd0 hd1 hh hres τ.offerA τ.offerB
      have hne := hNashA (p1, p2)
      have hmax1 := spBR_unique_max ha hd0 hd1 hwB1_nn
      have hmax2 := spBR_unique_max ha hd0 hd1 heB_nn
      have h1le := hmax1.1 wA1 hwA1_nn
      have h2le := hmax2.1 eA heA_nn
      exact ⟨hmax1.2 wA1 hwA1_nn (by linarith), hmax2.2 eA heA_nn (by linarith)⟩
    have hB_eq : wB1 = spBR a d wA1 ∧ eB = spBR a d eA := by
      have hbr_le : spBR a d eA ≤ spBR a d wA1 := by
        calc spBR a d eA ≤ spBR a d (wLL a d) := spBR_mono ha hd0 hd1 he_le_wLL.1
        _ = wLL a d := spBR_at_wLL ha hd0 hd1
        _ = spBR a d (wLL a d) := (spBR_at_wLL ha hd0 hd1).symm
        _ ≤ spBR a d wA1 := spBR_mono ha hd0 hd1 hw1_ge_wLL.1
      set p1 : ℝ≥0 := (spBR a d wA1).toNNReal
      set p2 : ℝ≥0 := (spBR a d eA).toNNReal
      have hp1 : (p1 : ℝ) = spBR a d wA1 := Real.coe_toNNReal _ (spBR_pos ha hd0 hd1 hwA1_nn).le
      have hp2 : (p2 : ℝ) = spBR a d eA := Real.coe_toNNReal _ (spBR_pos ha hd0 hd1 heA_nn).le
      have hdev : τ.payoff .B τ.offerA (p1, p2) =
          spU a d (spBR a d wA1) wA1 + spU a d (spBR a d eA) eA := by
        by_cases hlt : (p2 : ℝ) < (p1 : ℝ) + h
        · have := payoff_B_eq_of_lt ha hd0 hd1 hh hres τ.offerA (p1, p2) hlt
          rw [hp1, hp2] at this; exact this
        · have hh0 : h = 0 := by linarith
          have heq : (p2 : ℝ) = (p1 : ℝ) := by linarith
          subst hh0
          have := payoff_B_eq_of_h0_eq ha hd0 hd1 hres τ.offerA (p1, p2) heq
          rw [hp1, hp2] at this
          simpa [eA] using this
      have hcur := payoff_B_le ha hd0 hd1 hh hres τ.offerA τ.offerB
      have hne := hNashB (p1, p2)
      have hmax1 := spBR_unique_max ha hd0 hd1 hwA1_nn
      have hmax2 := spBR_unique_max ha hd0 hd1 heA_nn
      have h1le := hmax1.1 wB1 hwB1_nn
      have h2le := hmax2.1 eB heB_nn
      exact ⟨hmax1.2 wB1 hwB1_nn (by linarith), hmax2.2 eB heB_nn (by linarith)⟩
    -- Step 5: Conclude wA1 = wB1 = eA = eB = wLL a d
    have hw1_le_wLL : max wA1 wB1 ≤ wLL a d := by
      by_contra hgt; push Not at hgt
      have hbr : spBR a d (max wA1 wB1) < max wA1 wB1 := spBR_lt_self_of_gt ha hd0 hd1 hgt
      rcases le_total wA1 wB1 with hAB | hBA
      · have h1 : spBR a d wA1 ≤ spBR a d (max wA1 wB1) := spBR_mono ha hd0 hd1 (le_max_left _ _)
        rw [max_eq_right hAB] at hbr h1; linarith [hB_eq.1]
      · have h1 : spBR a d wB1 ≤ spBR a d (max wA1 wB1) := spBR_mono ha hd0 hd1 (le_max_right _ _)
        rw [max_eq_left hBA] at hbr h1; linarith [hA_eq.1]
    have he_ge_wLL : wLL a d ≤ min eA eB := by
      by_contra hlt; push Not at hlt
      have hbr : min eA eB < spBR a d (min eA eB) := spBR_gt_self_of_lt ha hd0 hd1 hlt
      rcases le_total eA eB with hAB | hBA
      · have h1 : spBR a d (min eA eB) ≤ spBR a d eB := spBR_mono ha hd0 hd1 (min_le_right _ _)
        rw [min_eq_left hAB] at hbr h1; linarith [hA_eq.2]
      · have h1 : spBR a d (min eA eB) ≤ spBR a d eA := spBR_mono ha hd0 hd1 (min_le_left _ _)
        rw [min_eq_right hBA] at hbr h1; linarith [hB_eq.2]
    have hwA1_eq : wA1 = wLL a d := le_antisymm (le_trans (le_max_left _ _) hw1_le_wLL) hw1_ge_wLL.1
    have hwB1_eq : wB1 = wLL a d := le_antisymm (le_trans (le_max_right _ _) hw1_le_wLL) hw1_ge_wLL.2
    have heA_eq : eA = wLL a d := le_antisymm he_le_wLL.1 (le_trans he_ge_wLL (min_le_left _ _))
    have heB_eq : eB = wLL a d := le_antisymm he_le_wLL.2 (le_trans he_ge_wLL (min_le_right _ _))
    -- Step 6: Extract all outcome fields
    set w0 := llPrices τ.offerA τ.offerB
    have hw0_nn : w0.Nonneg := fun i => by cases i <;> exact ⟨NNReal.coe_nonneg _, NNReal.coe_nonneg _⟩
    have hopt := hres w0 hw0_nn
    have hchar := optimal_plan_characterization ha hd0 hd1 hh hw0_nn hopt.1 hopt.2
    have hw1_all : ∀ i, w0.w1 i = wLL a d := fun i => by cases i; exact hwA1_eq; exact hwB1_eq
    have heff_all : ∀ i, effPrice h w0 i = wLL a d := fun i => by cases i; exact heA_eq; exact heB_eq
    have hw2_ge : ∀ i, wLL a d ≤ w0.w2 i := fun i => by
      rw [← heff_all i]; exact min_le_right _ _
    have hs1_all : ∀ i, (τ.resp w0).s1 i = qLL a d := fun i => by
      rw [hchar.1]
      have : w0.w1 = pair (wLL a d) (wLL a d) := by funext k; cases k <;> simp [hw1_all, pair]
      rw [this]; exact q2EC2_at_wLL ha hd0 hd1 i
    have hs2_all : ∀ i, (τ.resp w0).s2 i = qLL a d := fun i => by
      rw [hchar.2.1]
      have : effPrice h w0 = pair (wLL a d) (wLL a d) := by funext k; cases k <;> simp [heff_all, pair]
      rw [this]; exact q2EC2_at_wLL ha hd0 hd1 i
    have hsup_all : ∀ i, supplierProfit w0 (τ.resp w0) i = PiLL a d := by
      intro i
      unfold supplierProfit Plan.q1
      rw [hw1_all i, hs1_all i]
      have hp2_eq : w0.w1 i * (τ.resp w0).inv i + w0.w2 i * (τ.resp w0).q2 i =
          wLL a d * qLL a d := by
        rcases eq_or_lt_of_le hh with rfl | hhpos
        · have := supplier_p2_eq_of_h0_le (w := w0) (x := τ.resp w0) i (hchar.2.2 i)
          rw [heff_all i, hs2_all i] at this; exact this
        · have hw2_eq : w0.w2 i = wLL a d := by
            have hmin := heff_all i
            unfold effPrice at hmin
            rw [hw1_all i] at hmin
            rcases min_cases (wLL a d + h) (w0.w2 i) with ⟨h1, _⟩ | ⟨h2, _⟩
            · linarith
            · linarith
          have hlt : w0.w2 i < w0.w1 i + h := by rw [hw1_all i, hw2_eq]; linarith
          have := (supplier_p2_eq_of_lt i (hchar.2.2 i) hlt).2
          rw [heff_all i, hs2_all i] at this; exact this
      rw [← hw1_all i] at hp2_eq ⊢
      rw [mul_add, add_assoc, hp2_eq, hw1_all i]
      exact PiLL_eq hd0 hd1
    have hres_eq : resellerProfit a d h w0 (τ.resp w0) = piLL a d :=
      resellerProfit_at_wLL ha hd0 hd1 hw1_all heff_all hs1_all hs2_all hchar.2.2
    refine ⟨fun i => ⟨hw1_all i, hw2_ge i, hs1_all i, hs2_all i, hsup_all i⟩, hres_eq, fun hhpos => ?_⟩
    -- Part 3: h > 0 implies MatchesLL
    refine ⟨fun i => ?_, hres_eq⟩
    have hw2_eq : w0.w2 i = wLL a d := by
      have hmin := heff_all i
      unfold effPrice at hmin
      rw [hw1_all i] at hmin
      rcases min_cases (wLL a d + h) (w0.w2 i) with ⟨h1, _⟩ | ⟨h2, _⟩
      · linarith
      · linarith
    have hlt : w0.w2 i < w0.w1 i + h := by rw [hw1_all i, hw2_eq]; linarith
    have hinv : (τ.resp w0).inv i = 0 := (supplier_p2_eq_of_lt i (hchar.2.2 i) hlt).1
    have hq2 : (τ.resp w0).q2 i = qLL a d := by
      have := hs2_all i; simp only [Plan.s2, hinv, add_zero] at this; exact this
    have hq1 : (τ.resp w0).q1 i = qLL a d := by
      simp only [Plan.q1, hs1_all i, hinv, add_zero]
    refine ⟨hw1_all i, hw2_eq, hq1, hq2, hs1_all i, hs2_all i, ?_, hinv, hsup_all i⟩
    change (τ.resp w0).q1 i + (τ.resp w0).q2 i = sumqLL a d
    rw [hq1, hq2]; exact sumqLL_eq hd0 hd1
