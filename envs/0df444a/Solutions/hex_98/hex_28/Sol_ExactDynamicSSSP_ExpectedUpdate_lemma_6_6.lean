-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.lemma_6_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:34:00.849649+00:00
-- url     : https://prove2.me/submissions/4c8e0733-e53b-4e0e-90aa-20cc7985c83a

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel

namespace ExactDynamicSSSP.ExpectedUpdate.R66

noncomputable section

def bpmf (p : ℝ) (u c : ℕ) : ℝ := (u.choose c : ℝ) * p ^ c * (1 - p) ^ (u - c)

theorem bpmf_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (u c : ℕ) : 0 ≤ bpmf p u c := by
  unfold bpmf
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem bpmf_sum (p : ℝ) (u : ℕ) : ∑ c ∈ Finset.range (u + 1), bpmf p u c = 1 := by
  have h := (add_pow p (1 - p) u).symm
  rw [add_sub_cancel, one_pow] at h
  rw [← h]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold bpmf; ring

theorem bpmf_zero (p : ℝ) (u : ℕ) : bpmf p u 0 = (1 - p) ^ u := by
  simp [bpmf]

theorem bpmf_mean (p : ℝ) (u : ℕ) :
    ∑ c ∈ Finset.range (u + 1), bpmf p u c * c = u * p := by
  rcases u with _ | m
  · simp
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, add_zero]
  have : ∀ c ∈ Finset.range (m + 1), bpmf p (m + 1) (c + 1) * ((c + 1 : ℕ) : ℝ) =
      ((m : ℝ) + 1) * p * bpmf p m c := by
    intro c _
    unfold bpmf
    have h := Nat.add_one_mul_choose_eq m c
    have h' : ((m + 1).choose (c + 1) : ℝ) * ((c : ℝ) + 1) = ((m : ℝ) + 1) * (m.choose c : ℝ) := by
      exact_mod_cast h.symm
    rw [show m + 1 - (c + 1) = m - c by omega]
    push_cast
    calc ((m + 1).choose (c + 1) : ℝ) * p ^ (c + 1) * (1 - p) ^ (m - c) * ((c : ℝ) + 1)
        = (((m + 1).choose (c + 1) : ℝ) * ((c : ℝ) + 1)) * p ^ (c + 1) * (1 - p) ^ (m - c) := by ring
      _ = _ := by rw [h']; ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, bpmf_sum]
  push_cast; ring

theorem bpmf_exp (p t : ℝ) (u : ℕ) :
    ∑ c ∈ Finset.range (u + 1), bpmf p u c * Real.exp (t * c) = (1 - p + p * Real.exp t) ^ u := by
  rw [add_comm (1 - p), add_pow]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold bpmf
  rw [mul_comm t, Real.exp_nat_mul]
  ring

def stepK (p : ℝ) (Φ : ℕ → ℕ → ℝ) (w u : ℕ) : ℝ :=
  if w = 0 then Φ 0 u else ∑ c ∈ Finset.range (u + 1), bpmf p u c * Φ (w - 1 + c) (u - c)

def walkExp (p : ℝ) (Φ : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => Φ
  | k + 1 => stepK p (walkExp p Φ k)

def ind (w _u : ℕ) : ℝ := if w = 0 then 0 else 1

theorem stepK_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {Φ Φ' : ℕ → ℕ → ℝ} {w u : ℕ}
    (h : w ≠ 0 → ∀ c ≤ u, Φ (w - 1 + c) (u - c) ≤ Φ' (w - 1 + c) (u - c))
    (h' : w = 0 → Φ 0 u ≤ Φ' 0 u) : stepK p Φ w u ≤ stepK p Φ' w u := by
  unfold stepK
  split_ifs with hw
  · exact h' hw
  · refine Finset.sum_le_sum fun c hc => ?_
    exact mul_le_mul_of_nonneg_left (h hw c (by simp at hc; omega)) (bpmf_nonneg h0 h1 u c)

theorem walk_super {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (Ψ : ℕ → ℕ → ℕ → ℝ)
    (Inv : ℕ → ℕ → ℕ → Prop)
    (hI0 : ∀ i u, Inv i 0 u → Inv (i + 1) 0 u)
    (hI1 : ∀ i w u c, Inv i w u → w ≠ 0 → c ≤ u → Inv (i + 1) (w - 1 + c) (u - c))
    (hstep : ∀ i w u, Inv i w u → stepK p (Ψ (i + 1)) w u ≤ Ψ i w u)
    (Φ : ℕ → ℕ → ℝ) (k : ℕ) (hfin : ∀ w u, Inv k w u → Φ w u ≤ Ψ k w u) :
    ∀ m i w u, i + m = k → Inv i w u → walkExp p Φ m w u ≤ Ψ i w u := by
  intro m
  induction m with
  | zero =>
    intro i w u hik hI
    simp only [Nat.add_zero] at hik
    subst hik
    exact hfin w u hI
  | succ m ih =>
    intro i w u hik hI
    show stepK p (walkExp p Φ m) w u ≤ Ψ i w u
    refine le_trans (stepK_mono h0 h1 (Φ' := Ψ (i + 1)) ?_ ?_) (hstep i w u hI)
    · intro hw c hc
      exact ih (i + 1) _ _ (by omega) (hI1 i w u c hI hw hc)
    · intro hw
      subst hw
      exact ih (i + 1) _ _ (by omega) (hI0 i u hI)

theorem walk_ind_le_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k w u : ℕ) :
    walkExp p ind k w u ≤ 1 := by
  refine walk_super h0 h1 (fun _ _ _ => 1) (fun _ _ _ => True) (fun _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ => trivial) ?_ ind k ?_ k 0 w u (by omega) trivial
  · intro i w u _
    unfold stepK
    split_ifs
    · exact le_rfl
    · simp [bpmf_sum]
  · intro w u _
    unfold ind; split_ifs <;> norm_num

theorem walk_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (Φ : ℕ → ℕ → ℝ) (hΦ : ∀ w u, 0 ≤ Φ w u) :
    ∀ k w u, 0 ≤ walkExp p Φ k w u := by
  intro k
  induction k with
  | zero => exact hΦ
  | succ k ih =>
    intro w u
    show 0 ≤ stepK p _ w u
    unfold stepK
    split_ifs
    · exact ih _ _
    · exact Finset.sum_nonneg fun c _ => mul_nonneg (bpmf_nonneg h0 h1 u c) (ih _ _)

def gq (h y : ℝ) : ℝ := if y ≤ h then y * (2 * h - y) else h ^ 2

theorem gq_nonneg {h y : ℝ} (hh : 0 ≤ h) (hy : 0 ≤ y) : 0 ≤ gq h y := by
  unfold gq; split_ifs with hyh
  · exact mul_nonneg hy (by linarith)
  · positivity

theorem gq_tangent {h w : ℝ} (hw : w ≤ h) (y : ℝ) :
    gq h y ≤ w * (2 * h - w) + (2 * h - 2 * w) * (y - w) := by
  unfold gq; split_ifs with hyh
  · nlinarith [sq_nonneg (y - w)]
  · nlinarith [sq_nonneg (h - w), mul_nonneg (by linarith : (0:ℝ) ≤ 2 * h - 2 * w)
      (by linarith : (0:ℝ) ≤ y - h)]

theorem gq_drift {p h : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {w : ℕ} (hw : 1 ≤ w) (hwh : (w : ℝ) ≤ h)
    (u : ℕ) :
    ∑ c ∈ Finset.range (u + 1), bpmf p u c * gq h ((w - 1 + c : ℕ) : ℝ) ≤
      gq h w + (2 * h - 2 * w) * (u * p - 1) - (1 - p) ^ u := by
  have hgw : gq h w = (w : ℝ) * (2 * h - w) := by unfold gq; rw [if_pos hwh]
  have hterm : ∀ c ∈ Finset.range (u + 1), bpmf p u c * gq h ((w - 1 + c : ℕ) : ℝ) ≤
      bpmf p u c * (gq h w + (2 * h - 2 * w) * ((c : ℝ) - 1)) -
        (if c = 0 then bpmf p u 0 else 0) := by
    intro c _
    have hb := bpmf_nonneg h0 h1 u c
    have hcast : ((w - 1 + c : ℕ) : ℝ) = (w : ℝ) - 1 + c := by
      rw [Nat.cast_add, Nat.cast_sub hw]; simp
    rw [hcast]
    split_ifs with hc0
    · subst hc0
      have : gq h ((w : ℝ) - 1 + (0 : ℕ)) = gq h w - (2 * h - 2 * w) - 1 := by
        rw [hgw]; unfold gq; rw [if_pos (by push_cast; linarith)]; push_cast; ring
      rw [this]; push_cast; nlinarith
    · have := gq_tangent hwh ((w : ℝ) - 1 + c)
      rw [← hgw] at this
      have : gq h ((w : ℝ) - 1 + c) ≤ gq h w + (2 * h - 2 * w) * ((c : ℝ) - 1) := by
        convert this using 2; ring
      nlinarith
  refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range (u + 1)) 0, if_pos (by simp),
    bpmf_zero]
  have e1 : ∑ c ∈ Finset.range (u + 1), bpmf p u c * (gq h w + (2 * h - 2 * w) * ((c : ℝ) - 1)) =
      gq h w * ∑ c ∈ Finset.range (u + 1), bpmf p u c +
        (2 * h - 2 * w) * (∑ c ∈ Finset.range (u + 1), bpmf p u c * c -
          ∑ c ∈ Finset.range (u + 1), bpmf p u c) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [e1, bpmf_sum, bpmf_mean]; ring

def Gc (h : ℝ) (w : ℕ) : ℝ := 256 * gq h w

def Fc (h η : ℝ) (k i w : ℕ) : ℝ := (w : ℝ) / h + Gc h w * (η / (2 * h) + 1 / (2 * ((k : ℝ) - i)))

def Psic (h η : ℝ) (k i w : ℕ) : ℝ :=
  if w = 0 then 0 else if k ≤ i then 1 else min 1 (Fc h η k i w)

theorem alg_crit (a G η h x : ℝ) (ha : 2 ≤ a) (hGa : G ≤ 2 * a) (hh : 0 < h)
    (hx : x ≤ η) :
    x / h + (η / (2 * h) + 1 / (2 * (a - 1))) * (G - 2) ≤ (η / (2 * h) + 1 / (2 * a)) * G := by
  have h1 : x / h ≤ η / h := div_le_div_of_nonneg_right hx hh.le
  have h2 : 1 / (2 * (a - 1)) * (G - 2) ≤ 1 / (2 * a) * G := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h3 : η / h = η / (2 * h) * 2 := by field_simp
  nlinarith

theorem Psic_le_one (h η : ℝ) (k i w : ℕ) : Psic h η k i w ≤ 1 := by
  unfold Psic; split_ifs
  · norm_num
  · exact le_rfl
  · exact min_le_left _ _

theorem Psic_nonneg {h η : ℝ} (hh : 0 < h) (hη : 0 ≤ η) (k i w : ℕ) : 0 ≤ Psic h η k i w := by
  unfold Psic; split_ifs with h1 h2
  · exact le_rfl
  · norm_num
  · refine le_min (by norm_num) ?_
    unfold Fc Gc
    have : 0 < (k : ℝ) - i := by
      have : (i : ℝ) < k := by exact_mod_cast (not_le.mp h2)
      linarith
    have := gq_nonneg (h := h) (y := (w : ℝ)) hh.le (Nat.cast_nonneg w)
    positivity

theorem Psic_lt {h η : ℝ} {k i w : ℕ} (hw : w ≠ 0) (hki : ¬ k ≤ i) :
    Psic h η k i w = min 1 (Fc h η k i w) := by
  unfold Psic; rw [if_neg hw, if_neg hki]

theorem crit_core (p η h : ℝ) (n k : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (hh : 1 ≤ h)
    (hk : 1 ≤ k) (hhη : h * η ≤ 1 / 256)
    (hmean : ∀ u, u ≤ n - 1 → (u : ℝ) * p ≤ 1 + η)
    (hzero : ∀ u, u ≤ n - 1 → 1 / 64 ≤ (1 - p) ^ u) :
    walkExp p ind k 1 (n - 1) ≤ 1 / h + 256 * η + 256 * h / k := by
  have hh0 : 0 < h := by linarith
  have key := walk_super hp0 hp1 (fun i w _ => Psic h η k i w) (fun _ _ u => u ≤ n - 1)
    (fun _ _ hu => hu) (fun _ _ _ _ hu _ hc => by omega) ?_ ind k ?_ k 0 1 (n - 1) (by omega) le_rfl
  · refine le_trans key ?_
    simp only [Psic, one_ne_zero, if_false]
    rw [if_neg (by omega)]
    refine le_trans (min_le_right _ _) ?_
    unfold Fc Gc gq
    rw [if_pos (by push_cast; linarith)]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [Nat.cast_one, Nat.cast_zero, sub_zero]
    have e : 1 / h + 256 * (1 * (2 * h - 1)) * (η / (2 * h) + 1 / (2 * (k : ℝ))) =
        1 / h + 256 * η - 128 * η / h + 256 * h / k - 128 / k := by
      field_simp; ring
    rw [e]
    have : 0 ≤ 128 * η / h := by positivity
    have : 0 ≤ 128 / (k : ℝ) := by positivity
    linarith
  · intro i w u hu
    by_cases hw : w = 0
    · subst hw; simp [stepK, Psic]
    have hsum_le1 : stepK p (fun w _ => Psic h η k (i + 1) w) w u ≤ 1 := by
      unfold stepK; rw [if_neg hw]
      calc ∑ c ∈ Finset.range (u + 1), bpmf p u c * Psic h η k (i + 1) (w - 1 + c)
          ≤ ∑ c ∈ Finset.range (u + 1), bpmf p u c * 1 :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (Psic_le_one _ _ _ _ _)
              (bpmf_nonneg hp0 hp1 u c)
        _ = 1 := by simp [bpmf_sum]
    show _ ≤ Psic h η k i w
    by_cases hki : k ≤ i
    · have : Psic h η k i w = 1 := by unfold Psic; rw [if_neg hw, if_pos hki]
      rw [this]; exact hsum_le1
    rw [Psic_lt hw hki]
    refine le_min hsum_le1 ?_
    by_cases hF : 1 ≤ Fc h η k i w
    · linarith
    push Not at hF
    have hik : (i : ℝ) < k := by exact_mod_cast (not_le.mp hki)
    have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr hw
    have hGnn : 0 ≤ Gc h w := by unfold Gc; have := gq_nonneg (y := (w:ℝ)) hh0.le (Nat.cast_nonneg w); positivity
    have hθ : 0 ≤ η / (2 * h) + 1 / (2 * ((k : ℝ) - i)) := by
      have : 0 < (k : ℝ) - i := by linarith
      positivity
    have hwh : (w : ℝ) < h := by
      by_contra hc; push Not at hc
      have : 1 ≤ (w : ℝ) / h := by rw [le_div_iff₀ hh0]; linarith
      unfold Fc at hF; nlinarith [mul_nonneg hGnn hθ]
    have hGw : 256 ≤ Gc h w := by
      unfold Gc gq; rw [if_pos hwh.le]
      have : (1 : ℝ) ≤ w := by exact_mod_cast hw1
      nlinarith
    have hFge : Gc h w * (1 / (2 * ((k : ℝ) - i))) ≤ Fc h η k i w := by
      unfold Fc
      have : 0 ≤ (w : ℝ) / h := by positivity
      have : 0 ≤ Gc h w * (η / (2 * h)) := mul_nonneg hGnn (by positivity)
      nlinarith
    have hi1 : i + 1 < k := by
      by_contra hc
      have hk' : (k : ℝ) - i = 1 := by
        have : k = i + 1 := by omega
        subst this; push_cast; ring
      rw [hk'] at hFge; linarith
    have ha2 : (2 : ℝ) ≤ (k : ℝ) - i := by
      have : ((i + 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast hi1
      push_cast at this; linarith
    have hGa : Gc h w ≤ 2 * ((k : ℝ) - i) := by
      by_contra hc; push Not at hc
      have : 1 < Gc h w * (1 / (2 * ((k : ℝ) - i))) := by
        rw [mul_one_div, lt_div_iff₀ (by linarith)]; linarith
      linarith
   
    unfold stepK; rw [if_neg hw]
    have hterm : ∀ c ∈ Finset.range (u + 1),
        bpmf p u c * Psic h η k (i + 1) (w - 1 + c) ≤
          bpmf p u c * (((w - 1 + c : ℕ) : ℝ) / h +
            Gc h (w - 1 + c) * (η / (2 * h) + 1 / (2 * ((k : ℝ) - (i + 1 : ℕ))))) := by
      intro c _
      refine mul_le_mul_of_nonneg_left ?_ (bpmf_nonneg hp0 hp1 u c)
      unfold Psic
      split_ifs with h1 h2
      · have : 0 < (k : ℝ) - (i + 1 : ℕ) := by push_cast; linarith
        have := gq_nonneg (h := h) (y := ((w - 1 + c : ℕ) : ℝ)) hh0.le (Nat.cast_nonneg _)
        unfold Gc; positivity
      · omega
      · exact min_le_right _ _
    refine le_trans (Finset.sum_le_sum hterm) ?_
    set θ' := η / (2 * h) + 1 / (2 * ((k : ℝ) - (i + 1 : ℕ))) with hθ'
    have hsplit : ∑ c ∈ Finset.range (u + 1), bpmf p u c * (((w - 1 + c : ℕ) : ℝ) / h +
        Gc h (w - 1 + c) * θ') =
        (∑ c ∈ Finset.range (u + 1), bpmf p u c * ((w : ℝ) - 1 + c)) / h +
          θ' * (256 * ∑ c ∈ Finset.range (u + 1), bpmf p u c * gq h ((w - 1 + c : ℕ) : ℝ)) := by
      rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold Gc
      have hc : ((w - 1 + c : ℕ) : ℝ) = (w : ℝ) - 1 + c := by
        rw [Nat.cast_add, Nat.cast_sub hw1]; simp
      rw [hc]; ring
    rw [hsplit]
    have hlin : ∑ c ∈ Finset.range (u + 1), bpmf p u c * ((w : ℝ) - 1 + c) = (w : ℝ) - 1 + u * p := by
      have : ∀ c ∈ Finset.range (u + 1), bpmf p u c * ((w : ℝ) - 1 + c) =
          ((w : ℝ) - 1) * bpmf p u c + bpmf p u c * c := fun c _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, bpmf_sum, bpmf_mean]
      ring
    rw [hlin]
    have hdr := gq_drift hp0 hp1 hw1 hwh.le u
    have hmu := hmean u hu
    have hz := hzero u hu
    have hθ'0 : 0 ≤ θ' := by
      have : 0 < (k : ℝ) - (i + 1 : ℕ) := by push_cast; linarith
      positivity
    have hdr2 : 256 * ∑ c ∈ Finset.range (u + 1), bpmf p u c * gq h ((w - 1 + c : ℕ) : ℝ) ≤
        Gc h w - 2 := by
      have : (2 * h - 2 * w) * (u * p - 1) ≤ 2 * h * η := by
        have h2w : 0 ≤ 2 * h - 2 * w := by linarith
        have : (u : ℝ) * p - 1 ≤ η := by linarith
        nlinarith
      unfold Gc; nlinarith
    have hstepb : ((w : ℝ) - 1 + u * p) / h + θ' * (256 * ∑ c ∈ Finset.range (u + 1),
        bpmf p u c * gq h ((w - 1 + c : ℕ) : ℝ)) ≤ ((w : ℝ) - 1 + u * p) / h + θ' * (Gc h w - 2) :=
      by have := mul_le_mul_of_nonneg_left hdr2 hθ'0; linarith
    refine le_trans hstepb ?_
    have halg := alg_crit ((k : ℝ) - i) (Gc h w) η h ((u : ℝ) * p - 1) ha2 hGa hh0 (by linarith)
    have e1 : ((k : ℝ) - (i + 1 : ℕ)) = ((k : ℝ) - i) - 1 := by push_cast; ring
    rw [hθ', e1]
    unfold Fc
    have e2 : ((w : ℝ) - 1 + u * p) / h = (w : ℝ) / h + ((u : ℝ) * p - 1) / h := by ring
    rw [e2]
    linarith
  · intro w u _
    unfold ind Psic
    split_ifs <;> simp_all

theorem one_sub_ge_exp {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) : Real.exp (-(2 * p)) ≤ 1 - p := by
  have he := Real.add_one_le_exp (2 * p)
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith

theorem exp_four_le : Real.exp 4 ≤ 64 := by
  have h := Real.exp_one_lt_d9
  have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  calc Real.exp 1 ^ 4 ≤ 2.7182818286 ^ 4 := pow_le_pow_left₀ h0 h.le 4
    _ ≤ 64 := by norm_num

theorem crit_bound (p η : ℝ) (n k : ℕ) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (hη : 0 ≤ η)
    (hμ : ((n - 1 : ℕ) : ℝ) * p ≤ 1 + η) (hk : 1 ≤ k) :
    walkExp p ind k 1 (n - 1) ≤ 512 * η + 257 / Real.sqrt k := by
  have hp1 : p ≤ 1 := by linarith
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hsk1 : 1 ≤ Real.sqrt k := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have hkk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (Nat.cast_nonneg k)
  have hpos : 0 ≤ 257 / Real.sqrt k := by positivity
  by_cases hηs : 1 / 256 < η
  · have := walk_ind_le_one hp0 hp1 k 1 (n - 1)
    linarith
  push Not at hηs
  have hmean : ∀ u, u ≤ n - 1 → (u : ℝ) * p ≤ 1 + η := by
    intro u hu
    have : (u : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hu
    nlinarith
  have hzero : ∀ u, u ≤ n - 1 → 1 / 64 ≤ (1 - p) ^ u := by
    intro u hu
    have h1 := one_sub_ge_exp hp0 hp
    have h2 : Real.exp (-(2 * p)) ^ u ≤ (1 - p) ^ u := pow_le_pow_left₀ (Real.exp_pos _).le h1 u
    rw [← Real.exp_nat_mul] at h2
    have hu' := hmean u hu
    have h3 : Real.exp (-4) ≤ Real.exp (u * -(2 * p)) := Real.exp_le_exp.mpr (by nlinarith)
    have h4 : 1 / 64 ≤ Real.exp (-4) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) exp_four_le
    linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases hcase : η * Real.sqrt k ≤ 1 / 256
  · have := crit_core p η (Real.sqrt k) n k hp0 hp1 hη hsk1 hk (by linarith) hmean hzero
    have e : 256 * Real.sqrt k / k = 256 / Real.sqrt k := by
      rw [div_eq_div_iff hkpos.ne' hsk.ne', mul_assoc, hkk]
    rw [e] at this
    have e2 : 1 / Real.sqrt k + 256 / Real.sqrt k = 257 / Real.sqrt k := by ring
    nlinarith
  · push Not at hcase
    have hηpos : 0 < η := by
      by_contra hc; push Not at hc
      have : η = 0 := le_antisymm hc hη
      rw [this] at hcase; norm_num at hcase
    set h := 1 / (256 * η) with hh
    have hh1 : 1 ≤ h := by rw [hh, le_div_iff₀ (by positivity)]; linarith
    have hhη : h * η = 1 / 256 := by rw [hh]; field_simp
    have hhk : h ≤ Real.sqrt k := by
      rw [hh, div_le_iff₀ (by positivity)]; nlinarith
    have := crit_core p η h n k hp0 hp1 hη hh1 hk hhη.le hmean hzero
    have e1 : 1 / h = 256 * η := by rw [hh]; field_simp
    have e2 : 256 * h / k ≤ 256 / Real.sqrt k := by
      rw [div_le_div_iff₀ hkpos hsk]
      nlinarith
    have : 256 / Real.sqrt k ≤ 257 / Real.sqrt k := by
      apply div_le_div_of_nonneg_right (by norm_num) hsk.le
    linarith

def Ssum (n i : ℕ) : ℝ := ∑ t ∈ Finset.range i, ((n - 1 - t : ℕ) : ℝ)

theorem exp_core (p lam : ℝ) (n k : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlam : 0 ≤ lam)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    walkExp p ind (k - 1) 1 (n - 1) ≤
      Real.exp (lam - lam * k + p * (Real.exp lam - 1) * Ssum n (k - 1)) := by
  set a := p * (Real.exp lam - 1) with ha
  have ha0 : 0 ≤ a := mul_nonneg hp0 (by have := Real.add_one_le_exp lam; linarith)
  set Kc := - lam * k + a * Ssum n (k - 1) with hKc
  have hS : ∀ i, Ssum n (i + 1) = Ssum n i + ((n - 1 - i : ℕ) : ℝ) := by
    intro i; unfold Ssum; rw [Finset.sum_range_succ]
  have key := walk_super hp0 hp1 (fun i _ u => Real.exp (lam * ((n : ℝ) - u) - a * Ssum n i + Kc))
    (fun i w u => w = 0 ∨ w + u + i ≤ n) (fun _ _ _ => Or.inl rfl)
    (fun i w u c hI hw hc => by
      rcases hI with h | h
      · exact absurd h hw
      · right; omega) ?_ ind (k - 1) ?_ (k - 1) 0 1 (n - 1) (by omega) (Or.inr (by omega))
  · refine le_trans key (le_of_eq ?_)
    simp only [Ssum, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero]
    rw [Nat.cast_sub (by omega : 1 ≤ n), hKc]
    simp only [Ssum]
    congr 1; push_cast; ring
  · intro i w u hI
    have hSi := hS i
    have hnn : (0 : ℝ) ≤ ((n - 1 - i : ℕ) : ℝ) := Nat.cast_nonneg _
    unfold stepK
    split_ifs with hw
    · subst hw
      apply Real.exp_le_exp.mpr
      rw [hSi]; nlinarith
    · have hI' : w + u + i ≤ n := by rcases hI with h | h; exact absurd h hw; exact h
      have hcast : ∀ c ∈ Finset.range (u + 1), bpmf p u c *
          Real.exp (lam * ((n : ℝ) - ((u - c : ℕ) : ℝ)) - a * Ssum n (i + 1) + Kc) =
          Real.exp (lam * ((n : ℝ) - u) - a * Ssum n (i + 1) + Kc) *
            (bpmf p u c * Real.exp (lam * c)) := by
        intro c hc
        have hc' : c ≤ u := by simp at hc; omega
        rw [Nat.cast_sub hc', mul_left_comm, ← Real.exp_add]
        congr 2; ring
      rw [Finset.sum_congr rfl hcast, ← Finset.mul_sum, bpmf_exp]
      have hb : (1 - p + p * Real.exp lam) ^ u ≤ Real.exp (u * a) := by
        rw [Real.exp_nat_mul]
        apply pow_le_pow_left₀
        · have := Real.exp_pos lam; nlinarith
        · have := Real.add_one_le_exp a; rw [ha] at this ⊢; linarith
      calc Real.exp (lam * ((n : ℝ) - u) - a * Ssum n (i + 1) + Kc) * (1 - p + p * Real.exp lam) ^ u
          ≤ Real.exp (lam * ((n : ℝ) - u) - a * Ssum n (i + 1) + Kc) * Real.exp (u * a) :=
            mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
        _ = Real.exp (lam * ((n : ℝ) - u) - a * Ssum n (i + 1) + Kc + u * a) := by
            rw [← Real.exp_add]
        _ ≤ Real.exp (lam * ((n : ℝ) - u) - a * Ssum n i + Kc) := by
            apply Real.exp_le_exp.mpr
            rw [hSi]
            have : (u : ℝ) ≤ ((n - 1 - i : ℕ) : ℝ) := by exact_mod_cast (by omega : u ≤ n - 1 - i)
            nlinarith
  · intro w u hI
    unfold ind
    split_ifs with hw
    · exact (Real.exp_pos _).le
    · have hI' : w + u + (k - 1) ≤ n := by rcases hI with h | h; exact absurd h hw; exact h
      have : (k : ℝ) ≤ (n : ℝ) - u := by
        have : u + k ≤ n := by omega
        have : ((u + k : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this; linarith
      rw [hKc, show lam * ((n : ℝ) - u) - a * Ssum n (k - 1) + (-lam * k + a * Ssum n (k - 1)) =
        lam * ((n : ℝ) - u - k) by ring]
      exact Real.one_le_exp (by nlinarith)

end

end ExactDynamicSSSP.ExpectedUpdate.R66

namespace ExactDynamicSSSP.ExpectedUpdate.R66

open ExactDynamicSSSP.ExpectedUpdate

noncomputable section

section ED

variable {α : Type*} [DecidableEq α]

def wt (p : ℝ) (B S : Finset α) : ℝ := p ^ S.card * (1 - p) ^ (B.card - S.card)

def ED (p : ℝ) (B : Finset α) (f : Finset α → ℝ) : ℝ := ∑ S ∈ B.powerset, wt p B S * f S

theorem wt_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (B S : Finset α) : 0 ≤ wt p B S := by
  unfold wt; have : 0 ≤ 1 - p := by linarith
  positivity

theorem sum_powerset_card_fn (B : Finset α) (F : ℕ → ℝ) :
    ∑ S ∈ B.powerset, F S.card = ∑ m ∈ Finset.range (B.card + 1), (B.card.choose m : ℝ) * F m := by
  rw [Finset.sum_powerset_apply_card]
  simp [nsmul_eq_mul]

theorem wt_sum (p : ℝ) (B : Finset α) : ∑ S ∈ B.powerset, wt p B S = 1 := by
  have := sum_powerset_card_fn B (fun m => p ^ m * (1 - p) ^ (B.card - m))
  unfold wt
  rw [this]
  refine Eq.trans ?_ (bpmf_sum p B.card)
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold bpmf; ring

theorem ED_const (p : ℝ) (B : Finset α) (c : ℝ) : ED p B (fun _ => c) = c := by
  unfold ED; rw [← Finset.sum_mul, wt_sum, one_mul]

theorem ED_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (B : Finset α) {f g : Finset α → ℝ}
    (h : ∀ S ⊆ B, f S ≤ g S) : ED p B f ≤ ED p B g := by
  unfold ED
  refine Finset.sum_le_sum fun S hS => ?_
  exact mul_le_mul_of_nonneg_left (h S (Finset.mem_powerset.mp hS)) (wt_nonneg h0 h1 B S)

theorem ED_prod (p : ℝ) {B X : Finset α} (hX : X ⊆ B) (f : Finset α → ℝ) :
    ED p B f = ∑ Y ∈ X.powerset, ∑ T ∈ (B \ X).powerset,
      wt p X Y * wt p (B \ X) T * f (Y ∪ T) := by
  unfold ED
  rw [← Finset.sum_product' (f := fun Y T => wt p X Y * wt p (B \ X) T * f (Y ∪ T))]
  refine Finset.sum_nbij' (fun S => (S ∩ X, S \ X)) (fun YT => YT.1 ∪ YT.2) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_product, Finset.mem_powerset] at hS ⊢
    exact ⟨Finset.inter_subset_right, Finset.sdiff_subset_sdiff hS le_rfl⟩
  · intro YT hYT
    simp only [Finset.mem_product, Finset.mem_powerset] at hYT ⊢
    exact Finset.union_subset (hYT.1.trans hX) (hYT.2.trans Finset.sdiff_subset)
  · intro S _
    ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  · intro YT hYT
    simp only [Finset.mem_product, Finset.mem_powerset] at hYT
    obtain ⟨Y, T⟩ := YT
    have h1 : ∀ a ∈ Y, a ∈ X := fun a ha => hYT.1 ha
    have h2 : ∀ a ∈ T, a ∉ X := fun a ha => (Finset.mem_sdiff.mp (hYT.2 ha)).2
    have e1 : (Y ∪ T) ∩ X = Y := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact h
        · exact absurd hx (h2 a h)
      · intro h; exact ⟨Or.inl h, h1 a h⟩
    have e2 : (Y ∪ T) \ X = T := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd (h1 a h) hx
        · exact h
      · intro h; exact ⟨Or.inr h, h2 a h⟩
    show ((Y ∪ T) ∩ X, (Y ∪ T) \ X) = (Y, T)
    rw [e1, e2]
  · intro S hS
    simp only [Finset.mem_powerset] at hS
    have hU : S ∩ X ∪ S \ X = S := by
      ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    simp only
    rw [hU]
    congr 1
    unfold wt
    have c1 := Finset.card_inter_add_card_sdiff S X
    have c2 := Finset.card_sdiff_add_card_eq_card hX
    have c3 : (S ∩ X).card ≤ X.card := Finset.card_le_card Finset.inter_subset_right
    have c4 : (S \ X).card ≤ (B \ X).card := Finset.card_le_card (Finset.sdiff_subset_sdiff hS le_rfl)
    rw [show B.card - S.card = (X.card - (S ∩ X).card) + ((B \ X).card - (S \ X).card) by omega,
      ← c1, pow_add, pow_add]
    ring

theorem ED_split (p : ℝ) {B X : Finset α} (hX : X ⊆ B) (f : Finset α → ℝ) :
    ED p B f = ∑ Y ∈ X.powerset, wt p X Y * ED p B (fun S => f (Y ∪ (S \ X))) := by
  rw [ED_prod p hX f]
  refine Finset.sum_congr rfl fun Y hY => ?_
  rw [ED_prod p hX]
  have hY' : Y ⊆ X := Finset.mem_powerset.mp hY
  have e : ∀ Y' ∈ X.powerset, ∑ T ∈ (B \ X).powerset,
      wt p X Y' * wt p (B \ X) T * f (Y ∪ ((Y' ∪ T) \ X)) =
      wt p X Y' * ∑ T ∈ (B \ X).powerset, wt p (B \ X) T * f (Y ∪ T) := by
    intro Y' hY''
    have hY'' := Finset.mem_powerset.mp hY''
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT' := Finset.mem_powerset.mp hT
    have : (Y' ∪ T) \ X = T := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd (hY'' h) hx
        · exact h
      · intro h; exact ⟨Or.inr h, (Finset.mem_sdiff.mp (hT' h)).2⟩
    rw [this]; ring
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul, wt_sum, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => by ring

end ED

variable {n : ℕ}

def expStep (S : Finset (Fin n × Fin n)) (st : Finset (Fin n) × Finset (Fin n)) :
    Finset (Fin n) × Finset (Fin n) :=
  if h : st.1.Nonempty then
    (st.1.erase (st.1.min' h) ∪ st.2.filter (fun u => (st.1.min' h, u) ∈ S),
     st.2.filter (fun u => (st.1.min' h, u) ∉ S))
  else st

def explore (S : Finset (Fin n × Fin n)) : ℕ → Finset (Fin n) × Finset (Fin n) →
    Finset (Fin n) × Finset (Fin n)
  | 0, st => st
  | k + 1, st => explore S k (expStep S st)

theorem expStep_congr {S S' : Finset (Fin n × Fin n)} {st : Finset (Fin n) × Finset (Fin n)}
    (h : ∀ x ∈ st.1, ∀ y, (x, y) ∈ S ↔ (x, y) ∈ S') : expStep S st = expStep S' st := by
  unfold expStep
  split_ifs with hne
  · have hv := h _ (st.1.min'_mem hne)
    rw [Finset.filter_congr (fun u _ => hv u), Finset.filter_congr (fun u _ => not_congr (hv u))]
  · rfl

theorem expStep_sub (S : Finset (Fin n × Fin n)) (st : Finset (Fin n) × Finset (Fin n)) :
    (expStep S st).1 ∪ (expStep S st).2 ⊆ st.1 ∪ st.2 := by
  unfold expStep
  split_ifs with hne
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter] at hx ⊢
    tauto
  · exact le_rfl

theorem explore_congr : ∀ (k : ℕ) (st : Finset (Fin n) × Finset (Fin n)) (S S' : Finset (Fin n × Fin n)),
    (∀ x ∈ st.1 ∪ st.2, ∀ y, (x, y) ∈ S ↔ (x, y) ∈ S') → explore S k st = explore S' k st := by
  intro k
  induction k with
  | zero => intro st S S' _; rfl
  | succ k ih =>
    intro st S S' h
    show explore S k (expStep S st) = explore S' k (expStep S' st)
    have he : expStep S st = expStep S' st :=
      expStep_congr fun x hx y => h x (Finset.mem_union_left _ hx) y
    rw [he]
    exact ih _ S S' fun x hx y => h x (expStep_sub S' st hx) y

theorem lemmaB (p : ℝ) (Φ : ℕ → ℕ → ℝ) : ∀ (k : ℕ) (st : Finset (Fin n) × Finset (Fin n)),
    Disjoint st.1 st.2 →
    ED p (offDiagPairs n) (fun S => Φ (explore S k st).1.card (explore S k st).2.card) =
      walkExp p Φ k st.1.card st.2.card := by
  intro k
  induction k with
  | zero =>
    intro st _
    exact ED_const p (offDiagPairs n) (Φ st.1.card st.2.card)
  | succ k ih =>
    intro st hdis
    obtain ⟨A, U⟩ := st
    simp only at hdis ⊢
    show ED p (offDiagPairs n) (fun S => Φ (explore S k (expStep S (A, U))).1.card
      (explore S k (expStep S (A, U))).2.card) = stepK p (walkExp p Φ k) A.card U.card
    by_cases hA : A.Nonempty
    · set v := A.min' hA with hv
      have hvA : v ∈ A := A.min'_mem hA
      have hvU : v ∉ U := Finset.disjoint_left.mp hdis hvA
      set X : Finset (Fin n × Fin n) := ({v} : Finset (Fin n)) ×ˢ U with hXdef
      have hX : X ⊆ offDiagPairs n := by
        intro e he
        simp only [hXdef, Finset.mem_product, Finset.mem_singleton] at he
        simp only [offDiagPairs, Finset.mem_offDiag, Finset.mem_univ, true_and]
        intro heq; rw [he.1] at heq; exact hvU (heq ▸ he.2)
      rw [ED_split p hX]
     
      let stY : Finset (Fin n × Fin n) → Finset (Fin n) × Finset (Fin n) := fun Y =>
        (A.erase v ∪ U.filter (fun u => (v, u) ∈ Y), U.filter (fun u => (v, u) ∉ Y))
      have hstep : ∀ Y ⊆ X, ∀ S : Finset (Fin n × Fin n),
          explore (Y ∪ (S \ X)) k (expStep (Y ∪ (S \ X)) (A, U)) = explore S k (stY Y) := by
        intro Y hY S
        have h1 : expStep (Y ∪ (S \ X)) (A, U) = stY Y := by
          unfold expStep
          rw [dif_pos hA]
          have hm : ∀ u ∈ U, ((v, u) ∈ Y ∪ (S \ X) ↔ (v, u) ∈ Y) := by
            intro u hu
            have : (v, u) ∈ X := by simp [hXdef, hu]
            simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
          simp only [stY]
          rw [Finset.filter_congr hm, Finset.filter_congr (fun u hu => not_congr (hm u hu))]
        rw [h1]
        apply explore_congr
        intro x hx y
        have hxv : x ≠ v := by
          intro hxv; subst hxv
          simp only [stY, Finset.mem_union, Finset.mem_erase, Finset.mem_filter] at hx
          rcases hx with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩
          · exact h rfl
          · exact hvU h
          · exact hvU h
        have hnX : (x, y) ∉ X := by simp [hXdef, Ne.symm hxv]
        have hnY : (x, y) ∉ Y := fun h => hnX (hY h)
        simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      have hcard : ∀ Y ⊆ X, (U.filter (fun u => (v, u) ∈ Y)).card = Y.card := by
        intro Y hY
        have : Y = ({v} : Finset (Fin n)) ×ˢ U.filter (fun u => (v, u) ∈ Y) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_filter]
          constructor
          · intro h
            have := hY h
            simp only [hXdef, Finset.mem_product, Finset.mem_singleton] at this
            obtain ⟨rfl, hb⟩ := this
            exact ⟨rfl, hb, h⟩
          · rintro ⟨rfl, _, h⟩; exact h
        conv_rhs => rw [this]
        rw [Finset.card_product, Finset.card_singleton, one_mul]
      have hterm : ∀ Y ∈ X.powerset, wt p X Y * ED p (offDiagPairs n) (fun S =>
          Φ (explore (Y ∪ (S \ X)) k (expStep (Y ∪ (S \ X)) (A, U))).1.card
            (explore (Y ∪ (S \ X)) k (expStep (Y ∪ (S \ X)) (A, U))).2.card) =
          (fun m => p ^ m * (1 - p) ^ (X.card - m) *
            walkExp p Φ k (A.card - 1 + m) (U.card - m)) Y.card := by
        intro Y hY
        have hY' := Finset.mem_powerset.mp hY
        simp only [hstep Y hY']
        have hdisY : Disjoint (stY Y).1 (stY Y).2 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [stY, Finset.mem_union, Finset.mem_erase, Finset.mem_filter] at hx1 hx2
          rcases hx1 with ⟨_, h⟩ | ⟨_, h⟩
          · exact Finset.disjoint_left.mp hdis h hx2.1
          · exact hx2.2 h
        rw [ih (stY Y) hdisY]
        have hc1 : (stY Y).1.card = A.card - 1 + Y.card := by
          simp only [stY]
          rw [Finset.card_union_of_disjoint, Finset.card_erase_of_mem hvA, hcard Y hY']
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact Finset.disjoint_left.mp hdis (Finset.mem_of_mem_erase hx1)
            (Finset.mem_filter.mp hx2).1
        have hc2 : (stY Y).2.card = U.card - Y.card := by
          simp only [stY]
          have := Finset.card_filter_add_card_filter_not (s := U) (fun u => (v, u) ∈ Y)
          rw [hcard Y hY'] at this
          omega
        rw [hc1, hc2]
        unfold wt; ring
      rw [Finset.sum_congr rfl hterm, sum_powerset_card_fn X (fun m => p ^ m * (1 - p) ^ (X.card - m) *
            walkExp p Φ k (A.card - 1 + m) (U.card - m))]
      have hXc : X.card = U.card := by
        rw [hXdef, Finset.card_product, Finset.card_singleton, one_mul]
      unfold stepK
      rw [if_neg (Finset.card_ne_zero.mpr hA), hXc]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold bpmf; ring
    · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      have hs : ∀ S : Finset (Fin n × Fin n), expStep S (A, U) = (A, U) := by
        intro S; unfold expStep; rw [dif_neg hA]
      simp only [hs]
      rw [ih (A, U) hdis]
      unfold stepK
      rw [hA0, Finset.card_empty, if_pos rfl]

def samp (S : Finset (Fin n × Fin n)) : Sample n := (S, fun _ => 0)

def Rc (s : Fin n) (S : Finset (Fin n × Fin n)) : ℕ := reachCount s (samp S)

theorem adj_iff (g : Sample n) (x y : Fin n) : g.graph.Adj x y ↔ (x, y) ∈ g.1 ∧ x ≠ y := by
  unfold WDigraph.Adj Sample.graph
  simp only
  split_ifs with h
  · exact iff_of_true rfl h
  · simp only [h, iff_false]; exact Bool.false_ne_true

theorem reach_eq (g : Sample n) (a b : Fin n) : g.graph.Reach a b ↔ (samp g.1).graph.Reach a b := by
  have : g.graph.Adj = (samp g.1).graph.Adj := by
    funext x y
    apply propext
    rw [adj_iff, adj_iff]; rfl
  unfold WDigraph.Reach WDigraph.IsWalkFrom WDigraph.IsWalk
  rw [this]

theorem reachCount_eq (s : Fin n) (g : Sample n) : reachCount s g = Rc s g.1 := by
  unfold Rc reachCount
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact reach_eq g s x

def ExInv (s : Fin n) (S : Finset (Fin n × Fin n)) (st : Finset (Fin n) × Finset (Fin n)) (i : ℕ) :
    Prop :=
  Disjoint st.1 st.2 ∧ s ∉ st.2 ∧ (∀ x, x ∉ st.1 → x ∉ st.2 → ∀ y, (x, y) ∈ S → y ∉ st.2) ∧
    n ≤ (st.1 ∪ st.2).card + i

theorem exInv_step (s : Fin n) (S : Finset (Fin n × Fin n)) (st : Finset (Fin n) × Finset (Fin n))
    (i : ℕ) (h : ExInv s S st i) : ExInv s S (expStep S st) (i + 1) := by
  obtain ⟨A, U⟩ := st
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  unfold expStep
  split_ifs with hA
  · simp only
    set v := A.min' hA
    have hvA : v ∈ A := A.min'_mem hA
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter] at hx1 hx2
      rcases hx1 with ⟨_, h⟩ | ⟨_, h⟩
      · exact Finset.disjoint_left.mp h1 h hx2.1
      · exact hx2.2 h
    · intro hs; exact h2 (Finset.mem_filter.mp hs).1
    · intro x hx1 hx2 y hxy hy
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, not_or, not_and,
        not_not] at hx1 hx2 hy
      by_cases hxv : x = v
      · subst hxv
        exact hy.2 hxy
      · have hxA : x ∉ A := fun h => hx1.1 hxv h
        have hxU : x ∉ U := by
          intro hxU
          exact hx1.2 hxU (hx2 hxU)
        exact h3 x hxA hxU y hxy hy.1
    · have hsub : (A ∪ U).erase v ⊆ A.erase v ∪ U.filter (fun u => (v, u) ∈ S) ∪
          U.filter (fun u => (v, u) ∉ S) := by
        intro x hx
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter] at hx ⊢
        tauto
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hvA)] at this
      dsimp only
      omega
  · exact ⟨h1, h2, h3, by dsimp only; omega⟩

theorem exInv_explore (s : Fin n) (S : Finset (Fin n × Fin n)) : ∀ (m : ℕ)
    (st : Finset (Fin n) × Finset (Fin n)) (i : ℕ), ExInv s S st i →
    ExInv s S (explore S m st) (i + m) := by
  intro m
  induction m with
  | zero => intro st i h; exact h
  | succ m ih =>
    intro st i h
    have := ih _ _ (exInv_step s S st i h)
    rw [show i + (m + 1) = i + 1 + m by omega]
    exact this

def initSt (s : Fin n) : Finset (Fin n) × Finset (Fin n) := ({s}, Finset.univ.erase s)

theorem exInv_init (s : Fin n) (S : Finset (Fin n × Fin n)) : ExInv s S (initSt s) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [initSt]
  · simp [initSt]
  · intro x hx1 hx2
    simp only [initSt, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true] at hx1 hx2
    exact absurd hx1 (not_not.mpr (by_contra fun h => hx2 h) )
  · have : ({s} : Finset (Fin n)) ∪ Finset.univ.erase s = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ,
        and_true, iff_true]; tauto
    simp only [initSt, this, Finset.card_univ, Fintype.card_fin]; omega

theorem walk_closed (S : Finset (Fin n × Fin n)) (U : Finset (Fin n))
    (hcl : ∀ x, x ∉ U → ∀ y, (x, y) ∈ S → y ∉ U) :
    ∀ (l : List (Fin n)) (a : Fin n), a ∉ U →
      (a :: l).IsChain (fun x y => (samp S).graph.Adj x y) → ∀ y ∈ a :: l, y ∉ U := by
  intro l
  induction l with
  | nil => intro a ha _ y hy; simp at hy; rw [hy]; exact ha
  | cons b l ih =>
    intro a ha hch y hy
    rw [List.isChain_cons_cons] at hch
    have hab := (adj_iff (samp S) a b).mp hch.1
    have hb : b ∉ U := hcl a ha b hab.1
    rcases List.mem_cons.mp hy with h | h
    · rw [h]; exact ha
    · exact ih b hb hch.2 y h

theorem alive_of_reach (s : Fin n) (S : Finset (Fin n × Fin n)) (k : ℕ) (hk : 1 ≤ k)
    (hR : k ≤ Rc s S) : (explore S (k - 1) (initSt s)).1.Nonempty := by
  by_contra hne
  have hA : (explore S (k - 1) (initSt s)).1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
  obtain ⟨_, h2, h3, h4⟩ := exInv_explore s S (k - 1) (initSt s) 0 (exInv_init s S)
  set A := (explore S (k - 1) (initSt s)).1
  set U := (explore S (k - 1) (initSt s)).2
  have hcl : ∀ x, x ∉ U → ∀ y, (x, y) ∈ S → y ∉ U := by
    intro x hx y hxy
    exact h3 x (by rw [hA]; simp) hx y hxy
  unfold Rc reachCount at hR
  refine absurd hR (not_le.mpr (lt_of_le_of_lt (Finset.card_le_card (?_ : _ ⊆ Finset.univ \ U)) ?_))
  · classical
    intro x hx
    obtain ⟨l, ⟨hne, hch⟩, hhead, hlast⟩ := (Finset.mem_filter.mp hx).2
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    cases l with
    | nil => exact absurd rfl hne
    | cons a l =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      apply walk_closed S U hcl l a (hhead ▸ h2) hch
      exact List.mem_of_getLast? hlast
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    rw [hA, Finset.empty_union] at h4
    omega

theorem reach_tail (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (s : Fin n) (k : ℕ) (hk : 1 ≤ k) :
    ED p (offDiagPairs n) (fun S => if k ≤ Rc s S then 1 else 0) ≤
      walkExp p ind (k - 1) 1 (n - 1) := by
  have hst : (initSt s).1.card = 1 ∧ (initSt s).2.card = n - 1 := by
    simp [initSt, Finset.card_erase_of_mem]
  have hB := lemmaB p ind (k - 1) (initSt s) (by simp [initSt])
  rw [hst.1, hst.2] at hB
  rw [← hB]
  refine ED_mono h0 h1 _ fun S _ => ?_
  split_ifs with hR
  · unfold ind
    rw [if_neg (Finset.card_ne_zero.mpr (alive_of_reach s S k hk hR))]
  · unfold ind; split_ifs <;> norm_num

end

end ExactDynamicSSSP.ExpectedUpdate.R66

namespace ExactDynamicSSSP.ExpectedUpdate.R66

open ExactDynamicSSSP.ExpectedUpdate MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

section avg

variable {α : Type*} [DecidableEq α]

def csum (B : Finset α) (F : Finset α → ℝ) (k : ℕ) : ℝ := ∑ S ∈ B.powersetCard k, F S

def avg (B : Finset α) (F : Finset α → ℝ) (k : ℕ) : ℝ := csum B F k / (B.card.choose k : ℝ)

theorem ED_card (p : ℝ) (B : Finset α) (F : Finset α → ℝ) :
    ED p B F = ∑ k ∈ Finset.range (B.card + 1), p ^ k * (1 - p) ^ (B.card - k) * csum B F k := by
  unfold ED csum
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (B.card + 1))
    (fun S hS => by
      rw [Finset.mem_range, Nat.lt_succ_iff]; exact Finset.card_le_card (Finset.mem_powerset.mp hS))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.powersetCard_eq_filter]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mem_filter] at hS
  unfold wt; rw [hS.2]

theorem double_count (B : Finset α) (F : Finset α → ℝ) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (k : ℕ) : ((B.card - k : ℕ) : ℝ) * csum B F k ≤ ((k + 1 : ℕ) : ℝ) * csum B F (k + 1) := by
  unfold csum
  have hL : ((B.card - k : ℕ) : ℝ) * ∑ S ∈ B.powersetCard k, F S =
      ∑ S ∈ B.powersetCard k, ∑ _e ∈ B \ S, F S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.sum_const, Finset.card_sdiff_of_subset hS.1, hS.2, nsmul_eq_mul]
  have hR : ((k + 1 : ℕ) : ℝ) * ∑ T ∈ B.powersetCard (k + 1), F T =
      ∑ T ∈ B.powersetCard (k + 1), ∑ _e ∈ T, F T := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mem_powersetCard] at hT
    rw [Finset.sum_const, hT.2, nsmul_eq_mul]
  rw [hL, hR]
  calc ∑ S ∈ B.powersetCard k, ∑ _e ∈ B \ S, F S
      ≤ ∑ S ∈ B.powersetCard k, ∑ e ∈ B \ S, F (insert e S) :=
        Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun e _ =>
          hmono _ _ (Finset.subset_insert e S)
    _ = ∑ T ∈ B.powersetCard (k + 1), ∑ _e ∈ T, F T := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij' (fun x => ⟨insert x.2 x.1, x.2⟩) (fun x => ⟨x.1.erase x.2, x.2⟩)
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨S, e⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powersetCard,
            Finset.mem_sdiff] at h ⊢
          refine ⟨⟨Finset.insert_subset h.2.1 h.1.1, ?_⟩, Finset.mem_insert_self e S⟩
          rw [Finset.card_insert_of_notMem h.2.2, h.1.2]
        · rintro ⟨T, e⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powersetCard,
            Finset.mem_sdiff] at h ⊢
          refine ⟨⟨(Finset.erase_subset e T).trans h.1.1, ?_⟩, h.1.1 h.2,
            Finset.notMem_erase e T⟩
          rw [Finset.card_erase_of_mem h.2, h.1.2]; rfl
        · rintro ⟨S, e⟩ h
          simp only [Finset.mem_sigma, Finset.mem_sdiff] at h
          simp only [Finset.erase_insert h.2.2]
        · rintro ⟨T, e⟩ h
          simp only [Finset.mem_sigma] at h
          simp only [Finset.insert_erase h.2]
        · rintro ⟨S, e⟩ _
          rfl

theorem avg_succ (B : Finset α) (F : Finset α → ℝ) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (k : ℕ) (hk : k < B.card) : avg B F k ≤ avg B F (k + 1) := by
  unfold avg
  have hC0 : (0 : ℝ) < (B.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk.le
  have hC1 : (0 : ℝ) < (B.card.choose (k + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hch : (B.card.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      (B.card.choose k : ℝ) * ((B.card - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq B.card k
  have hdc := double_count B F hmono k
  push_cast at hdc
  rw [div_le_div_iff₀ hC0 hC1]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine le_of_mul_le_mul_right ?_ hk1
  have e1 : csum B F k * (B.card.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      (B.card.choose k : ℝ) * (((B.card - k : ℕ) : ℝ) * csum B F k) := by
    rw [mul_assoc, hch]; ring
  rw [e1]
  have := mul_le_mul_of_nonneg_left hdc hC0.le
  nlinarith

theorem avg_mono (B : Finset α) (F : Finset α → ℝ) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ B.card) : avg B F j ≤ avg B F k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (avg_succ B F hmono k (by omega))

theorem avg_nonneg (B : Finset α) (F : Finset α → ℝ) (hnn : ∀ S, 0 ≤ F S) (k : ℕ) :
    0 ≤ avg B F k := by
  unfold avg csum
  exact div_nonneg (Finset.sum_nonneg fun S _ => hnn S) (Nat.cast_nonneg _)

theorem ED_ge {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (B : Finset α) (F : Finset α → ℝ)
    (hmono : ∀ S T, S ⊆ T → F S ≤ F T) (hnn : ∀ S, 0 ≤ F S) (j : ℕ) (hj : j ≤ B.card) :
    (∑ k ∈ (Finset.range (B.card + 1)).filter (fun k => j ≤ k), bpmf p B.card k) * avg B F j ≤
      ED p B F := by
  rw [ED_card]
  have e : ∀ k ∈ Finset.range (B.card + 1), p ^ k * (1 - p) ^ (B.card - k) * csum B F k =
      bpmf p B.card k * avg B F k := by
    intro k hk
    have hk' : k ≤ B.card := by simp at hk; omega
    have hC0 : (B.card.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk').ne'
    unfold bpmf avg; field_simp
  rw [Finset.sum_congr rfl e, Finset.sum_mul]
  calc ∑ k ∈ (Finset.range (B.card + 1)).filter (fun k => j ≤ k), bpmf p B.card k * avg B F j
      ≤ ∑ k ∈ (Finset.range (B.card + 1)).filter (fun k => j ≤ k), bpmf p B.card k * avg B F k := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        exact mul_le_mul_of_nonneg_left (avg_mono B F hmono j k hk.2 (by omega))
          (bpmf_nonneg h0 h1 _ _)
    _ ≤ ∑ k ∈ Finset.range (B.card + 1), bpmf p B.card k * avg B F k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
          mul_nonneg (bpmf_nonneg h0 h1 _ _) (avg_nonneg B F hnn k)

end avg

theorem exp_neg_four_fifths : Real.exp (-(4 / 5)) ≤ 1 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 4 / 5) (by norm_num)
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith)

theorem bin_tail (N j : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (hj : 1 ≤ j)
    (hm : (N : ℝ) * p = j + 4 * Real.sqrt j) :
    1 / 2 ≤ ∑ k ∈ (Finset.range (N + 1)).filter (fun k => j ≤ k), bpmf p N k := by
  have htot := bpmf_sum p N
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun k => j ≤ k)] at htot
  set d := 4 * Real.sqrt j with hd
  set m := (N : ℝ) * p with hmdef
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hsj : 1 ≤ Real.sqrt j := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hj1
  have hsjj : Real.sqrt j * Real.sqrt j = j := Real.mul_self_sqrt (by linarith)
  have hd0 : 0 < d := by positivity
  have hmpos : 0 < m := by rw [hm]; positivity
  set lam := d / (2 * m) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 := by
    rw [hlam, div_le_one (by positivity)]; rw [hm]; nlinarith
  have hlow : ∑ k ∈ (Finset.range (N + 1)).filter (fun k => ¬ j ≤ k), bpmf p N k ≤
      Real.exp (lam * j) * (1 - p + p * Real.exp (-lam)) ^ N := by
    rw [← bpmf_exp, Finset.mul_sum]
    calc ∑ k ∈ (Finset.range (N + 1)).filter (fun k => ¬ j ≤ k), bpmf p N k
        ≤ ∑ k ∈ (Finset.range (N + 1)).filter (fun k => ¬ j ≤ k),
            Real.exp (lam * j) * (bpmf p N k * Real.exp (-lam * k)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_filter] at hk
          have hkj : (k : ℝ) ≤ j := by exact_mod_cast (not_le.mp hk.2).le
          have : 1 ≤ Real.exp (lam * j) * Real.exp (-lam * k) := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
          have hb := bpmf_nonneg h0 h1 N k
          nlinarith
      _ ≤ ∑ k ∈ Finset.range (N + 1), Real.exp (lam * j) * (bpmf p N k * Real.exp (-lam * k)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
            mul_nonneg (Real.exp_pos _).le (mul_nonneg (bpmf_nonneg h0 h1 _ _) (Real.exp_pos _).le)
  have hq : (1 - p + p * Real.exp (-lam)) ^ N ≤ Real.exp (m * (-lam + lam ^ 2)) := by
    have hb := Real.abs_exp_sub_one_sub_id_le (x := -lam) (by rw [abs_neg, abs_of_nonneg hlam0]; exact hlam1)
    have hb' : Real.exp (-lam) - 1 ≤ -lam + lam ^ 2 := by
      have := (abs_le.mp hb).2; nlinarith
    calc (1 - p + p * Real.exp (-lam)) ^ N ≤ Real.exp (p * (Real.exp (-lam) - 1)) ^ N := by
          apply pow_le_pow_left₀
          · have := Real.exp_pos (-lam); nlinarith
          · have := Real.add_one_le_exp (p * (Real.exp (-lam) - 1)); linarith
      _ = Real.exp (m * (Real.exp (-lam) - 1)) := by
          rw [← Real.exp_nat_mul, hmdef]; ring_nf
      _ ≤ Real.exp (m * (-lam + lam ^ 2)) := Real.exp_le_exp.mpr (by nlinarith)
  have hexp : lam * j + m * (-lam + lam ^ 2) ≤ -(4 / 5) := by
    have hmj : m = j + d := hm
    have e : lam * j + m * (-lam + lam ^ 2) = -(d ^ 2 / (4 * m)) := by
      rw [hlam, hmj]; field_simp; ring
    rw [e, neg_le_neg_iff, le_div_iff₀ (by positivity), hmj, hd]
    nlinarith
  have : ∑ k ∈ (Finset.range (N + 1)).filter (fun k => ¬ j ≤ k), bpmf p N k ≤ 1 / 2 := by
    calc _ ≤ Real.exp (lam * j) * (1 - p + p * Real.exp (-lam)) ^ N := hlow
      _ ≤ Real.exp (lam * j) * Real.exp (m * (-lam + lam ^ 2)) :=
          mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
      _ = Real.exp (lam * j + m * (-lam + lam ^ 2)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(4 / 5)) := Real.exp_le_exp.mpr hexp
      _ ≤ 1 / 2 := exp_neg_four_fifths
  linarith

instance r66_unifIco_finite (C : ℝ) : IsFiniteMeasure (unifIco C) := by
  unfold unifIco; infer_instance

theorem unifIco_univ {C : ℝ} (hC : 0 < C) : unifIco C Set.univ = 1 := by
  unfold unifIco
  rw [cond_apply measurableSet_Ico, Set.inter_univ]
  refine ENNReal.inv_mul_cancel ?_ ?_
  · rw [Real.volume_Ico]; simp [hC]
  · rw [Real.volume_Ico]; simp

theorem card_offDiag (n : ℕ) : (offDiagPairs n).card = numPairs n := by
  unfold offDiagPairs numPairs
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]

theorem arcSets_eq' (n j : ℕ) :
    arcSetsOfSize n j = ↑((offDiagPairs n).powersetCard j) := by
  ext S; simp [arcSetsOfSize, Finset.mem_powersetCard]

theorem lint_gnm {n : ℕ} {C : ℝ} (hC : 0 < C) (j : ℕ) (f : Finset (Fin n × Fin n) → ℝ)
    (hf : ∀ S, 0 ≤ f S) :
    ∫⁻ g, ENNReal.ofReal (f g.1) ∂(gnm n C j) = ENNReal.ofReal (avg (offDiagPairs n) f j) := by
  have hν : (Measure.pi fun _ : Fin n × Fin n => unifIco C) Set.univ = 1 := by
    rw [← Set.pi_univ, Measure.pi_pi]
    simp [unifIco_univ hC]
  unfold gnm
  have hmeas : Measurable fun S : Finset (Fin n × Fin n) => ENNReal.ofReal (f S) :=
    measurable_of_countable _
  rw [lintegral_prod (fun g : Sample n => ENNReal.ofReal (f g.1))
    (hmeas.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, hν, mul_one]
  rw [lintegral_fintype, arcSets_eq']
  set P := (offDiagPairs n).powersetCard j
  have hs : ∀ S : Finset (Fin n × Fin n), ENNReal.ofReal (f S) * uniformOn (↑P) {S} =
      if S ∈ P then ENNReal.ofReal (f S) / (P.card : ℝ≥0∞) else 0 := by
    intro S
    rw [show ({S} : Set (Finset (Fin n × Fin n))) = ↑({S} : Finset (Finset (Fin n × Fin n))) by simp,
      uniformOn_apply_finset]
    split_ifs with hS
    · rw [Finset.inter_singleton_of_mem hS, Finset.card_singleton, Nat.cast_one, div_eq_mul_inv,
        div_eq_mul_inv, one_mul]
    · rw [Finset.inter_singleton_of_notMem hS, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div,
        mul_zero]
  simp only [hs]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  unfold avg csum
  have hPc : P.card = (offDiagPairs n).card.choose j := Finset.card_powersetCard _ _
  rw [hPc]
  rcases Nat.eq_zero_or_pos ((offDiagPairs n).card.choose j) with h0 | hpos
  · have hP : P = ∅ := Finset.card_eq_zero.mp (hPc.trans h0)
    rw [h0, hP, Finset.sum_empty]; simp
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hpos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun S _ => hf S, div_eq_mul_inv, Finset.sum_mul]
  simp only [div_eq_mul_inv]
  rfl

end

end ExactDynamicSSSP.ExpectedUpdate.R66

namespace ExactDynamicSSSP.ExpectedUpdate.R66

open ExactDynamicSSSP.ExpectedUpdate

noncomputable section

section lin

variable {α : Type*} [DecidableEq α]

theorem ED_add (p : ℝ) (B : Finset α) (f g : Finset α → ℝ) :
    ED p B (fun S => f S + g S) = ED p B f + ED p B g := by
  unfold ED; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ => by ring

theorem ED_mul (p : ℝ) (B : Finset α) (c : ℝ) (f : Finset α → ℝ) :
    ED p B (fun S => c * f S) = c * ED p B f := by
  unfold ED; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

theorem ED_sum (p : ℝ) (B : Finset α) (I : Finset ℕ) (f : ℕ → Finset α → ℝ) :
    ED p B (fun S => ∑ k ∈ I, f k S) = ∑ k ∈ I, ED p B (f k) := by
  unfold ED
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

end lin

variable {n : ℕ}

theorem Rc_le (s : Fin n) (S : Finset (Fin n × Fin n)) : Rc s S ≤ n := by
  unfold Rc reachCount
  exact (Finset.card_le_univ _).trans (by simp)

theorem Rc_mono (s : Fin n) {S T : Finset (Fin n × Fin n)} (h : S ⊆ T) : Rc s S ≤ Rc s T := by
  classical
  unfold Rc reachCount
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨hx.1, ?_⟩
  obtain ⟨l, ⟨hne, hch⟩, hh, hl⟩ := hx.2
  refine ⟨l, ⟨hne, hch.imp fun a b hab => ?_⟩, hh, hl⟩
  rw [adj_iff] at hab ⊢
  exact ⟨h hab.1, hab.2⟩

theorem odd_sum_ind (R : ℕ) : ∀ K : ℕ,
    ∑ k ∈ Finset.range K, (2 * (k : ℝ) + 1) * (if k + 1 ≤ R then 1 else 0) = ((min K R : ℕ) : ℝ) ^ 2 := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with h
    · rw [Nat.min_eq_left h, Nat.min_eq_left (by omega)]; push_cast; ring
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]; ring

theorem sq_le_sum (R K n : ℕ) (hR : R ≤ n) :
    ((R : ℝ)) ^ 2 ≤ ∑ k ∈ Finset.range K, (2 * (k : ℝ) + 1) * (if k + 1 ≤ R then 1 else 0) +
      (n : ℝ) ^ 2 * (if K + 1 ≤ R then 1 else 0) := by
  rw [odd_sum_ind]
  by_cases h : R ≤ K
  · rw [Nat.min_eq_right h]
    have : 0 ≤ (n : ℝ) ^ 2 * (if K + 1 ≤ R then 1 else 0) := by
      split_ifs <;> positivity
    linarith
  · rw [if_pos (by omega)]
    have : (R : ℝ) ≤ n := by exact_mod_cast hR
    have : 0 ≤ ((min K R : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith

theorem tail_crit (p η : ℝ) (n k : ℕ) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (hη : 0 ≤ η)
    (hμ : ((n - 1 : ℕ) : ℝ) * p ≤ 1 + η) :
    walkExp p ind k 1 (n - 1) ≤ 512 * η + 400 / Real.sqrt (k + 1) := by
  have hs1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    show ind 1 (n - 1) ≤ _
    unfold ind; simp only [one_ne_zero, if_false]
    norm_num
    nlinarith
  · have h := crit_bound p η n k hp0 hp hη hμ hk
    have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
    have : 257 / Real.sqrt k ≤ 400 / Real.sqrt (k + 1) := by
      rw [div_le_div_iff₀ hsk hs1]
      have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ k by positivity)
      have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      by_contra hc
      push Not at hc
      have := mul_self_lt_mul_self (by positivity) hc
      nlinarith
    linarith

theorem Ssum_closed (n : ℕ) : ∀ r, r ≤ n → Ssum n r = (r : ℝ) * ((n : ℝ) - 1) - r * ((r : ℝ) - 1) / 2 := by
  intro r
  induction r with
  | zero => intro _; simp [Ssum]
  | succ r ih =>
    intro hr
    unfold Ssum at ih ⊢
    rw [Finset.sum_range_succ, ih (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring

theorem tail_exp (p η : ℝ) (n k : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η)
    (hμ : ((n : ℝ) - 1) * p ≤ 1 + η) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hx : 2 * η ≤ ((k : ℝ) - 2) / (2 * ((n : ℝ) - 1))) :
    walkExp p ind (k - 1) 1 (n - 1) ≤
      Real.exp (-(((k : ℝ) - 1) * (((k : ℝ) - 2) / (2 * ((n : ℝ) - 1))) ^ 2 / 16)) := by
  set x := ((k : ℝ) - 2) / (2 * ((n : ℝ) - 1)) with hxdef
  have hn' : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (hk2.trans hkn)
    linarith
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hx0 : 0 ≤ x := by rw [hxdef]; apply div_nonneg <;> linarith
  have hx1 : x ≤ 1 / 2 := by
    rw [hxdef, div_le_iff₀ (by linarith)]; linarith
  set lam := x / 4 with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 := by rw [hlam]; linarith
  refine le_trans (exp_core p lam n k hp0 hp1 hlam0 (by omega) hkn) (Real.exp_le_exp.mpr ?_)
  rw [Ssum_closed n (k - 1) (by omega), Nat.cast_sub (by omega : 1 ≤ k)]
  push_cast
  set r := (k : ℝ) - 1 with hr
  set E := Real.exp lam - 1 with hE
  have hE0 : 0 ≤ E := by have := Real.add_one_le_exp lam; rw [hE]; linarith
  have hE1 : E ≤ lam + lam ^ 2 := by
    have hb := Real.abs_exp_sub_one_sub_id_le (x := lam) (by rw [abs_of_nonneg hlam0]; exact hlam1)
    have := (abs_le.mp hb).2; rw [hE]; linarith
  have hr0 : 1 ≤ r := by rw [hr]; linarith
  set A := p * ((n : ℝ) - 1) * (1 - x) with hA
  have hA0 : 0 ≤ A := by rw [hA]; have : 0 ≤ 1 - x := by linarith
                         positivity
  have hA1 : A ≤ 1 - x / 2 := by
    rw [hA]
    have : p * ((n : ℝ) - 1) * (1 - x) ≤ (1 + η) * (1 - x) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  have hS : p * E * (r * ((n : ℝ) - 1) - r * (r - 1) / 2) = E * r * A := by
    rw [hA, hxdef, hr]; field_simp; ring
  rw [show lam - lam * k = -lam * r by rw [hr]; ring, hS]
  have h1 : E * r * A ≤ (lam + lam ^ 2) * r * (1 - x / 2) := by
    have := mul_le_mul hE1 hA1 hA0 (by positivity)
    nlinarith
  have h2 : -lam * r + (lam + lam ^ 2) * r * (1 - x / 2) ≤ -(r * x ^ 2 / 16) := by
    rw [hlam]
    have : 0 ≤ r * x ^ 3 := by positivity
    nlinarith
  linarith

theorem arith_main (η n L T K : ℝ) (hη : 0 ≤ η) (hn : 1 ≤ n) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hT3 : T ^ 3 = 64 * n ^ 2 * L) (hK0 : 0 ≤ K) (hK : K ≤ 4 * η * n + T + 3) :
    512 * η * K ^ 2 + 800 * (K * Real.sqrt K) + n ≤
      34688 * η ^ 3 * n ^ 2 + 75136 * n * L + 13824 * η + 19201 * n + 14400 := by
  set a := 4 * η * n with ha
  have ha0 : 0 ≤ a := by positivity
  set S := a + T + 3 with hSdef
  have hS0 : 0 ≤ S := by positivity
 
  have hK2 : K ^ 2 ≤ 3 * (a ^ 2 + T ^ 2 + 9) := by
    have : K ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hK0 hK 2
    nlinarith [sq_nonneg (a - T), sq_nonneg (a - 3), sq_nonneg (T - 3)]
  have hY : 3 * (η * n) * T ^ 2 ≤ (η * n) ^ 3 + 2 * T ^ 3 := by
    have hηn : 0 ≤ η * n := by positivity
    nlinarith [mul_nonneg (sq_nonneg (η * n - T)) (by positivity : 0 ≤ η * n + 2 * T)]
  have hηT : η * T ^ 2 ≤ η ^ 3 * n ^ 2 / 3 + 128 * n * L / 3 := by
    have hn0 : 0 < n := by linarith
    rw [hT3] at hY
    have : η * T ^ 2 * (3 * n) ≤ (η ^ 3 * n ^ 2 / 3 + 128 * n * L / 3) * (3 * n) := by
      nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hq : 512 * η * K ^ 2 ≤ 25088 * η ^ 3 * n ^ 2 + 13824 * η + 65536 * n * L := by
    have := mul_le_mul_of_nonneg_left hK2 hη
    rw [ha] at this
    nlinarith
 
  have hsK : Real.sqrt K ≤ Real.sqrt S := Real.sqrt_le_sqrt hK
  have hKS : K * Real.sqrt K ≤ S * Real.sqrt S :=
    mul_le_mul hK hsK (Real.sqrt_nonneg _) hS0
  have hcube : S ^ 3 ≤ 9 * (a ^ 3 + T ^ 3 + 27) := by
    have h3 : (0 : ℝ) ≤ 3 := by norm_num
    nlinarith [mul_nonneg (add_nonneg ha0 hT) (sq_nonneg (a - T)),
      mul_nonneg (add_nonneg ha0 h3) (sq_nonneg (a - 3)),
      mul_nonneg (add_nonneg hT h3) (sq_nonneg (T - 3)),
      mul_nonneg (add_nonneg (add_nonneg ha0 hT) h3)
        (add_nonneg (add_nonneg (sq_nonneg (a - T)) (sq_nonneg (T - 3))) (sq_nonneg (3 - a)))]
  have hsa : Real.sqrt (a ^ 3) ≤ 4 * n * (1 + η ^ 3 * n) := by
    rw [Real.sqrt_le_left (by positivity), ha]
    have : 0 ≤ (1 - η ^ 3 * n) ^ 2 := sq_nonneg _
    have hn2 : 0 ≤ n ^ 2 := by positivity
    nlinarith [mul_nonneg hn2 this]
  have hsT : Real.sqrt (T ^ 3) ≤ 4 * n * (1 + L) := by
    rw [Real.sqrt_le_left (by positivity), hT3]
    have : 0 ≤ (1 - L) ^ 2 := sq_nonneg _
    have hn2 : 0 ≤ n ^ 2 := by positivity
    nlinarith [mul_nonneg hn2 this]
  have hs27 : Real.sqrt 27 ≤ 6 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hSS : S * Real.sqrt S ≤ 3 * (Real.sqrt (a ^ 3) + Real.sqrt (T ^ 3) + Real.sqrt 27) := by
    have h1 : 0 ≤ S * Real.sqrt S := by positivity
    have h2 : 0 ≤ 3 * (Real.sqrt (a ^ 3) + Real.sqrt (T ^ 3) + Real.sqrt 27) := by positivity
    rw [← pow_le_pow_iff_left₀ h1 h2 (by norm_num : (2 : ℕ) ≠ 0)]
    have e1 : (S * Real.sqrt S) ^ 2 = S ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hS0]; ring
    have q1 := Real.sq_sqrt (show (0 : ℝ) ≤ a ^ 3 by positivity)
    have q2 := Real.sq_sqrt (show (0 : ℝ) ≤ T ^ 3 by positivity)
    have q3 := Real.sq_sqrt (show (0 : ℝ) ≤ 27 by norm_num)
    have r1 := Real.sqrt_nonneg (a ^ 3)
    have r2 := Real.sqrt_nonneg (T ^ 3)
    have r3 := Real.sqrt_nonneg 27
    rw [e1]
    nlinarith [mul_nonneg r1 r2, mul_nonneg r2 r3, mul_nonneg r1 r3]
  have hcub : 800 * (K * Real.sqrt K) ≤ 800 * (12 * n ^ 2 * η ^ 3 + 12 * n * L + 24 * n + 18) := by
    have : K * Real.sqrt K ≤ 12 * n ^ 2 * η ^ 3 + 12 * n * L + 24 * n + 18 := by
      calc K * Real.sqrt K ≤ S * Real.sqrt S := hKS
        _ ≤ 3 * (Real.sqrt (a ^ 3) + Real.sqrt (T ^ 3) + Real.sqrt 27) := hSS
        _ ≤ 3 * (4 * n * (1 + η ^ 3 * n) + 4 * n * (1 + L) + 6) := by linarith
        _ = 12 * n ^ 2 * η ^ 3 + 12 * n * L + 24 * n + 18 := by ring
    linarith
  nlinarith

end

end ExactDynamicSSSP.ExpectedUpdate.R66

namespace ExactDynamicSSSP.ExpectedUpdate.R66

open ExactDynamicSSSP.ExpectedUpdate MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

theorem odd_sum (K : ℕ) : ∑ k ∈ Finset.range K, (2 * (k : ℝ) + 1) = (K : ℝ) ^ 2 := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem ED_R2 (p η : ℝ) (n : ℕ) (hn : 3 ≤ n) (s : Fin n) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2)
    (hη : 0 ≤ η) (hμ : ((n : ℝ) - 1) * p = 1 + η) :
    ED p (offDiagPairs n) (fun S => (Rc s S : ℝ) ^ 2) ≤
      34688 * η ^ 3 * n ^ 2 + 75136 * n * Real.log n + 13824 * η + 19201 * n + 14400 := by
  have hp1 : p ≤ 1 := by linarith
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hμ' : ((n - 1 : ℕ) : ℝ) * p ≤ 1 + η := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  set L := Real.log n with hLdef
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  set T := (64 * (n : ℝ) ^ 2 * L) ^ (((3 : ℕ) : ℝ)⁻¹) with hTdef
  have hT0 : 0 ≤ T := Real.rpow_nonneg (by positivity) _
  have hT3 : T ^ 3 = 64 * (n : ℝ) ^ 2 * L := Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  set M := max (4 * η * n) T with hM
  have hM0 : 0 ≤ M := le_trans hT0 (le_max_right _ _)
  set K : ℕ := ⌈M⌉₊ + 2 with hK
  have hKle : (K : ℝ) ≤ 4 * η * n + T + 3 := by
    have h1 := Nat.ceil_lt_add_one hM0
    have h2 : M ≤ 4 * η * n + T := max_le (by linarith) (by nlinarith)
    rw [hK]; push_cast; linarith
  have hKge : M ≤ (K : ℝ) - 1 := by
    have := Nat.le_ceil M
    rw [hK]; push_cast; linarith
  have hK2 : 2 ≤ K := by omega
 
  have hpt := fun S => sq_le_sum (Rc s S) K n (Rc_le s S)
  refine le_trans (ED_mono hp0 hp1 _ fun S _ => hpt S) ?_
  rw [ED_add, ED_sum, ED_mul]
  simp_rw [ED_mul]
 
  have hcrit : ∑ k ∈ Finset.range K, (2 * (k : ℝ) + 1) *
      ED p (offDiagPairs n) (fun S => if k + 1 ≤ Rc s S then 1 else 0) ≤
      512 * η * (K : ℝ) ^ 2 + 800 * ((K : ℝ) * Real.sqrt K) := by
    have hterm : ∀ k ∈ Finset.range K, (2 * (k : ℝ) + 1) *
        ED p (offDiagPairs n) (fun S => if k + 1 ≤ Rc s S then 1 else 0) ≤
        (2 * (k : ℝ) + 1) * (512 * η) + 800 * Real.sqrt K := by
      intro k hk
      have hkK : k + 1 ≤ K := by simp at hk; omega
      have h1 := reach_tail p hp0 hp1 s (k + 1) (by omega)
      rw [show k + 1 - 1 = k by omega] at h1
      have h2 := tail_crit p η n k hp0 hp hη hμ'
      have hs1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have h3 : (2 * (k : ℝ) + 1) * (400 / Real.sqrt ((k : ℝ) + 1)) ≤ 800 * Real.sqrt K := by
        have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
        have hle : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt K :=
          Real.sqrt_le_sqrt (by exact_mod_cast hkK)
        rw [mul_div_assoc', div_le_iff₀ hs1]
        nlinarith
      have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by positivity
      calc (2 * (k : ℝ) + 1) * ED p (offDiagPairs n) (fun S => if k + 1 ≤ Rc s S then 1 else 0)
          ≤ (2 * (k : ℝ) + 1) * (512 * η + 400 / Real.sqrt ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) hk0
        _ ≤ _ := by rw [mul_add]; linarith
    refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, odd_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
 
  have htail : (n : ℝ) ^ 2 * ED p (offDiagPairs n) (fun S => if K + 1 ≤ Rc s S then 1 else 0) ≤ n := by
    by_cases hKn : K + 1 ≤ n
    · have h1 := reach_tail p hp0 hp1 s (K + 1) (by omega)
      rw [show K + 1 - 1 = K by omega] at h1
      have h2 := tail_exp p η n (K + 1) hp0 hp1 hη hμ.le (by omega) hKn ?_
      · rw [show K + 1 - 1 = K by omega] at h2
        have hKn' : ((K + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hKn
        push_cast at h2 hKn'
        have h3 : Real.exp (-(((K : ℝ) + 1 - 1) * (((K : ℝ) + 1 - 2) / (2 * ((n : ℝ) - 1))) ^ 2 / 16))
            ≤ (n : ℝ)⁻¹ := by
          rw [show (n : ℝ)⁻¹ = Real.exp (-L) by rw [Real.exp_neg, hLdef, Real.exp_log hn0]]
          apply Real.exp_le_exp.mpr
          rw [neg_le_neg_iff]
          have hK1 : T ≤ (K : ℝ) - 1 := le_trans (le_max_right _ _) hKge
          have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
          have e : ((K : ℝ) + 1 - 1) * (((K : ℝ) + 1 - 2) / (2 * ((n : ℝ) - 1))) ^ 2 / 16 =
              (K : ℝ) * ((K : ℝ) - 1) ^ 2 / (64 * ((n : ℝ) - 1) ^ 2) := by
            field_simp; ring
          rw [e, le_div_iff₀ (by positivity)]
          have hc : T ^ 3 ≤ ((K : ℝ) - 1) ^ 3 := pow_le_pow_left₀ hT0 hK1 3
          have hc2 : ((K : ℝ) - 1) ^ 3 ≤ (K : ℝ) * ((K : ℝ) - 1) ^ 2 := by
            have : 0 ≤ ((K : ℝ) - 1) ^ 2 := sq_nonneg _
            nlinarith
          have hc3 : L * (64 * ((n : ℝ) - 1) ^ 2) ≤ 64 * (n : ℝ) ^ 2 * L := by
            have : ((n : ℝ) - 1) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
            nlinarith
          linarith
        have := h1.trans (h2.trans h3)
        calc (n : ℝ) ^ 2 * ED p (offDiagPairs n) (fun S => if K + 1 ≤ Rc s S then 1 else 0)
            ≤ (n : ℝ) ^ 2 * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left this (by positivity)
          _ = n := by field_simp
      · have hK1 : 4 * η * n ≤ (K : ℝ) - 1 := le_trans (le_max_left _ _) hKge
        have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        push_cast
        rw [le_div_iff₀ (by positivity)]
        nlinarith
    · have h0 : ED p (offDiagPairs n) (fun S => if K + 1 ≤ Rc s S then 1 else 0) =
          ED p (offDiagPairs n) (fun _ => 0) := by
        unfold ED
        refine Finset.sum_congr rfl fun S _ => ?_
        dsimp only
        rw [if_neg (by have := Rc_le s S; omega)]
      rw [h0, ED_const, mul_zero]; positivity
  have harith := arith_main η n L T K hη (by linarith) hL hT0 hT3 (Nat.cast_nonneg K) hKle
  linarith

theorem final_arith (γ n j η L : ℝ) (hγ : 1 < γ) (hn : 3 ≤ n) (hjn : n ≤ j) (hjγ : j ≤ γ * n)
    (hL : 1 ≤ L) (hη : η = (j - n) / n + 4 * Real.sqrt j / n) :
    2 * (34688 * η ^ 3 * n ^ 2 + 75136 * n * L + 13824 * η + 19201 * n + 14400) ≤
      10 ^ 8 * (1 + γ) ^ 2 * (n * L + (j - n) ^ 3 / n) := by
  have hn0 : 0 < n := by linarith
  set sj := Real.sqrt j with hsj
  have hj1 : 1 ≤ j := by linarith
  have hsj0 : 0 ≤ sj := Real.sqrt_nonneg _
  have hsj2 : sj ^ 2 = j := Real.sq_sqrt (by linarith)
  have hsjj : sj ≤ j := by nlinarith
  set a := (j - n) / n with ha
  set b := 4 * sj / n with hb
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hn0.le
  have hb0 : 0 ≤ b := by positivity
  have hcube : η ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
    rw [hη]; nlinarith [mul_nonneg (add_nonneg ha0 hb0) (sq_nonneg (a - b))]
  have hna : n ^ 2 * a ^ 3 = (j - n) ^ 3 / n := by rw [ha]; field_simp
  have hnb : n ^ 2 * b ^ 3 ≤ 64 * γ ^ 2 * n := by
    have e : n ^ 2 * b ^ 3 = 64 * (sj ^ 2 * sj) / n := by rw [hb]; field_simp; ring
    rw [e, hsj2, div_le_iff₀ hn0]
    have : sj ≤ γ * n := le_trans hsjj hjγ
    have : j * sj ≤ (γ * n) * (γ * n) := mul_le_mul hjγ this hsj0 (by positivity)
    nlinarith
  have hη3 : η ^ 3 * n ^ 2 ≤ 4 * ((j - n) ^ 3 / n) + 256 * γ ^ 2 * n := by
    have := mul_le_mul_of_nonneg_left hcube (by positivity : (0 : ℝ) ≤ n ^ 2)
    nlinarith
  have hηle : η ≤ 5 * γ := by
    have h1 : a ≤ γ := by rw [ha, div_le_iff₀ hn0]; linarith
    have h2 : b ≤ 4 * γ := by rw [hb, div_le_iff₀ hn0]; linarith
    rw [hη]; linarith
  have hD : 0 ≤ (j - n) ^ 3 / n := div_nonneg (pow_nonneg (by linarith) 3) hn0.le
  have hnL : n ≤ n * L := by nlinarith
  have hγ1 : 1 ≤ (1 + γ) ^ 2 := by nlinarith
  have hγ2 : γ ^ 2 ≤ (1 + γ) ^ 2 := by nlinarith
  have hγ3 : γ ≤ (1 + γ) ^ 2 := by nlinarith
  have h1L : 1 ≤ n * L := by nlinarith
  have e1 : 10 ^ 8 * (1 + γ) ^ 2 * (n * L + (j - n) ^ 3 / n) =
      10 ^ 8 * ((1 + γ) ^ 2 * (n * L)) + 10 ^ 8 * ((1 + γ) ^ 2 * ((j - n) ^ 3 / n)) := by ring
  rw [e1]
  have k1 : (j - n) ^ 3 / n ≤ (1 + γ) ^ 2 * ((j - n) ^ 3 / n) := le_mul_of_one_le_left hD hγ1
  have k2 : γ ^ 2 * n ≤ (1 + γ) ^ 2 * (n * L) := by
    have := mul_le_mul hγ2 hnL (by linarith) (by positivity); linarith
  have k3 : γ ≤ (1 + γ) ^ 2 * (n * L) := by
    have := mul_le_mul hγ3 h1L (by norm_num) (by positivity); linarith
  have k4 : n * L ≤ (1 + γ) ^ 2 * (n * L) := le_mul_of_one_le_left (by positivity) hγ1
  have k5 : 1 ≤ (1 + γ) ^ 2 * (n * L) := le_trans h1L k4
  have hηp : 0 ≤ η := by rw [hη]; positivity
  nlinarith

theorem log_ge_one {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem reach_sq_eq {n : ℕ} (s : Fin n) (g : Sample n) :
    ((reachCount s g : ℝ≥0∞)) ^ 2 = ENNReal.ofReal ((Rc s g.1 : ℝ) ^ 2) := by
  rw [reachCount_eq, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem lemma_6_6_R66 (C : ℝ) (hC : 0 < C) (γ : ℝ) (hγ : 1 < γ) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ n → ∀ (s : Fin n) (j : ℕ),
      n ≤ j → (j : ℝ) ≤ γ * n → j ≤ numPairs n →
        ∫⁻ g, ((reachCount s g : ℝ≥0∞)) ^ 2 ∂(gnm n C j) ≤
          ENNReal.ofReal (K * (n * Real.log n + ((j : ℝ) - n) ^ 3 / n)) := by
  refine ⟨10 ^ 8 * (1 + γ) ^ 2, by positivity, ⌈10 * γ⌉₊ + 2, ?_⟩
  intro n hn0 hn s j hjn hjγ hjN
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hnne : (n : ℝ) ≠ 0 := by linarith
  have hn10 : 10 * γ + 2 ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (10 * γ)
    have : ((⌈10 * γ⌉₊ + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn0
    push_cast at this; linarith
  have hj1 : 1 ≤ j := by omega
  have hjr : (n : ℝ) ≤ j := by exact_mod_cast hjn
  set B := offDiagPairs n with hB
  have hBc : B.card = numPairs n := card_offDiag n
  have hNr : ((numPairs n : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    unfold numPairs; rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hNpos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  set m := (j : ℝ) + 4 * Real.sqrt j with hm
  set p := m / ((n : ℝ) * ((n : ℝ) - 1)) with hp
  have hsj : Real.sqrt j ≤ j := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ j by positivity)
    have h0 := Real.sqrt_nonneg (j : ℝ)
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    nlinarith
  have hm5 : m ≤ 5 * γ * n := by rw [hm]; linarith
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hp2 : p ≤ 1 / 2 := by
    rw [hp, div_le_iff₀ hNpos]
    nlinarith
  set η := m / n - 1 with hηdef
  have hη0 : 0 ≤ η := by
    rw [hηdef, sub_nonneg, le_div_iff₀ hnpos]
    have := Real.sqrt_nonneg (j : ℝ)
    linarith
  have hμ : ((n : ℝ) - 1) * p = 1 + η := by
    rw [hp, hηdef]; field_simp; ring
 
  have hD := ED_R2 p η n hn s hp0 hp2 hη0 hμ
 
  have hint : ∫⁻ g, ((reachCount s g : ℝ≥0∞)) ^ 2 ∂(gnm n C j) =
      ENNReal.ofReal (avg B (fun S => (Rc s S : ℝ) ^ 2) j) := by
    simp_rw [reach_sq_eq]
    exact lint_gnm hC j (fun S => (Rc s S : ℝ) ^ 2) fun S => by positivity
  rw [hint]
  apply ENNReal.ofReal_le_ofReal
  have hmono : ∀ S T : Finset (Fin n × Fin n), S ⊆ T → (Rc s S : ℝ) ^ 2 ≤ (Rc s T : ℝ) ^ 2 := by
    intro S T hST
    have : (Rc s S : ℝ) ≤ Rc s T := by exact_mod_cast Rc_mono s hST
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
  have hge := ED_ge (by linarith : (0:ℝ) ≤ p) (by linarith : p ≤ 1) B (fun S => (Rc s S : ℝ) ^ 2)
    hmono (fun S => by positivity) j (by rw [hBc]; exact hjN)
  have hbin := bin_tail B.card j p hp0 (by linarith) hj1 (by
    rw [hBc, hNr, hp]; field_simp; rfl)
  have havg0 := avg_nonneg B (fun S => (Rc s S : ℝ) ^ 2) (fun S => by positivity) j
  have h2 : avg B (fun S => (Rc s S : ℝ) ^ 2) j ≤ 2 * ED p B (fun S => (Rc s S : ℝ) ^ 2) := by
    nlinarith
  have hfa := final_arith γ n j η (Real.log n) hγ hn' hjr hjγ (log_ge_one hn) (by
    rw [hηdef, hm]; field_simp; ring)
  linarith

end

end ExactDynamicSSSP.ExpectedUpdate.R66

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open ExactDynamicSSSP.ExpectedUpdate in
theorem solution (C : ℝ) (hC : 0 < C) (γ : ℝ) (hγ : 1 < γ) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ n → ∀ (s : Fin n) (j : ℕ),
      n ≤ j → (j : ℝ) ≤ γ * n → j ≤ numPairs n →
        ∫⁻ g, ((reachCount s g : ℝ≥0∞)) ^ 2 ∂(gnm n C j) ≤
          ENNReal.ofReal (K * (n * Real.log n + ((j : ℝ) - n) ^ 3 / n)) :=
  ExactDynamicSSSP.ExpectedUpdate.R66.lemma_6_6_R66 C hC γ hγ
