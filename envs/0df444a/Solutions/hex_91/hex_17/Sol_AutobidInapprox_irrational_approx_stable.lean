-- Prove2me | solution 1 for AutobidInapprox.irrational_approx_stable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:35:03.894981+00:00
-- url     : https://prove2.me/submissions/c97f8e43-e9c5-4490-9156-0bc4a6134ef2

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

open AutobidInapprox

theorem ias_core (β a m0 m1 : ℝ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 20)
    (ha : 1 ≤ m0 ∧ m0 ≤ 4) (hxa : 0 ≤ a ∧ a ≤ 1) (hapos : 0 < a) (hbpos : 0 < 1 - a)
    (hβ1 : 0 < 1 - β)
    (tA : (1 - β) * (2 * m1) ≤ m0) (tB : (1 - β) * m0 ≤ 2 * m1)
    (rosA : (1 - β) * (a * (2 * m1)) ≤ 1 + a)
    (rosB : (1 - β) * ((1 - a) * m0) ≤ 2 * (1 - a) + 1)
    (pA : 1 + a ≤ (1 + β) * (a * (2 * m1)))
    (pB : 2 * (1 - a) + 1 ≤ (1 + β) * ((1 - a) * m0))
    (hgt : 2 < m0) :
    |m0 - (5 + √5) / 2| ≤ 50 * β := by
  -- residuals
  set e1 := a * (m0 - 1) - 1 with he1
  set e2 := (1 - a) * (m0 - 2) - 1 with he2
  have ham : a * m0 ≤ 4 := by
    have := mul_le_mul hxa.2 ha.2 (by linarith) (by norm_num); linarith
  have hbm : (1 - a) * m0 ≤ 4 := by
    have := mul_le_mul (show 1 - a ≤ 1 by linarith) ha.2 (by linarith) (by norm_num); linarith
  have ham0 : 0 ≤ a * m0 := mul_nonneg hapos.le (by linarith)
  have hbm0 : 0 ≤ (1 - a) * m0 := mul_nonneg hbpos.le (by linarith)
  have t1 : β * (a * m0) ≤ β * 4 := mul_le_mul_of_nonneg_left ham hβ0.le
  have t2 : 0 ≤ β ^ 2 * (a * m0) := mul_nonneg (sq_nonneg β) ham0
  have t3 : β * ((1 - a) * m0) ≤ β * 4 := mul_le_mul_of_nonneg_left hbm hβ0.le
  have t4 : β * a ≤ β * 1 := mul_le_mul_of_nonneg_left hxa.2 hβ0.le
  have e1u : e1 ≤ 8 * β := by
    -- (1-β)^2 a m0 ≤ 1 + a
    have h1 : (1 - β) * (a * m0) ≤ a * (2 * m1) := by
      have := mul_le_mul_of_nonneg_left tB hapos.le; linarith
    have h2 : (1 - β) * ((1 - β) * (a * m0)) ≤ 1 + a := by
      have := mul_le_mul_of_nonneg_left h1 hβ1.le; linarith
    linarith
  have e1l : -(8 * β) ≤ e1 := by
    have k1 := mul_le_mul_of_nonneg_left pA hβ1.le
    have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tA hapos.le)
      (show (0:ℝ) ≤ 1 + β by linarith)
    linarith
  have e2u : e2 ≤ 4 * β := by linarith
  have e2l : -(4 * β) ≤ e2 := by linarith
  have hident : (2 * m0 - 5) ^ 2 - 5 = 4 * (m0 - 2) * e1 + 4 * (m0 - 1) * e2 := by
    rw [he1, he2]; ring
  have hres : |(2 * m0 - 5) ^ 2 - 5| ≤ 112 * β := by
    rw [abs_le, hident]
    have u1 : -(2:ℝ) ≤ m0 - 2 := by linarith
    have u2 : m0 - 2 ≤ 2 := by linarith
    have v1 : (0:ℝ) ≤ m0 - 1 := by linarith
    have v2 : m0 - 1 ≤ 3 := by linarith
    have p1 := mul_nonneg (show 0 ≤ 2 - (m0 - 2) by linarith) (show 0 ≤ 8 * β - e1 by linarith)
    have p2 := mul_nonneg (show 0 ≤ 2 + (m0 - 2) by linarith) (show 0 ≤ 8 * β + e1 by linarith)
    have p3 := mul_nonneg (show 0 ≤ 2 - (m0 - 2) by linarith) (show 0 ≤ 8 * β + e1 by linarith)
    have p4 := mul_nonneg (show 0 ≤ 2 + (m0 - 2) by linarith) (show 0 ≤ 8 * β - e1 by linarith)
    have q1 := mul_nonneg v1 (show 0 ≤ 4 * β - e2 by linarith)
    have q2 := mul_nonneg v1 (show 0 ≤ 4 * β + e2 by linarith)
    have q3 := mul_nonneg (show 0 ≤ 3 - (m0 - 1) by linarith) hβ0.le
    constructor <;> linarith
  have hs5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hs22 : (11:ℝ) / 5 < √5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  set D := 2 * m0 - 5 - √5 with hD
  set E := 2 * m0 - 5 + √5 with hE
  have hEpos : (6:ℝ) / 5 ≤ E := by rw [hE]; linarith only [hgt, hs22]
  have hDE : D * E = (2 * m0 - 5) ^ 2 - 5 := by
    rw [hD, hE]; linear_combination (-1 : ℝ) * hs5
  rw [abs_le] at hres
  rw [hDE.symm] at hres
  obtain ⟨r1, r2⟩ := hres
  have hDu : D ≤ 94 * β := by
    by_contra hc; rw [not_le] at hc
    have : 94 * β * (6 / 5) ≤ D * E := mul_le_mul hc.le hEpos (by norm_num) (by linarith only [hc, hβ0])
    linarith only [this, r2, hβ0]
  have hDl : -(94 * β) ≤ D := by
    by_contra hc; rw [not_le] at hc
    have k1 : (-D) * (6 / 5) ≤ (-D) * E := mul_le_mul_of_nonneg_left hEpos (by linarith only [hc, hβ0])
    have k2 : 94 * β * (6 / 5) ≤ (-D) * (6 / 5) := mul_le_mul_of_nonneg_right (by linarith only [hc]) (by norm_num)
    linarith only [k1, k2, r1, hβ0]
  rw [abs_le]
  constructor <;> linarith only [hDu, hDl, hD, hβ0]

theorem solution (β : ℝ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 20) (m : Fin 2 → ℝ)
    (x : Fin 2 → Fin 3 → ℝ)
    (h : (⟨![![1, 1, 0], ![0, 2, 1]], 4, fun _ => 0, fun _ _ => 0⟩ :
      Instance (Fin 2) (Fin 3)).IsApproxEquilibrium β m x) :
    |m 0 - (5 + √5) / 2| ≤ 50 * β := by
  set I : Instance (Fin 2) (Fin 3) := ⟨![![1, 1, 0], ![0, 2, 1]], 4, fun _ => 0, fun _ _ => 0⟩ with hI
  obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
  have hM : I.M = 4 := rfl
  have hho : ∀ i j, I.highestOther m i j = max (I.bid m (1 - i) j) 0 := by
    intro i j
    unfold Instance.highestOther
    fin_cases i
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
      rw [this, Finset.fold_singleton]; rfl
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
      rw [this, Finset.fold_singleton]; rfl
  have ha := hm 0
  have hc := hm 1
  rw [hM] at ha hc
  have hb00 : I.bid m 0 0 = m 0 := by simp [Instance.bid, hI]
  have hb01 : I.bid m 0 1 = m 0 := by simp [Instance.bid, hI]
  have hb02 : I.bid m 0 2 = 0 := by simp [Instance.bid, hI]
  have hb10 : I.bid m 1 0 = 0 := by simp [Instance.bid, hI]
  have hb11 : I.bid m 1 1 = 2 * m 1 := by simp [Instance.bid, hI]; ring
  have hb12 : I.bid m 1 2 = m 1 := by simp [Instance.bid, hI]
  have h00 : I.highestOther m 0 0 = 0 := by
    rw [hho, show (1 : Fin 2) - 0 = 1 from rfl, hb10]; simp
  have h01 : I.highestOther m 0 1 = 2 * m 1 := by
    rw [hho, show (1 : Fin 2) - 0 = 1 from rfl, hb11]; exact max_eq_left (by linarith)
  have h02 : I.highestOther m 0 2 = m 1 := by
    rw [hho, show (1 : Fin 2) - 0 = 1 from rfl, hb12]; exact max_eq_left (by linarith)
  have h10 : I.highestOther m 1 0 = m 0 := by
    rw [hho, show (1 : Fin 2) - 1 = 0 from rfl, hb00]; exact max_eq_left (by linarith)
  have h11 : I.highestOther m 1 1 = m 0 := by
    rw [hho, show (1 : Fin 2) - 1 = 0 from rfl, hb01]; exact max_eq_left (by linarith)
  have h12 : I.highestOther m 1 2 = 0 := by
    rw [hho, show (1 : Fin 2) - 1 = 0 from rfl, hb02]; simp
  have hv : I.val = ![![1, 1, 0], ![0, 2, 1]] := rfl
  have hβ1 : 0 < 1 - β := by linarith
  -- the free items
  have hx10 : x 1 0 = 0 := by
    by_contra hne
    have hpos : 0 < x 1 0 := lt_of_le_of_ne (hx 1 0).1 (Ne.symm hne)
    have := htop 1 0 hpos 0
    rw [hb00, hb10] at this
    nlinarith
  have hx02 : x 0 2 = 0 := by
    by_contra hne
    have hpos : 0 < x 0 2 := lt_of_le_of_ne (hx 0 2).1 (Ne.symm hne)
    have := htop 0 2 hpos 1
    rw [hb12, hb02] at this
    nlinarith
  have hx00 : x 0 0 = 1 := by have := hsum 0; rw [Fin.sum_univ_two, hx10] at this; linarith
  have hx12 : x 1 2 = 1 := by have := hsum 2; rw [Fin.sum_univ_two, hx02] at this; linarith
  have hx11 : x 1 1 = 1 - x 0 1 := by have := hsum 1; rw [Fin.sum_univ_two] at this; linarith
  set a := x 0 1 with hadef
  have hxa := hx 0 1
  -- closed forms
  have rosA : (1 - β) * (a * (2 * m 1)) ≤ 1 + a := by
    have h := hros 0
    simp only [Fin.sum_univ_three, hx00, hx02, h00, h01, h02, hv] at h
    simp at h; linarith
  have rosB : (1 - β) * ((1 - a) * m 0) ≤ 2 * (1 - a) + 1 := by
    have h := hros 1
    simp only [Fin.sum_univ_three, hx10, hx11, hx12, h10, h11, h12, hv] at h
    simp at h; linarith
  have paceA : m 0 ≠ 4 → 1 + a ≤ (1 + β) * (a * (2 * m 1)) := by
    intro hne
    have h := hpace 0 (by rw [hM]; exact hne)
    simp only [Fin.sum_univ_three, hx00, hx02, h00, h01, h02, hv] at h
    simp at h; linarith
  have paceB : m 1 ≠ 4 → 2 * (1 - a) + 1 ≤ (1 + β) * ((1 - a) * m 0) := by
    intro hne
    have h := hpace 1 (by rw [hM]; exact hne)
    simp only [Fin.sum_univ_three, hx10, hx11, hx12, h10, h11, h12, hv] at h
    simp at h; linarith
  -- both autobidders win part of item 1
  have hapos : 0 < a := by
    rcases lt_or_eq_of_le hxa.1 with h | h
    · exact h
    · exfalso
      have h' : a = 0 := by rw [hadef, ← h]
      rw [h'] at paceA rosB
      by_cases h4 : m 0 = 4
      · rw [h4] at rosB; nlinarith
      · have := paceA h4; linarith
  have hbpos : 0 < 1 - a := by
    rcases lt_or_eq_of_le hxa.2 with h | h
    · linarith
    · exfalso
      have htA := htop 0 1 hapos 1
      rw [hb01, hb11] at htA
      have h' : a = 1 := by rw [hadef, h]
      rw [h'] at paceB
      by_cases h4 : m 1 = 4
      · rw [h4] at htA; nlinarith
      · have := paceB h4; linarith
  have tA := htop 0 1 hapos 1
  rw [hb01, hb11] at tA
  have tB := htop 1 1 (by rw [hx11]; exact hbpos) 0
  rw [hb01, hb11] at tB
  -- neither multiplier is capped
  have hm0 : m 0 ≠ 4 := by
    intro h4
    rw [h4] at tB rosB
    have hm1 : m 1 ≠ 4 := by intro h; rw [h] at tB; nlinarith
    have pB := paceB hm1
    rw [h4] at pB
    have hb2 : (1 - a) * (2 - 4 * β) ≤ 1 := by linarith
    have hP : (1 - β) * 4 ≤ 2 * m 1 := by linarith
    have hA1 : (1 - β) * (a * ((1 - β) * 4)) ≤ 1 + a := by
      have := mul_le_mul_of_nonneg_left hP hapos.le
      have := mul_le_mul_of_nonneg_left this hβ1.le
      linarith
    have hbb : (1 - a) * (9 / 5) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (show (9:ℝ) / 5 ≤ 2 - 4 * β by linarith) hbpos.le
      linarith
    have h19 : (361 : ℝ) / 100 ≤ 4 * (1 - β) ^ 2 := by nlinarith
    have haa : a * (361 / 100) ≤ 1 + a := by
      have := mul_le_mul_of_nonneg_left h19 hapos.le
      have e : (1 - β) * (a * ((1 - β) * 4)) = a * (4 * (1 - β) ^ 2) := by ring
      linarith
    linarith
  have hm1 : m 1 ≠ 4 := by
    intro h4; rw [h4] at tA; linarith
  have pA := paceA hm0
  have pB := paceB hm1
  have hgt : 2 < m 0 := by
    by_contra hle
    rw [not_lt] at hle
    have k1 : (1 - a) * m 0 ≤ (1 - a) * 2 := mul_le_mul_of_nonneg_left hle hbpos.le
    have k2 : (1 + β) * ((1 - a) * m 0) ≤ (1 + β) * ((1 - a) * 2) :=
      mul_le_mul_of_nonneg_left k1 (by linarith)
    have k3 : β * (1 - a) ≤ β * 1 := mul_le_mul_of_nonneg_left (by linarith) hβ0.le
    linarith
  exact ias_core β a (m 0) (m 1) hβ0 hβ ha (by rw [← hadef] at hxa; exact hxa) hapos hbpos hβ1 tA tB rosA rosB pA pB hgt
