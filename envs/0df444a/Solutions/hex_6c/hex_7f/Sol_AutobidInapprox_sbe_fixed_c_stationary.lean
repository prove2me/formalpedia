-- Prove2me | solution 1 for AutobidInapprox.sbe_fixed_c_stationary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:11:52.499398+00:00
-- url     : https://prove2.me/submissions/52765fc4-3cc0-4214-bb77-56ba30070285

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_25.hex_d5.Thm_AutobidInapprox_sbe_msafe

noncomputable section
open Classical
open AutobidInapprox

namespace SBFC

def PI (ε : ℝ) : Instance (Fin 2) (Fin 2) :=
  { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }

theorem hho (ε : ℝ) (m : Fin 2 → ℝ) (i j : Fin 2) :
    (PI ε).highestOther m i j = max ((PI ε).bid m (1 - i) j) 0 := by
  unfold Instance.highestOther
  fin_cases i
  · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
      ext a; fin_cases a <;> simp
    show Finset.fold max 0 (fun i' => (PI ε).bid m i' j)
      (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
    rw [this, Finset.fold_singleton]; rfl
  · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
      ext a; fin_cases a <;> simp
    show Finset.fold max 0 (fun i' => (PI ε).bid m i' j)
      (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
    rw [this, Finset.fold_singleton]; rfl

theorem sum_const_Icc (τ : ℕ) (a : ℝ) : ∑ _t ∈ Finset.Icc 1 τ, a = τ * a := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp

theorem ratio_const (ε : ℝ) (mb : Fin 2 → ℝ) (xb : Fin 2 → Fin 2 → ℝ) (i : Fin 2) (τ : ℕ) :
    (PI ε).ratio (fun _ => mb) (fun _ => xb) i τ =
      ENNReal.ofReal (τ * ∑ j, xb i j * (PI ε).val i j) /
        ENNReal.ofReal (τ * ∑ j, xb i j * (PI ε).highestOther mb i j) := by
  unfold Instance.ratio Instance.cumValue Instance.cumPayment
  rw [sum_const_Icc, sum_const_Icc]

end SBFC

open SBFC

theorem solution (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (c μ α : ℝ) (hc : 0 < c)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hμc : μ < c * ε / (1 + c * ε)) (T : ℕ) (hT : 2 ≤ T)
    (hαT : α * T < (T : ℝ) - 1) (mb : Fin 2 → ℝ) (xb : Fin 2 → Fin 2 → ℝ) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
    I.IsSecondPriceSeq T 0 (fun _ => mb) (fun _ => xb) →
    (∀ i, I.msafe μ i ≤ mb i) →
    (∀ s : ℝ, 0 < s → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
      α * (T : ℝ) < (t₂ : ℝ) - t₁ →
      (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
        ENNReal.ofReal (1 + s) ≤ I.ratio (fun _ => mb) (fun _ => xb) i τ) →
      min I.M ((1 + c * s) * I.msafe μ i) ≤
        (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, (fun _ : ℕ => mb) τ i) →
    I.welfare xb = 1 + ε := by
  intro I hseq hsafe h3
  obtain ⟨hms0, -, -⟩ := sbe_msafe ε hε hε1 μ
  change (PI ε).msafe μ 0 = (1 - μ) / ε at hms0
  change (PI ε).IsSecondPriceSeq T 0 (fun _ => mb) (fun _ => xb) at hseq
  change ∀ s : ℝ, 0 < s → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
      α * (T : ℝ) < (t₂ : ℝ) - t₁ →
      (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
        ENNReal.ofReal (1 + s) ≤ (PI ε).ratio (fun _ => mb) (fun _ => xb) i τ) →
      min (PI ε).M ((1 + c * s) * (PI ε).msafe μ i) ≤
        (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, (fun _ : ℕ => mb) τ i at h3
  show (PI ε).welfare xb = 1 + ε
  have hTr : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  obtain ⟨hm, hx, htop, hsum⟩ := hseq.2.1 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
  beta_reduce at hm hx htop hsum
  -- per-round RoS from the time-average one
  have hros : ∀ i, ∑ j, xb i j * (PI ε).highestOther mb i j ≤ ∑ j, xb i j * (PI ε).val i j := by
    intro i
    have h := hseq.2.2 i
    simp only [sum_const_Icc] at h
    have : (1 / (T : ℝ)) * (T * ∑ j, xb i j * (PI ε).val i j) = ∑ j, xb i j * (PI ε).val i j := by
      field_simp
    have h' : (1 / (T : ℝ)) * (T * ∑ j, xb i j * (PI ε).highestOther mb i j) =
        ∑ j, xb i j * (PI ε).highestOther mb i j := by field_simp
    linarith
  -- window average of a constant
  have havg : (1 / ((T : ℝ) - ((1 : ℕ) : ℝ))) * ∑ τ ∈ Finset.Icc (1 + 1) T, (fun _ : ℕ => mb) τ 0
      = mb 0 := by
    have hcard : ((Finset.Icc (1 + 1) T).card : ℝ) = (T : ℝ) - 1 := by
      rw [Nat.card_Icc]; rw [show T + 1 - (1 + 1) = T - 1 by omega, Nat.cast_sub (by omega)]
      simp
    have hne : (T : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ T := by exact_mod_cast hT
      linarith
    rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_one, one_div, ← mul_assoc,
      inv_mul_cancel₀ hne, one_mul]
  have hwin : α * (T : ℝ) < (T : ℝ) - ((1 : ℕ) : ℝ) := by simpa using hαT
  have h1T : (1 : ℕ) ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  have hTT : T ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  have hM : (PI ε).M = 2 / ε := rfl
  -- item 0 goes to bidder 0
  have x10 : xb 1 0 = 0 := by
    by_contra hne
    have hpos : 0 < xb 1 0 := lt_of_le_of_ne (hx 1 0).1 (Ne.symm hne)
    have := htop 1 0 hpos 0
    simp [Instance.bid, PI] at this
    linarith [(hm 0).1]
  have hs0 := hsum 0
  have hs1 := hsum 1
  simp only [Fin.sum_univ_two] at hs0 hs1
  have x00 : xb 0 0 = 1 := by linarith
  have hwel : (PI ε).welfare xb = 1 + xb 0 1 * ε + xb 1 1 := by
    simp [Instance.welfare, Fin.sum_univ_two, PI, x00, x10]
  rw [hwel]
  by_contra hne
  have hθ1 : xb 0 1 < 1 := by
    rcases lt_or_eq_of_le (hx 0 1).2 with h | h
    · exact h
    · exfalso; apply hne; rw [h, show xb 1 1 = 0 by linarith]; ring
  have x11pos : 0 < xb 1 1 := by linarith
  -- bidder 1 top on item 1
  have t1 := htop 1 1 x11pos 0
  simp [Instance.bid, PI] at t1
  -- RoS of bidder 1: mb 0 * ε ≤ 1
  have r1 := hros 1
  simp only [Fin.sum_univ_two, hho] at r1
  simp [Instance.bid, PI, x10] at r1
  have hb1 : mb 0 * ε ≤ 1 := by
    have : xb 1 1 * max (mb 0 * ε) 0 ≤ xb 1 1 * 1 := by linarith
    exact (le_max_left _ _).trans (le_of_mul_le_mul_left this x11pos)
  rcases eq_or_lt_of_le (hx 0 1).1 with hθ0 | hθ0
  · -- θ = 0: bidder 0 pays nothing, ratio = ⊤, so its multiplier is forced to M
    have hθ : xb 0 1 = 0 := hθ0.symm
    set s : ℝ := 2 / (c * (1 - μ)) with hsdef
    have hs : 0 < s := by rw [hsdef]; apply div_pos (by norm_num); apply mul_pos hc; linarith
    have hr : ∀ τ ∈ Finset.Icc 1 (T - 1),
        ENNReal.ofReal (1 + s) ≤ (PI ε).ratio (fun _ => mb) (fun _ => xb) 0 τ := by
      intro τ hτ
      have hτ1 : (1 : ℝ) ≤ τ := by exact_mod_cast (Finset.mem_Icc.1 hτ).1
      rw [ratio_const]
      have hP : ∑ j, xb 0 j * (PI ε).highestOther mb 0 j = 0 := by
        simp only [Fin.sum_univ_two, hho]; simp [Instance.bid, PI, hθ]
      have hV : ∑ j, xb 0 j * (PI ε).val 0 j = 1 := by
        simp [Fin.sum_univ_two, PI, x00, hθ]
      rw [hP, hV, mul_zero, ENNReal.ofReal_zero, mul_one,
        ENNReal.div_zero (by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith)]
      exact le_top
    have := h3 s hs 0 1 h1T T hTT hwin hr
    rw [havg, hms0, hM] at this
    have hbig : 2 / ε ≤ (1 + c * s) * ((1 - μ) / ε) := by
      rw [show (1 + c * s) * ((1 - μ) / ε) = ((1 + c * s) * (1 - μ)) / ε by ring]
      apply div_le_div_of_nonneg_right _ hε.le
      have : c * s * (1 - μ) = 2 := by
        have h1μ : (1 - μ) ≠ 0 := by linarith
        rw [hsdef]; field_simp
      nlinarith
    rw [min_eq_left hbig] at this
    have : 2 ≤ mb 0 * ε := by rw [div_le_iff₀ hε] at this; linarith
    linarith
  · -- 0 < θ < 1: tie at bid 1
    have t0 := htop 0 1 hθ0 1
    simp [Instance.bid, PI] at t0
    have hm1 : 1 ≤ mb 1 := (hm 1).1
    have he1 : mb 1 = 1 := by linarith
    have he0 : mb 0 * ε = 1 := by linarith
    have hr : ∀ τ ∈ Finset.Icc 1 (T - 1),
        ENNReal.ofReal (1 + ε) ≤ (PI ε).ratio (fun _ => mb) (fun _ => xb) 0 τ := by
      intro τ hτ
      have hτ1 : (1 : ℝ) ≤ τ := by exact_mod_cast (Finset.mem_Icc.1 hτ).1
      rw [ratio_const]
      have hP : ∑ j, xb 0 j * (PI ε).highestOther mb 0 j = xb 0 1 := by
        simp only [Fin.sum_univ_two, hho]; simp [Instance.bid, PI, he1]
      have hV : ∑ j, xb 0 j * (PI ε).val 0 j = 1 + xb 0 1 * ε := by
        simp [Fin.sum_univ_two, PI, x00]
      rw [hP, hV, ← ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have := h3 ε hε 0 1 h1T T hTT hwin hr
    rw [havg, hms0, hM] at this
    have hmb0 : mb 0 = 1 / ε := by field_simp; linarith
    rw [hmb0] at this
    have hk : 1 < (1 + c * ε) * (1 - μ) := by
      rw [lt_div_iff₀ (by positivity)] at hμc
      nlinarith
    have hgt : 1 / ε < (1 + c * ε) * ((1 - μ) / ε) := by
      rw [show (1 + c * ε) * ((1 - μ) / ε) = ((1 + c * ε) * (1 - μ)) / ε by ring]
      exact div_lt_div_of_pos_right hk hε
    have h2 : 1 / ε < 2 / ε := div_lt_div_of_pos_right (by norm_num) hε
    have := lt_min h2 hgt
    linarith
