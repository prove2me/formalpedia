-- Prove2me | solution 1 for AlmostLinSubsetSum.Main.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T14:12:00.023527+00:00
-- url     : https://prove2.me/submissions/d13fef6a-cb92-4082-8dea-d2daa24f8ff0

import Definitions.hex_66.hex_8f.Def_AlmostLinSubsetSum_Main_Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval

set_option autoImplicit false

open AlmostLinSubsetSum.Main Filter Asymptotics

private theorem latticeCount_box_nat {d : ℕ} (q : Fin d → ℕ) (t : ℕ) (ht : 1 ≤ t) :
    latticeCount (dilate (t : ℝ) (box (fun j => (q j : ℝ)))) = ∏ j, (2 * t * q j + 1) := by
  classical
  have htR : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  let intervals (j : Fin d) := Finset.Icc (-((t * q j : ℕ) : ℤ)) ((t * q j : ℕ) : ℤ)
  let points := Fintype.piFinset intervals
  have heq : {z : Fin d → ℤ | toReal z ∈ dilate (t : ℝ) (box (fun j => (q j : ℝ)))} =
      (points : Set (Fin d → ℤ)) := by
    ext z
    change (toReal z ∈ dilate (t : ℝ) (box (fun j => (q j : ℝ)))) ↔ z ∈ points
    simp only [points, Fintype.mem_piFinset, intervals, Finset.mem_Icc, ← abs_le]
    constructor
    · rintro ⟨x, hx, hxz⟩ j
      have h := congrFun hxz j
      change (t : ℝ) * x j = (z j : ℝ) at h
      have hbound : |(z j : ℝ)| ≤ ((t * q j : ℕ) : ℝ) := by
        rw [← h, abs_mul, abs_of_nonneg htR.le, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (hx j) htR.le
      exact_mod_cast hbound
    · intro hz
      refine ⟨fun j => (z j : ℝ) / t, ?_, ?_⟩
      · intro j
        have hbound : |(z j : ℝ)| ≤ ((t * q j : ℕ) : ℝ) := by exact_mod_cast hz j
        rw [abs_div, abs_of_nonneg htR.le]
        apply (div_le_iff₀ htR).2
        simpa [mul_comm] using hbound
      · ext j
        change (t : ℝ) * ((z j : ℝ) / t) = (z j : ℝ)
        field_simp
  rw [latticeCount, heq, Set.ncard_coe_finset, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ => ?_
  dsimp [intervals]
  rw [Int.card_Icc, mul_assoc]
  omega

private theorem logCubeBound (δ : ℝ) (hδ : 0 < δ) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ w ≥ W, 3 ≤ Real.logb 2 w ^ 3 ∧
      Real.logb 2 w ^ 3 ≤ w ^ δ / 2 := by
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall := (isLittleO_log_rpow_rpow_atTop 3 hδ).bound
    (show 0 < Real.log 2 ^ 3 / 2 by positivity)
  have hb : ∀ᶠ w : ℝ in atTop, 2 ≤ Real.logb 2 w :=
    (tendsto_atTop.mp (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2))) 2
  have hev : ∀ᶠ w : ℝ in atTop,
      1 ≤ w ∧ 3 ≤ Real.logb 2 w ^ 3 ∧ Real.logb 2 w ^ 3 ≤ w ^ δ / 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hb, hsmall] with w hw hlarge hsm
    have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw
    have hl : 0 ≤ Real.log w := Real.log_nonneg hw
    have hsm' : Real.log w ^ (3 : ℕ) ≤ Real.log 2 ^ 3 / 2 * w ^ δ := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _), Real.norm_of_nonneg (Real.rpow_nonneg hw0.le _)] at hsm
      simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hsm
    refine ⟨hw, (by norm_num : (3 : ℝ) ≤ 2 ^ (3 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hlarge _), ?_⟩
    rw [Real.logb, div_pow, div_le_iff₀ (pow_pos hlog _)]
    calc
      Real.log w ^ 3 ≤ Real.log 2 ^ 3 / 2 * w ^ δ := hsm'
      _ = w ^ δ / 2 * Real.log 2 ^ 3 := by ring
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  exact ⟨max 1 T, le_max_left _ _, fun w hw => (hT w ((le_max_right _ _).trans hw)).2⟩


theorem solution :
    ∀ d : ℕ, 1 ≤ d → ∀ δ : ℝ, 0 < δ →
    ∃ τ₀ : ℝ, ∀ τstar : ℝ, τ₀ ≤ τstar →
    ∀ (q : Fin d → ℕ), (∀ j, 1 ≤ q j) →
    ∀ τ : ℕ, 1 ≤ τ →
      τstar ≤ (τ : ℝ) →
      ((latticeCount (dilate (τ : ℝ) (box (fun j => (q j : ℝ)))) : ℕ) : ℝ) ^ (2 * δ) ≤ (τ : ℝ) →
      τstar ^ δ ≤ ((latticeCount (dilate (τ : ℝ) (box (fun j => (q j : ℝ)))) : ℕ) : ℝ) ^ δ ∧
      ((latticeCount (dilate (τ : ℝ) (box (fun j => (q j : ℝ)))) : ℕ) : ℝ) ^ δ ≤
        (⌊(τ : ℝ) / (Real.logb 2
          (latticeCount (dilate (τ : ℝ) (box (fun j => (q j : ℝ)))) : ℝ)) ^ 3⌋₊ : ℝ) ∧
      ⌊(τ : ℝ) / (Real.logb 2
          (latticeCount (dilate (τ : ℝ) (box (fun j => (q j : ℝ)))) : ℝ)) ^ 3⌋₊ ≤ τ ∧
      (⌊(τ : ℝ) / (Real.logb 2
          (latticeCount (dilate (τ : ℝ) (box (fun j => (q j : ℝ)))) : ℝ)) ^ 3⌋₊) ^ d *
          latticeCount (box (fun j => (q j : ℝ))) ≤
        latticeCount (dilate (τ : ℝ) (box (fun j => (q j : ℝ)))) := by
  intro d hd δ hδ
  obtain ⟨W, hW, hlog⟩ := logCubeBound δ hδ
  refine ⟨W, ?_⟩
  intro τstar hτstar q hq τ hτ hτlarge hscale
  let w : ℝ := latticeCount (dilate (τ : ℝ) (box (fun j => (q j : ℝ))))
  let h : ℕ := ⌊(τ : ℝ) / (Real.logb 2 w) ^ 3⌋₊
  have hwNat := latticeCount_box_nat q τ hτ
  have hQ : latticeCount (box (fun j => (q j : ℝ))) = ∏ j, (2 * q j + 1) := by
    have hh := latticeCount_box_nat q 1 le_rfl
    simpa [dilate] using hh
  have hτw : (τ : ℝ) ≤ w := by
    dsimp [w]
    rw [hwNat]
    let j : Fin d := ⟨0, by omega⟩
    exact_mod_cast (show τ ≤ ∏ j, (2 * τ * q j + 1) from
      (by have := hq j; nlinarith : τ ≤ 2 * τ * q j + 1).trans
        (Finset.single_le_prod' (f := fun i => 2 * τ * q i + 1)
          (fun i _ => by omega) (Finset.mem_univ j)))
  have hw1 : 1 ≤ w := hW.trans (hτstar.trans (hτlarge.trans hτw))
  have hw0 : 0 < w := zero_lt_one.trans_le hw1
  obtain ⟨hlog3, hlogp⟩ := hlog w (hτstar.trans (hτlarge.trans hτw))
  have hlog0 : 0 < Real.logb 2 w ^ 3 := by linarith
  have hp : 1 ≤ w ^ δ := Real.one_le_rpow hw1 hδ.le
  have hhLow : w ^ δ ≤ (h : ℝ) := by
    have hpower : w ^ (2 * δ) = (w ^ δ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hw0.le]
      norm_num [mul_comm]
    have hmul := mul_le_mul_of_nonneg_right hlogp (show 0 ≤ 2 * w ^ δ by positivity)
    have hupper := hscale
    change w ^ (2 * δ) ≤ (τ : ℝ) at hupper
    rw [hpower] at hupper
    have hbefore : 2 * w ^ δ ≤ (τ : ℝ) / (Real.logb 2 w) ^ 3 := by
      apply (le_div_iff₀ hlog0).2
      nlinarith
    have hfloor := Nat.sub_one_lt_floor ((τ : ℝ) / (Real.logb 2 w) ^ 3)
    change (τ : ℝ) / (Real.logb 2 w) ^ 3 - 1 < (h : ℝ) at hfloor
    linarith
  have hh3 : 3 * (h : ℝ) ≤ (τ : ℝ) := by
    have hh := Nat.floor_le (show 0 ≤ (τ : ℝ) / (Real.logb 2 w) ^ 3 by positivity)
    change (h : ℝ) ≤ (τ : ℝ) / (Real.logb 2 w) ^ 3 at hh
    calc
      3 * (h : ℝ) ≤ (Real.logb 2 w) ^ 3 * (h : ℝ) := by gcongr
      _ ≤ (τ : ℝ) := by simpa [mul_comm] using (le_div_iff₀ hlog0).mp hh
  have hh3Nat : 3 * h ≤ τ := by exact_mod_cast hh3
  change τstar ^ δ ≤ w ^ δ ∧ w ^ δ ≤ (h : ℝ) ∧ h ≤ τ ∧
    h ^ d * latticeCount (box (fun j => (q j : ℝ))) ≤ _
  refine ⟨Real.rpow_le_rpow (hW.trans hτstar |>.trans' zero_le_one) (hτlarge.trans hτw) hδ.le,
    hhLow, by omega, ?_⟩
  have hhProd : (∏ _j : Fin d, h) = h ^ d := by simp
  rw [hQ, hwNat, ← hhProd, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro j _
  have hj := hq j
  calc
    h * (2 * q j + 1) ≤ (3 * h) * q j := by nlinarith
    _ ≤ (2 * τ) * q j + 1 := (Nat.mul_le_mul_right _ hh3Nat).trans (by nlinarith)

