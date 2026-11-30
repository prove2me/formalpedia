-- Prove2me | solution 1 for NullConeFocusingLoss.strict_clock_admission_from_budget
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T15:20:28.123254+00:00
-- url     : https://prove2.me/submissions/c6f3cdaf-e01c-4b8c-8c49-6b2e772466f7

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

private theorem cubic_reading_loss (low high bound : ℝ) (hl : 0 ≤ low)
    (horder : low ≤ high) (hbound : high ≤ bound) (hhalf : (1 / 2 : ℝ) ≤ bound) :
    high ^ 2 * (high - 1 / 2) - low ^ 2 * (low - 1 / 2) ≤
      (3 * bound ^ 2 - bound) * (high - low) := by
  have hh : 0 ≤ high := hl.trans horder
  have hb : low ≤ bound := horder.trans hbound
  have hlowSq := mul_le_mul_of_nonneg_right hb hl
  have hhighSq := mul_le_mul_of_nonneg_right hbound hh
  have hcrossL := mul_le_mul_of_nonneg_right hbound hl
  have hcrossH := mul_le_mul_of_nonneg_left hb hh
  have hquad : high ^ 2 + high * low + low ^ 2 ≤
      3 * bound * (high + low) / 2 := by nlinarith
  have hrow : high ^ 2 + high * low + low ^ 2 - (high + low) / 2 ≤
      3 * bound ^ 2 - bound := by
    have hmul := mul_le_mul_of_nonneg_left
      (show (high + low) / 2 ≤ bound by linarith) (show 0 ≤ 3 * bound - 1 by linarith)
    nlinarith
  calc
    high ^ 2 * (high - 1 / 2) - low ^ 2 * (low - 1 / 2) =
        (high ^ 2 + high * low + low ^ 2 - (high + low) / 2) * (high - low) := by ring
    _ ≤ (3 * bound ^ 2 - bound) * (high - low) :=
        mul_le_mul_of_nonneg_right hrow (sub_nonneg.mpr horder)

private theorem strict_start_budget (flatFloor flatLimit observed defect : ℝ)
    (hF : (1 / 2 : ℝ) ≤ flatFloor) (ha : flatFloor ≤ flatLimit)
    (hb : flatLimit ≤ 1) (hs : 0 ≤ observed) (ho : observed ≤ flatLimit)
    (hdef : flatLimit - observed ≤ flatLimit * defect) :
    flatFloor ^ 2 * (flatFloor - 1 / 2) -
        (3 * flatLimit ^ 2 - flatLimit) * flatLimit * defect ≤
      observed ^ 2 * (observed - 1 / 2) := by
  have hsq : flatFloor ^ 2 ≤ flatLimit ^ 2 :=
    pow_le_pow_left₀ (by linarith) ha 2
  have hslope : 0 ≤ 3 * flatLimit ^ 2 - flatLimit := by
    have hp : 0 ≤ flatLimit * (3 * flatLimit - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hbase := mul_le_mul hsq (sub_le_sub_right ha (1 / 2))
    (sub_nonneg.mpr hF) (sq_nonneg flatLimit)
  have hcapital := cubic_reading_loss observed flatLimit flatLimit hs ho le_rfl (hF.trans ha)
  have hpenalty := mul_le_mul_of_nonneg_left hdef hslope
  nlinarith

private theorem positive_score_norm_floor (rawNorm projected floorNorm error margin : ℝ)
    (rawNonneg : 0 ≤ rawNorm) (basePos : 0 < floorNorm) (errorNonneg : 0 ≤ error)
    (rawBound : rawNorm ≤ floorNorm)
    (transfer : rawNorm - error ≤ projected) (marginPos : 0 < margin)
    (budget : 2 * margin ≤ rawNorm ^ 2 - error ^ 2) :
    margin / floorNorm ≤ projected := by
  have hsum : 0 ≤ rawNorm + error := add_nonneg rawNonneg errorNonneg
  have hdiff : 0 < rawNorm - error := by
    have hp : 0 < (rawNorm - error) * (rawNorm + error) := by nlinarith
    exact pos_of_mul_pos_left hp hsum
  have hmul := mul_le_mul_of_nonneg_left
    (show rawNorm + error ≤ 2 * floorNorm by linarith) hdiff.le
  have hresult : margin ≤ (rawNorm - error) * floorNorm := by nlinarith
  exact ((div_le_iff₀ basePos).2 hresult).trans transfer

private theorem positive_score_mass_floor (projected capNorm margin : ℝ)
    (capPos : 0 < capNorm) (marginPos : 0 < margin)
    (normFloor : margin / capNorm ≤ projected) :
    margin ^ 2 / capNorm ^ 2 ≤ projected ^ 2 := by
  have hm := (div_pos marginPos capPos).le
  rw [← div_pow]
  exact pow_le_pow_left₀ hm normFloor 2

theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (flatFloor flatLimit : ℝ)
    (weight reading defect : ι → ℝ)
    (bareShell amplifiedShell : κ → ℝ)
    (bareTail amplifiedTail bareLoss amplifiedLoss : ℝ)
    (rawNorm movingError normBound admittedNorm margin : ℝ)
    (hfloor : (1 / 2 : ℝ) ≤ flatFloor) (horder : flatFloor ≤ flatLimit)
    (hlimit : flatLimit ≤ 1) (hweight : ∀ i, 0 ≤ weight i)
    (hreading : ∀ i, 0 ≤ reading i) (hreadingLimit : ∀ i, reading i ≤ flatLimit)
    (hdensity : ∀ i, flatLimit - reading i ≤ flatLimit * defect i)
    (hbare : bareLoss ≤ (∑ j, bareShell j) + bareTail)
    (hamplified : amplifiedLoss ≤ (∑ j, amplifiedShell j) + amplifiedTail)
    (hraw : 0 ≤ rawNorm) (herror : 0 ≤ movingError)
    (hbound : 0 < normBound) (hrawBound : rawNorm ≤ normBound)
    (htransfer : rawNorm - movingError ≤ admittedNorm) (hpositive : 0 < margin) :
    let densityLower := ∑ i, weight i *
      (flatFloor ^ 2 * (flatFloor - 1 / 2) -
        (3 * flatLimit ^ 2 - flatLimit) * flatLimit * defect i)
    let start := ∑ i, weight i * (reading i ^ 2 * (reading i - 1 / 2))
    let corrected := start - amplifiedLoss - bareLoss / 2
    margin ≤ densityLower - ((∑ j, amplifiedShell j) + amplifiedTail) -
      ((∑ j, bareShell j) + bareTail) / 2 →
    2 * corrected ≤ rawNorm ^ 2 - movingError ^ 2 →
    margin ≤ corrected ∧ margin / normBound ≤ admittedNorm ∧
      margin ^ 2 / normBound ^ 2 ≤ admittedNorm ^ 2 := by
  dsimp only
  intro hbudget hscore
  have hstart :
      (∑ i, weight i * (flatFloor ^ 2 * (flatFloor - 1 / 2) -
        (3 * flatLimit ^ 2 - flatLimit) * flatLimit * defect i)) ≤
      ∑ i, weight i * (reading i ^ 2 * (reading i - 1 / 2)) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      (strict_start_budget flatFloor flatLimit (reading i) (defect i) hfloor horder hlimit
        (hreading i) (hreadingLimit i) (hdensity i)) (hweight i)
  have hmargin : margin ≤
      (∑ i, weight i * (reading i ^ 2 * (reading i - 1 / 2))) - amplifiedLoss - bareLoss / 2 := by
    linarith only [hbudget, hstart, hbare, hamplified]
  have hnorm := positive_score_norm_floor rawNorm admittedNorm normBound movingError margin
    hraw hbound herror hrawBound htransfer hpositive (by linarith only [hscore, hmargin])
  exact ⟨hmargin, hnorm, positive_score_mass_floor admittedNorm normBound margin hbound hpositive hnorm⟩
