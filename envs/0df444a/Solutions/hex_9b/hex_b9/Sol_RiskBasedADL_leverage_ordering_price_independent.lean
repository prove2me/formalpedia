-- Prove2me | solution 1 for RiskBasedADL.leverage_ordering_price_independent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:16:48.393696+00:00
-- url     : https://prove2.me/submissions/d8a9474b-bc16-4b6d-987f-428531942b52

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset

open RiskBasedADL in
theorem solution {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    (i j : Fin n) (p p' : ℝ) (hp : 0 < p) (hp' : 0 < p')
    (hip : 0 < M.EAt i p) (hjp : 0 < M.EAt j p) (hip' : 0 < M.EAt i p') (hjp' : 0 < M.EAt j p') :
    M.levAt j p ≤ M.levAt i p ↔ M.levAt j p' ≤ M.levAt i p' := by
  have key : ∀ r : ℝ, 0 < r → 0 < M.EAt i r → 0 < M.EAt j r →
      (M.levAt j r ≤ M.levAt i r ↔
        0 ≤ M.q i * M.q j * (M.pe j - M.pe i) + M.q i * M.m j - M.q j * M.m i) := by
    intro r hr hi hj
    unfold SingleAssetModel.levAt
    rw [div_le_div_iff₀ hj hi]
    have hid : r * M.q j * M.EAt i r - r * M.q i * M.EAt j r =
        -r * (M.q i * M.q j * (M.pe j - M.pe i) + M.q i * M.m j - M.q j * M.m i) := by
      unfold SingleAssetModel.EAt; ring
    constructor
    · intro h
      have : -r * (M.q i * M.q j * (M.pe j - M.pe i) + M.q i * M.m j - M.q j * M.m i) ≤ 0 := by
        rw [← hid]; linarith
      by_contra hc; push Not at hc
      have : r * (M.q i * M.q j * (M.pe j - M.pe i) + M.q i * M.m j - M.q j * M.m i) < 0 :=
        mul_neg_of_pos_of_neg hr hc
      linarith
    · intro h
      have : 0 ≤ r * (M.q i * M.q j * (M.pe j - M.pe i) + M.q i * M.m j - M.q j * M.m i) :=
        mul_nonneg hr.le h
      linarith
  rw [key p hp hip hjp, key p' hp' hip' hjp']
