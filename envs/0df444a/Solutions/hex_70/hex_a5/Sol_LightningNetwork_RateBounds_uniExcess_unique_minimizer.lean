-- Prove2me | solution 1 for LightningNetwork.RateBounds.uniExcess_unique_minimizer
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:14.188865+00:00
-- url     : https://prove2.me/submissions/dc24db12-3b41-4159-b743-2ad41aaecb90

import Mathlib
import Definitions.hex_e3.hex_f6.Def_LightningNetwork_RateBounds_uniExcess

open LightningNetwork.RateBounds

private lemma excess_deriv (κ B C m : ℝ) (hκ : 0 < κ) (hm : 0 < m) :
    HasDerivAt (uniExcess κ B C) (B * κ / (2 - 2 * Real.cosh (κ * m)) + 1) m := by
  have hn : Real.exp (κ * m) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hκ hm))).ne'
  have hid : 2 - 2 * Real.cosh (κ * m) =
      -((Real.exp (κ * m) - 1) ^ 2) / Real.exp (κ * m) := by
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp
    ring
  have hd := ((hasDerivAt_id' m).const_mul κ).exp.sub_const 1
  have hq := (hasDerivAt_const m B).fun_div hd hn
  rw [hid, div_div_eq_mul_div, div_neg]
  convert! (hq.const_add (C / (1 - Real.exp κ))).add (hasDerivAt_id' m) using 1
  ring

private lemma excess_deriv_strictMono (κ B : ℝ) (hκ : 0 < κ) (hB : 0 < B) :
    StrictMonoOn (fun m => B * κ / (2 - 2 * Real.cosh (κ * m)) + 1) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hcos := Real.cosh_strictMonoOn
    (Set.mem_Ici.mpr (mul_pos hκ hx).le) (Set.mem_Ici.mpr (mul_pos hκ hy).le)
    (mul_lt_mul_of_pos_left hxy hκ)
  have hneg : 2 - 2 * Real.cosh (κ * x) < 0 := by
    linarith only [Real.one_lt_cosh.mpr (mul_pos hκ hx).ne']
  have hlt : 2 - 2 * Real.cosh (κ * y) < 2 - 2 * Real.cosh (κ * x) := by
    linarith only [hcos]
  dsimp only
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact add_lt_add_left (mul_lt_mul_of_pos_left
    ((inv_lt_inv_of_neg hneg (hlt.trans hneg)).mpr hlt) (mul_pos hB hκ)) _

theorem solution (κ B C : ℝ) (hB : 0 < B) (hκ : 0 < κ) :
    let mhat := Real.arcosh (B * κ / 2 + 1) / κ
    (∀ m : ℝ, 0 < m →
        HasDerivAt (uniExcess κ B C) (B * κ / (2 - 2 * Real.cosh (κ * m)) + 1) m) ∧
      0 < mhat ∧
      B * κ / (2 - 2 * Real.cosh (κ * mhat)) + 1 = 0 ∧
      (∀ m : ℝ, 0 < m → m ≠ mhat → uniExcess κ B C mhat < uniExcess κ B C m) ∧
      uniExcess κ B C mhat = C / (1 - Real.exp κ)
        + 2 * B / (B * κ + Real.sqrt (B * κ * (B * κ + 4)))
        + Real.arcosh (B * κ / 2 + 1) / κ := by
  intro mhat
  let D := fun m => B * κ / (2 - 2 * Real.cosh (κ * m)) + 1
  have hder : ∀ m, 0 < m → HasDerivAt (uniExcess κ B C) (D m) m :=
    fun m hm => excess_deriv κ B C m hκ hm
  have hu : 1 < B * κ / 2 + 1 := lt_add_of_pos_left _ (by positivity)
  have hp : 0 < mhat := div_pos (Real.arcosh_pos hu) hκ
  have he : κ * mhat = Real.arcosh (B * κ / 2 + 1) := mul_div_cancel₀ _ hκ.ne'
  have hz : D mhat = 0 := by
    dsimp only [D]
    rw [he, Real.cosh_arcosh hu.le, show 2 - 2 * (B * κ / 2 + 1) = -(B * κ) by ring,
      div_neg, div_self (mul_pos hB hκ).ne']
    norm_num
  refine ⟨hder, hp, hz, ?_, ?_⟩
  · have hmono : StrictMonoOn D (Set.Ioi 0) := excess_deriv_strictMono κ B hκ hB
    have mvt (a b : ℝ) (ha : 0 < a) (hab : a < b) :
        ∃ c ∈ Set.Ioo a b, D c = (uniExcess κ B C b - uniExcess κ B C a) / (b - a) :=
      exists_hasDerivAt_eq_slope _ D hab
        (fun x hx => (hder x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => hder x (ha.trans hx.1))
    intro m hm hne
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨c, hc, hs⟩ := mvt m mhat hm h
      have hsign := hmono (Set.mem_Ioi.mpr (hm.trans hc.1)) (Set.mem_Ioi.mpr hp) hc.2
      rw [hs, hz, div_lt_iff₀ (sub_pos.mpr h), zero_mul] at hsign
      exact sub_neg.mp hsign
    · obtain ⟨c, hc, hs⟩ := mvt mhat m hp h
      have hsign := hmono (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr (hp.trans hc.1)) hc.1
      rw [hs, hz, lt_div_iff₀ (sub_pos.mpr h), zero_mul] at hsign
      exact sub_pos.mp hsign
  · have hs : Real.sqrt ((B * κ / 2 + 1) ^ 2 - 1) =
        Real.sqrt (B * κ * (B * κ + 4)) / 2 := by
      rw [show (B * κ / 2 + 1) ^ 2 - 1 = B * κ * (B * κ + 4) / 2 ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    unfold uniExcess
    rw [he, Real.exp_arcosh hu.le, hs, show B * κ / 2 + 1 +
      Real.sqrt (B * κ * (B * κ + 4)) / 2 - 1 =
      (B * κ + Real.sqrt (B * κ * (B * κ + 4))) / 2 by ring,
      div_div_eq_mul_div, mul_comm B 2]
