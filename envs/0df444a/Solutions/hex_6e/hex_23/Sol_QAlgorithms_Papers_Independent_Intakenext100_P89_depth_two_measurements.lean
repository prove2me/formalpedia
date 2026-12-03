-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P89.depth_two_measurements
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:19:34.496505+00:00
-- url     : https://prove2.me/submissions/b1fea680-eb0d-49a2-99da-9f35aea1400c

import Definitions.hex_08.hex_59.Def_QAlgorithms_Papers_Independent_Intakenext100_P89

set_option autoImplicit false

open scoped BigOperators
open QAlgorithms.Papers.Independent.Intakenext100.P89

private theorem p2m_sum_total {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] (w : A → ℝ) :
    (∑ z : ι → A, ∏ i, w (z i)) = (∑ a, w a) ^ Fintype.card ι := by
  rw [← Fintype.prod_sum]
  simp

private theorem p2m_sum_all {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] (w : A → ℝ) (P : A → Prop) [DecidablePred P] :
    (∑ z : ι → A, if (∀ i, P (z i)) then ∏ i, w (z i) else 0) =
      (∑ a, if P a then w a else 0) ^ Fintype.card ι := by
  classical
  simp_rw [← Fintype.prod_ite_zero]
  exact p2m_sum_total (fun a => if P a then w a else 0)

private theorem p2m_sum_complement {A : Type*} [Fintype A]
    (w : A → ℝ) (P : A → Prop) [DecidablePred P] :
    (∑ a, if ¬ P a then w a else 0) =
      (∑ a, w a) - ∑ a, if P a then w a else 0 := by
  classical
  apply eq_sub_iff_add_eq.mpr
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : P a <;> simp [h]

private theorem p2m_sum_exists {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] (w : A → ℝ) (P : A → Prop) [DecidablePred P] :
    (∑ z : ι → A, if (∃ i, P (z i)) then ∏ i, w (z i) else 0) =
      (∑ a, w a) ^ Fintype.card ι -
        ((∑ a, w a) - ∑ a, if P a then w a else 0) ^ Fintype.card ι := by
  classical
  calc
    _ = (∑ z : ι → A, ∏ i, w (z i)) -
        ∑ z : ι → A, if (∀ i, ¬ P (z i)) then ∏ i, w (z i) else 0 := by
      simpa only [not_forall, not_not] using
        (p2m_sum_complement (fun z : ι → A => ∏ i, w (z i))
          (fun z => ∀ i, ¬ P (z i)))
    _ = _ := by
      rw [p2m_sum_total, p2m_sum_all (ι := ι) w (fun a => ¬ P a),
        p2m_sum_complement w P]

theorem solution (b0 b1 : ℕ) (hb0 : 0 < b0) (hb1 : 0 < b1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    depthTwoLogicalXSuccess b0 b1 p = 1 - (1 - p ^ (b1 + 1)) ^ b0 ∧
    logicalZ b0 b1 p = (1 - (1 - p) ^ (b1 + 1)) ^ b0 := by
  classical
  let w : Bool → ℝ := QAlgorithms.Papers.Independent.Information100.P56.bernoulli p
  let W : (Fin (b1 + 1) → Bool) → ℝ := fun z => ∏ j, w (z j)
  have hw : (∑ b : Bool, w b) = 1 := by
    simp [w, QAlgorithms.Papers.Independent.Information100.P56.bernoulli,
      Fintype.sum_bool]
  have htrue : (∑ b : Bool, if b = true then w b else 0) = p := by
    simp [w, QAlgorithms.Papers.Independent.Information100.P56.bernoulli,
      Fintype.sum_bool]
  have hW : (∑ z : Fin (b1 + 1) → Bool, W z) = 1 := by
    change (∑ z : Fin (b1 + 1) → Bool, ∏ j, w (z j)) = 1
    rw [p2m_sum_total, hw]
    simp
  have hAll : (∑ z : Fin (b1 + 1) → Bool,
      if (∀ j, z j = true) then W z else 0) = p ^ (b1 + 1) := by
    have h := p2m_sum_all (ι := Fin (b1 + 1)) w (fun b : Bool => b = true)
    rw [htrue, Fintype.card_fin] at h
    apply Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro z hz
    by_cases hzall : ∀ j, z j = true <;> simp [W, hzall]
  have hAny : (∑ z : Fin (b1 + 1) → Bool,
      if (∃ j, z j = true) then W z else 0) = 1 - (1 - p) ^ (b1 + 1) := by
    have h := p2m_sum_exists (ι := Fin (b1 + 1)) w (fun b : Bool => b = true)
    rw [hw, htrue, Fintype.card_fin, one_pow] at h
    apply Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro z hz
    by_cases hzany : ∃ j, z j = true <;> simp [W, hzany]
  constructor
  · have hX := p2m_sum_exists (ι := Fin b0) W
      (fun z : Fin (b1 + 1) → Bool => ∀ j, z j = true)
    rw [hW, hAll, Fintype.card_fin, one_pow] at hX
    apply Eq.trans ?_ hX
    unfold depthTwoLogicalXSuccess
    apply Finset.sum_congr rfl
    intro z hz
    by_cases hzX : ∃ i, ∀ j, z i j = true <;>
      simp [treeXEvent, treeWeight, W, w, hzX]
  · have hZ := p2m_sum_all (ι := Fin b0) W
      (fun z : Fin (b1 + 1) → Bool => ∃ j, z j = true)
    rw [hAny, Fintype.card_fin] at hZ
    apply Eq.trans ?_ hZ
    unfold logicalZ
    apply Finset.sum_congr rfl
    intro z hz
    by_cases hzZ : ∀ i, ∃ j, z i j = true <;>
      simp [treeZEvent, treeWeight, W, w, hzZ]
