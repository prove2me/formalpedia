-- Prove2me | solution 1 for Kyprianou.Ch05.discountedHitClusterTrichotomyV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:35:29.995786+00:00
-- url     : https://prove2.me/submissions/372e764b-9bf5-4559-be10-912a4824d328

import Mathlib
open Filter Set Function Topology
set_option autoImplicit false
theorem solution
    (h : ℝ → ℝ) (hb : ∀ x, h x ∈ Icc (0 : ℝ) 1) (h0 : 0 < h 0)
    (R : (ℕ → ℝ) → Prop)
    (hreg : ∀ y : ℕ → ℝ, (∀ n, y n ≠ 0) → Tendsto y atTop (nhds 0) →
      R y → ∀ b : ℝ, Tendsto (fun n => h (-y n)) atTop (nhds b) → b = h 0)
    (hirreg : ∀ y : ℕ → ℝ, (∀ n, y n ≠ 0) → Tendsto y atTop (nhds 0) →
      ¬ R y → ∀ b c : ℝ, 0 < c →
      Tendsto (fun n => h (y n)) atTop (nhds c) →
      Tendsto (fun n => h (-y n)) atTop (nhds b) →
      b = 1 ∧ R (fun n => -y n)) :
    ∀ (y : ℕ → ℝ) (c : ℝ), (∀ n, y n ≠ 0) → Tendsto y atTop (nhds 0) →
      Tendsto (h ∘ y) atTop (nhds c) → c = 0 ∨ c = h 0 ∨ c = 1 := by
  intro y c hy hy0 hc
  have hcB := (isClosed_Icc : IsClosed (Icc (0 : ℝ) 1)).mem_of_tendsto hc
    (Eventually.of_forall fun n => hb (y n))
  by_cases hz : c = 0
  · exact Or.inl hz
  have hcp : 0 < c := lt_of_le_of_ne hcB.1 (Ne.symm hz)
  obtain ⟨b, _, φ, hφ, hlim⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).tendsto_subseq
      (x := fun n => h (-y n)) (fun n => hb (-y n))
  let z := y ∘ φ
  have hz0 : Tendsto z atTop (nhds 0) := hy0.comp hφ.tendsto_atTop
  have hzn (n : ℕ) : z n ≠ 0 := hy (φ n)
  have hzc : Tendsto (fun n => h (z n)) atTop (nhds c) := hc.comp hφ.tendsto_atTop
  have hzb : Tendsto (fun n => h (-z n)) atTop (nhds b) := hlim
  have hnz0 : Tendsto (fun n => -z n) atTop (nhds 0) := by simpa using hz0.neg
  have hnzn (n : ℕ) : -z n ≠ 0 := neg_ne_zero.mpr (hzn n)
  right
  by_cases hr : R (fun n => -z n)
  · left
    apply hreg (fun n => -z n) hnzn hnz0 hr c
    simpa using hzc
  · have hR : R z := by
      by_contra hn
      exact hr (hirreg z hzn hz0 hn b c hcp hzc hzb).2
    have hbe := hreg z hzn hz0 hR b hzb
    have hbp : 0 < b := hbe.symm ▸ h0
    right
    apply (hirreg (fun n => -z n) hnzn hnz0 hr c b hbp hzb ?_).1
    simpa using hzc

