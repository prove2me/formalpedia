-- Prove2me | solution 1 for RefractedLevy2010.Bridges.lIntegralTruncationAbsorption
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:05:36.898247+00:00
-- url     : https://prove2.me/submissions/4314c227-b8f8-4f47-b994-bf95c9784266

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem solution (g : ℝ → ℝ≥0∞) (b : ℝ) (α β C : ℝ≥0∞)
    (ha : α≠⊤) (hab : β<α) (hC : C≠⊤)
    (hFin : ∀ t≥b,(∫⁻ z in Ioc b t,g z)<⊤)
    (h : ∀ t≥b,α*(∫⁻ z in Ioc b t,g z) ≤ C+β*(∫⁻ z in Ioc b t,g z)) :
    (∫⁻ z in Ioi b,g z)<⊤ := by
  have hbt : β≠⊤ := ne_top_of_lt hab
  have hGap : 0 < α.toReal-β.toReal :=
    sub_pos.mpr ((ENNReal.toReal_lt_toReal hbt ha).mpr hab)
  let S (n : ℕ) := Ioc b (max b (n:ℝ))
  have hS : Monotone S := fun _ _ h=> Ioc_subset_Ioc_right (max_le_max le_rfl (Nat.cast_le.mpr h))
  have hU : (⋃ n,S n)=Ioi b := by
    ext x
    constructor
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact hn.1
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_ge x
      exact mem_iUnion.mpr ⟨n,hx,hn.trans (le_max_right _ _)⟩
  have hB (n : ℕ) : (∫⁻ z in S n,g z) ≤ ENNReal.ofReal (C.toReal/(α.toReal-β.toReal)) := by
    let R := ∫⁻ z in S n,g z
    have hR : R≠⊤ := (hFin _ (le_max_left b (n:ℝ))).ne
    have hR' := h _ (le_max_left b (n:ℝ))
    have hl : α.toReal*R.toReal ≤ C.toReal+β.toReal*R.toReal := by
      have hCr : C+β*R≠⊤ := ENNReal.add_ne_top.mpr ⟨hC,ENNReal.mul_ne_top hbt hR⟩
      have hh := ENNReal.toReal_mono hCr hR'
      rw [ENNReal.toReal_add hC (ENNReal.mul_ne_top hbt hR),ENNReal.toReal_mul,ENNReal.toReal_mul] at hh
      exact hh
    have hBound : R.toReal ≤ C.toReal/(α.toReal-β.toReal) := by
      apply (le_div_iff₀ hGap).mpr
      linarith
    change R≤_
    rw [← ENNReal.ofReal_toReal hR]
    exact ENNReal.ofReal_le_ofReal hBound
  rw [← hU,setLIntegral_iUnion_of_directed g hS.directed_le]
  exact (iSup_le hB).trans_lt ENNReal.ofReal_lt_top
