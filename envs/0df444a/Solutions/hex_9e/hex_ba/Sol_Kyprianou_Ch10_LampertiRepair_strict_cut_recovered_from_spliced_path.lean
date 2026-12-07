-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.strict_cut_recovered_from_spliced_path
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:28:15.331332+00:00
-- url     : https://prove2.me/submissions/f9935ed2-8f4c-42c7-b1cb-4bc59bc14633

import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (V : ℝ≥0 → Option ℝ) (L : ℝ≥0∞)
    (hBefore : ∀ t : ℝ≥0, (t : ℝ≥0∞) < L → ∃ z ≥ (0 : ℝ), V t = some z)
    (hNear : ∀ a : ℝ≥0∞, L < a → ∃ t : ℝ≥0, (t : ℝ≥0∞) < a ∧
      (V t = none ∨ ∃ z < (0 : ℝ), V t = some z)) :
    let cut := sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ (V t.toNNReal = none ∨
      ∃ z < (0 : ℝ), V t.toNNReal = some z)}
    cut = L ∧ ∀ t : ℝ≥0,
      (if (t : ℝ≥0∞) < cut then V t else none) =
        if (t : ℝ≥0∞) < L then V t else none := by
  let S := {t : ℝ≥0∞ | t ≠ ⊤ ∧ (V t.toNNReal = none ∨
    ∃ z < (0 : ℝ), V t.toNNReal = some z)}
  have hCut : sInf S = L := by
    refine le_antisymm ?_ (le_sInf ?_)
    · by_contra! h
      obtain ⟨t,ht,hbad⟩ := hNear (sInf S) h
      have hS : (t : ℝ≥0∞) ∈ S := by simpa [S] using hbad
      exact ht.not_ge (sInf_le hS)
    · intro t ht
      by_contra! h
      obtain ⟨z,hz,hval⟩ := hBefore t.toNNReal
        (by rwa [ENNReal.coe_toNNReal ht.1])
      rcases ht.2 with hn | ⟨v,hv,he⟩
      · rw [hval] at hn
        contradiction
      · rw [hval,Option.some.injEq] at he
        exact hv.not_ge (he ▸ hz)
  exact ⟨hCut,fun t => by rw [hCut]⟩
