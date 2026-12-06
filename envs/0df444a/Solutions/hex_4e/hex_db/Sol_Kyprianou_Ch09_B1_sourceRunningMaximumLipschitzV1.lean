-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRunningMaximumLipschitzV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:22:56.214126+00:00
-- url     : https://prove2.me/submissions/5bfe13f6-4f74-45ce-826e-9998879379b0

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
set_option autoImplicit false
open Set
open scoped NNReal

/-- A path whose increments have upward slope at most d has a d-Lipschitz
running maximum. In particular a BV path d t−S_t with nondecreasing S has
continuous running maxima, even if X itself has jumps. -/
theorem solution (X : ℝ≥0 → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ s t : ℝ≥0, s ≤ t → X t ≤ X s + d * ((t : ℝ) - s)) :
    let M : ℝ≥0 → ℝ := fun t => sSup (X '' Icc 0 t)
    (∀ s t, s ≤ t → M s ≤ M t ∧ M t ≤ M s + d * ((t : ℝ) - s)) ∧
      Continuous M := by
  intro M
  have hI (s : ℝ≥0) : BddAbove (X '' Icc 0 s) := by
    refine ⟨X 0 + d * (s : ℝ), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have h0 := h 0 u hu.1
    simp only [NNReal.coe_zero, sub_zero] at h0
    exact h0.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hu.2) hd) _)
  have hmem (s t : ℝ≥0) (h' : s ≤ t) : X s ≤ M t :=
    le_csSup (hI t) ⟨s, ⟨bot_le, h'⟩, rfl⟩
  have hM (s t : ℝ≥0) (hst : s ≤ t) : M s ≤ M t ∧ M t ≤ M s + d * ((t : ℝ) - s) := by
    have htS : (s : ℝ) ≤ t := by exact_mod_cast hst
    constructor
    · exact csSup_le_csSup (hI t) ⟨X 0, 0, ⟨bot_le, bot_le⟩, rfl⟩
        (Set.image_mono (Icc_subset_Icc le_rfl hst))
    · change sSup (X '' Icc 0 t) ≤ M s + d * ((t : ℝ) - s)
      apply csSup_le (show (X '' Icc 0 t).Nonempty from ⟨X 0, 0, ⟨bot_le, bot_le⟩, rfl⟩)
      rintro _ ⟨u, hu, rfl⟩
      rcases le_or_gt u s with hus | hus
      · exact (hmem u s hus).trans
          (le_add_of_nonneg_right (mul_nonneg hd (sub_nonneg.mpr htS)))
      · exact (h s u hus.le).trans
          (add_le_add (hmem s s le_rfl)
            (mul_le_mul_of_nonneg_left (sub_le_sub_right (by exact_mod_cast hu.2) _) hd))
  refine ⟨hM, ?_⟩
  have hLip : LipschitzWith d.toNNReal M := by
    apply LipschitzWith.of_dist_le_mul
    have hdir (s t : ℝ≥0) (hst : s ≤ t) : dist (M s) (M t) ≤ d * dist s t := by
      have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
      obtain ⟨h₁,h₂⟩ := hM s t hst
      rw [Real.dist_eq, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr h₁),
        abs_of_nonpos (sub_nonpos.mpr hst')]
      linarith
    intro s t
    rw [Real.coe_toNNReal _ hd]
    rcases le_total s t with hs | ht
    · exact hdir s t hs
    · simpa only [dist_comm] using hdir t s ht
  exact hLip.continuous
