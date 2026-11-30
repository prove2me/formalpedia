-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_3_4_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:24:48.761996+00:00
-- url     : https://prove2.me/submissions/5528d8c4-9f6e-45de-9865-42ae87a9ef3b

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → ℕ∞) (hH : Measurable H) (d : ℕ)
    (hmass : ∀ h : ℕ, 1 ≤ h → h ≤ d → P {ω | H ω = (h : ℕ∞)} = (2 : ℝ≥0∞)⁻¹ ^ h)
    (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    P {ω | ∀ h : ℕ, 1 ≤ h → h ≤ k → H ω ≠ (h : ℕ∞)} = (2 : ℝ≥0∞)⁻¹ ^ k ∧
      P {ω | ∀ h : ℕ, 1 ≤ h → h ≤ k → H ω ≠ (h : ℕ∞)} = P {ω | H ω = (k : ℕ∞)} := by
  classical
  have hmeasEq : ∀ h : ℕ, MeasurableSet {ω | H ω = (h : ℕ∞)} :=
    fun h => hH (measurableSet_singleton _)
  -- the complement event is a disjoint union
  have hunion : {ω | ∀ h : ℕ, 1 ≤ h → h ≤ k → H ω ≠ (h : ℕ∞)}ᶜ =
      ⋃ h ∈ Finset.Icc 1 k, {ω | H ω = (h : ℕ∞)} := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc,
      exists_prop]
    push Not; constructor
    · rintro ⟨h, h1, h2, he⟩; exact ⟨h, ⟨h1, h2⟩, he⟩
    · rintro ⟨h, ⟨h1, h2⟩, he⟩; exact ⟨h, h1, h2, he⟩
  have hsum : P (⋃ h ∈ Finset.Icc 1 k, {ω | H ω = (h : ℕ∞)}) =
      ∑ h ∈ Finset.Icc 1 k, (2 : ℝ≥0∞)⁻¹ ^ h := by
    rw [measure_biUnion_finset]
    · exact Finset.sum_congr rfl (fun h hh => by
        simp only [Finset.mem_Icc] at hh; exact hmass h hh.1 (hh.2.trans hkd))
    · intro a _ b _ hab
      exact Set.disjoint_left.mpr (fun ω ha hb => hab (by
        simp only [Set.mem_ofPred_eq] at ha hb; exact_mod_cast ha.symm.trans hb))
    · intro h _; exact hmeasEq h
  have hgeom : ∀ m : ℕ, ∑ h ∈ Finset.Icc 1 m, (2 : ℝ≥0∞)⁻¹ ^ h + (2 : ℝ≥0∞)⁻¹ ^ m = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), add_assoc, ← ih]
      congr 1
      rw [pow_succ, ← mul_add, ← two_mul, mul_comm,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hS : MeasurableSet {ω | ∀ h : ℕ, 1 ≤ h → h ≤ k → H ω ≠ (h : ℕ∞)} := by
    have : {ω | ∀ h : ℕ, 1 ≤ h → h ≤ k → H ω ≠ (h : ℕ∞)} =
        (⋃ h ∈ Finset.Icc 1 k, {ω | H ω = (h : ℕ∞)})ᶜ := by rw [← hunion, compl_compl]
    rw [this]
    exact (Finset.measurableSet_biUnion _ (fun h _ => hmeasEq h)).compl
  have hfin : P {ω | ∀ h : ℕ, 1 ≤ h → h ≤ k → H ω ≠ (h : ℕ∞)} = (2 : ℝ≥0∞)⁻¹ ^ k := by
    have hc := prob_compl_eq_one_sub (μ := P) hS
    rw [hunion, hsum] at hc
    have h1 := hgeom k
    have hne : ∑ h ∈ Finset.Icc 1 k, (2 : ℝ≥0∞)⁻¹ ^ h ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.pow_ne_top (by simp))
    have hS1 : P {ω | ∀ h : ℕ, 1 ≤ h → h ≤ k → H ω ≠ (h : ℕ∞)} ≠ ⊤ := measure_ne_top _ _
    -- s + x = 1 and s = 1 - x  ⇒  x = 2⁻¹^k
    have : P {ω | ∀ h : ℕ, 1 ≤ h → h ≤ k → H ω ≠ (h : ℕ∞)} =
        1 - ∑ h ∈ Finset.Icc 1 k, (2 : ℝ≥0∞)⁻¹ ^ h := by
      rw [hc, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    rw [this, ← h1, ENNReal.add_sub_cancel_left hne]
  exact ⟨hfin, hfin.trans (hmass k hk1 hkd).symm⟩
