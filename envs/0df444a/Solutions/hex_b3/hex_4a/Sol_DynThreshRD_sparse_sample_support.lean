-- Prove2me | solution 1 for DynThreshRD.sparse_sample_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:25:26.677699+00:00
-- url     : https://prove2.me/submissions/977fd442-64ed-43f4-9a2c-de689e77934e

import Theorems.hex_6a.hex_b1.Thm_DynThreshRD_sparse_label_slice
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
private lemma sp (j : ℕ) : 0 < slot j := by
  unfold slot; split_ifs with h
  · obtain ⟨k,hk⟩ := h; rw [←hk]; cases k <;> simp [epoch]
  · decide
private lemma zm (j : ℕ) (z : EReal) : Zt (observations j z) (slot j) = z := by
  simp [Zt,observations,fill,marked,show ¬ slot j < 1 by have := sp j; omega]
private def admissible (j : ℕ) (z : EReal) :=
  active (j/2) ∧ j%2=1 → z = ⊥ ∨ width (j/2)/8 ≤ z.toReal
private lemma mvalid (j : ℕ) : MeasurableSet {z | admissible j z} := by
  classical
  by_cases h : active (j/2) ∧ j%2=1
  · simpa [admissible,h,setOf_or] using (measurableSet_singleton (⊥ : EReal)).union (measurableSet_le measurable_const measurable_ereal_toReal)
  · simp [admissible,h]
private lemma valid (j : ℕ) : ∀ᵐ z ∂scheduled j, admissible j z := by
  classical
  by_cases h : active (j/2) ∧ j%2=1
  · rw [scheduled,if_pos h,extendBottom,ae_add_measure_iff]
    refine ⟨?_,Measure.ae_smul_measure ((ae_dirac_iff (mvalid j)).mpr (fun _ => Or.inl rfl)) _⟩
    rw [ae_map_iff measurable_coe_real_ereal.aemeasurable (mvalid j)]
    have mw : Measurable (weight (j/2)) := by unfold weight bump; fun_prop
    rw [ordinary,ae_withDensity_iff mw]
    refine .of_forall fun x hx _ => Or.inr ?_
    by_contra! hh
    have hw : 0 < width (j/2) := pow_pos (by norm_num) _
    have h1 : x / width (j/2) < 1/8 := by apply (div_lt_iff₀ hw).2; simp only [EReal.toReal_coe] at hh; linarith
    apply hx
    simp [weight,bump,Real.smoothTransition.zero_of_nonpos (show 8*(x / width (j/2))-1 ≤ 0 by linarith)]
  · exact .of_forall fun _ a => (h a).elim
private lemma good : ∀ᵐ ω ∂law model 0, ∃ j z, ω = observations j z ∧ admissible j z := by
  have mZ (t : ℕ) : Measurable (fun ω => Zt ω t) := measurable_fst.comp (measurable_pi_apply _)
  have mL : Measurable (fun ω => ⌊Yt ω 0⌋₊) := (measurable_snd.snd.comp (measurable_pi_apply _)).nat_floor
  have H (j : ℕ) : ∀ᵐ ω ∂law model 0, ⌊Yt ω 0⌋₊ = j →
      ω = observations j (Zt ω (slot j)) ∧ admissible j (Zt ω (slot j)) := by
    have mo : Measurable (observations j) := measurable_fill _ _
    have mA : MeasurableSet {ω | ⌊Yt ω 0⌋₊ = j} := measurableSet_eq_fun mL measurable_const
    have mm : MeasurableSet {ω | ω = observations j (Zt ω (slot j)) ∧ admissible j (Zt ω (slot j))} :=
      (measurableSet_eq_fun measurable_id (mo.comp (mZ _))).inter ((mZ _) (mvalid j))
    apply (ae_restrict_iff' mA).mp
    rw [sparse_label_slice]
    apply Measure.ae_smul_measure
    rw [ae_map_iff mo.aemeasurable mm]
    filter_upwards [valid j] with z hz
    simp [zm,hz]
  filter_upwards [ae_all_iff.mpr H] with ω h
  exact ⟨_,_,h _ rfl⟩

theorem solution (n : ℕ) : ∀ᵐ D ∂sampleLaw model 0 n, ∀ i : Fin n, ∃ j z,
    D i = observations j z ∧ (active (j/2) ∧ j%2=1 → z = ⊥ ∨ width (j/2)/8 ≤ z.toReal) := by
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval (fun _ : Fin n => law model 0) i).quasiMeasurePreserving.ae good
