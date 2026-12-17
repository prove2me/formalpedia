-- Prove2me | solution 1 for PrivPrivSPA.modifiedPrior_eq_max_law
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:36:27.241862+00:00
-- url     : https://prove2.me/submissions/020eb68c-8047-43e5-9de5-6db803d87127

import Theorems.hex_6d.hex_65.Thm_PrivPrivSPA_average_tieWeightedLaw
open MeasureTheory ProbabilityTheory PrivPrivSPA
open scoped ENNReal
variable {N : ℕ}
private lemma perm_prior (P : SymPrior N) (e : Equiv.Perm (Fin N)) :
    P.law.map (fun v => v ∘ e) = P.law := by
  classical
  have hm : Measurable (fun v : Fin N → ℝ => v ∘ e) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply (e j)
  unfold SymPrior.law
  rw [PMF.toMeasure_map _ _ hm]
  congr 1
  ext v
  rw [PMF.map_apply, tsum_eq_single (v ∘ e.symm)]
  · simp only [Function.comp_def,Equiv.symm_apply_apply,if_true]
    exact P.symm e.symm v
  · intro w hw
    rw [if_neg]
    intro hc
    apply hw
    subst v
    ext i
    simp
private lemma weight_perm (e : Equiv.Perm (Fin N)) (v : Fin N → ℝ) (i : Fin N) :
    tieWeight i (v ∘ e) = tieWeight (e i) v := by
  classical
  have hm : maxv (v ∘ e) = maxv v := e.iSup_comp
  have hc : numMax (v ∘ e) = numMax v := by
    unfold numMax
    apply Finset.card_bij (fun j _ => e j)
    · simp [hm]
    · intro _ _ _ _ h
      exact e.injective h
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply _⟩
      simpa [hm] using hj
  simp [tieWeight,hm,hc]

private lemma weight_meas (i : Fin N) : Measurable (tieWeight i) := by
  classical
  have hm : Measurable (@maxv N) := Measurable.iSup fun j => measurable_pi_apply j
  have he (j : Fin N) := measurableSet_eq_fun (measurable_pi_apply (X := fun _ : Fin N => ℝ) j) hm
  have hc : Measurable (fun v : Fin N → ℝ => (numMax v : ℝ≥0∞)) := by
    simp only [numMax, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite (he j) measurable_const measurable_const
  exact hc.inv.ite (he i) measurable_const

private lemma weight_total [Nonempty (Fin N)] (v : Fin N → ℝ) : ∑ i, tieWeight i v = 1 := by
  classical
  obtain ⟨k,hk⟩ := exists_eq_ciSup_of_finite (f := v)
  have hn : numMax v ≠ 0 := (Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩).ne'
  simp only [tieWeight, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top _)

private lemma weight_mass (P : SymPrior N) (i : Fin N) :
    ∫⁻ v, tieWeight i v ∂P.law = (N : ℝ≥0∞)⁻¹ := by
  classical
  let : Nonempty (Fin N) := ⟨i⟩
  let : IsProbabilityMeasure P.law := by unfold SymPrior.law; infer_instance
  have hn : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt i.pos)
  have he (j : Fin N) : ∫⁻ v, tieWeight j v ∂P.law = ∫⁻ v, tieWeight i v ∂P.law := by
    let e := Equiv.swap i j
    have h := lintegral_map (weight_meas i) (measurable_pi_lambda _ (fun k : Fin N => measurable_pi_apply (e k)))
      (μ := P.law)
    rw [show (fun (a : Fin N → ℝ) k => a (e k)) = (fun a => a ∘ e) from rfl, perm_prior] at h
    change _ = ∫⁻ v, tieWeight i (v ∘ e) ∂P.law at h
    simpa only [weight_perm, e, Equiv.swap_apply_left] using h.symm
  have hsum : (N : ℝ≥0∞) * (∫⁻ v, tieWeight i v ∂P.law) = 1 := by
    calc
      _ = ∑ j : Fin N, ∫⁻ v, tieWeight j v ∂P.law := by simp [he]
      _ = ∫⁻ v, ∑ j, tieWeight j v ∂P.law := (lintegral_finsetSum _ fun j _ => weight_meas j).symm
      _ = _ := by simp [weight_total]
  calc
    _ = (N : ℝ≥0∞)⁻¹ * (N * ∫⁻ v, tieWeight i v ∂P.law) := by rw [← mul_assoc,ENNReal.inv_mul_cancel hn (by simp),one_mul]
    _ = _ := by rw [hsum,mul_one]


private lemma tie_prob (P : SymPrior N) (i : Fin N) : IsProbabilityMeasure (tieWeightedLaw P i) := by
  constructor
  simp [tieWeightedLaw,Measure.smul_apply,withDensity_apply,weight_mass,ENNReal.mul_inv_cancel,
    show (N:ℝ≥0∞) ≠ 0 by exact_mod_cast (Nat.ne_of_gt i.pos)]
private lemma tie_ae (P : SymPrior N) (i : Fin N) :
    ∀ᵐ v ∂tieWeightedLaw P i, v i = maxv v ∧ v ∈ P.pmf.support := by
  classical
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (weight_meas i)).mpr
  have h : ∀ᵐ v ∂P.law, v ∈ P.pmf.support := ae_iff.mpr
    ((P.pmf.toMeasure_apply_eq_zero_iff P.pmf.support_countable.measurableSet.compl).mpr disjoint_compl_right)
  filter_upwards [h] with v hv hn
  exact ⟨by by_contra h; simp [tieWeight,h] at hn,hv⟩

private lemma tie_perm (P : SymPrior N) (i : Fin N) (e : Equiv.Perm (Fin N)) :
    (tieWeightedLaw P (e i)).map (fun v => v ∘ e) = tieWeightedLaw P i := by
  classical
  let T (v : Fin N → ℝ) := v ∘ e
  have hT : Measurable T := measurable_pi_lambda _ fun j => measurable_pi_apply (e j)
  simp only [tieWeightedLaw,weight_mass,Measure.map_smul]
  congr 1
  ext t ht
  rw [Measure.map_apply hT ht, withDensity_apply _ (hT ht),withDensity_apply _ ht]
  rw [← lintegral_indicator (hT ht),← lintegral_indicator ht]
  have H := lintegral_map ((weight_meas i).indicator ht) hT (μ := P.law)
  rw [show P.law.map T = P.law from perm_prior P e] at H
  rw [H]
  apply lintegral_congr
  intro v
  by_cases h : T v ∈ t
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (show v ∈ T ⁻¹' t from h)]
    exact (weight_perm e v i).symm
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (show v ∉ T ⁻¹' t from h)]

theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (i : Fin N) :
    modifiedPrior P i = P.law.map maxv := by
  classical
  have hm : Measurable (@maxv N) := Measurable.iSup fun j => measurable_pi_apply j
  have he (j : Fin N) : (tieWeightedLaw P j).map maxv = (tieWeightedLaw P i).map maxv := by
    let e := Equiv.swap i j
    have H := tie_perm P i e
    have ht : Measurable (fun v : Fin N → ℝ => v ∘ e) := measurable_pi_lambda _ fun k => measurable_pi_apply (e k)
    have q : maxv ∘ (fun v : Fin N → ℝ => v ∘ e) = maxv := funext fun v => e.iSup_comp
    rw [← H,Measure.map_map hm ht,q]
    simp [e]
  rw [← average_tieWeightedLaw hN P,Measure.map_smul,Measure.map_finset_sum hm.aemeasurable]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul (R := ℝ≥0∞),smul_smul,ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.ne_of_gt i.pos)) (by simp),one_smul]
  exact Measure.map_congr ((tie_ae P i).mono fun v hv => hv.1)
