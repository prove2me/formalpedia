-- Prove2me | solution 1 for PrivPrivSPA.average_tieWeightedLaw
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:26:31.412649+00:00
-- url     : https://prove2.me/submissions/2662497d-13fc-4a79-a231-c963c6295ae1

import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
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

theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) :
    (N : ℝ≥0∞)⁻¹ • ∑ i, tieWeightedLaw P i = P.law := by
  classical
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hn : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [tieWeightedLaw,weight_mass,inv_inv,← Finset.smul_sum,smul_smul,
    ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _),one_smul]
  ext s hs
  simp only [Measure.finsetSum_apply, withDensity_apply _ hs]
  rw [← lintegral_finsetSum _ (fun i _ => weight_meas i)]
  simp [weight_total]
