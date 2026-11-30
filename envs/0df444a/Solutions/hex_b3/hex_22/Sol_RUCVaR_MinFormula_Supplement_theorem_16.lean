-- Prove2me | solution 1 for RUCVaR.MinFormula.Supplement.theorem_16
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:21.687663+00:00
-- url     : https://prove2.me/submissions/5e3a3e27-064b-41c5-8138-040f64ba7c13

import Mathlib
import Definitions.hex_ed.hex_32.Def_MultistageStochastic_RiskFunctional
import Definitions.hex_7f.hex_91.Def_RUCVaR_MinFormula_Setting
open MeasureTheory

open RUCVaR
open RUCVaR.MinFormula

/-- Theorem 16 (risk-shaping with CVaR), p. 21, (46)–(47), with the last clause corrected: the
equality `φ_{β_i}(x*) = ω_i` is asserted for each `i` with `F_{β_i}(x*, α*_i) = ω_i` and
`α*_i ∈ argmin_α F_{β_i}(x*, α)`.

A point `x` is feasible for (46) when `x ∈ X` and `φ_{β_i}(x) ≤ ω_i` for all `i`, and solves (46)
when it is feasible and `g x ≤ g x'` for every feasible `x'`. A pair `(x, α)` is feasible for (47)
when `x ∈ X` and `F_{β_i}(x, α_i) ≤ ω_i` for all `i`, and solves (47) when it is feasible and
`g x ≤ g x'` for every feasible `(x', α')`. -/
theorem solution {m n l : ℕ} (P : Measure (Fin m → ℝ)) [IsProbabilityMeasure P]
    (X : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (hf_cont : ∀ y, ContinuousOn (fun x => f x y) X) (hf_meas : ∀ x, Measurable (f x))
    (hf_int : ∀ x ∈ X, Integrable (f x) P)
    (β : Fin l → ℝ) (hβ0 : ∀ i, 0 < β i) (hβ1 : ∀ i, β i < 1) (ω : Fin l → ℝ)
    (g : (Fin n → ℝ) → ℝ) (xs : Fin n → ℝ) (αs : Fin l → ℝ) :
    -- (x*, α*) solves (47)
    (((xs ∈ X ∧ ∀ i, RUCVaR.MinFormula.Fbeta P f (β i) xs (αs i) ≤ ω i) ∧
        ∀ (x' : Fin n → ℝ) (α' : Fin l → ℝ),
          (x' ∈ X ∧ ∀ i, RUCVaR.MinFormula.Fbeta P f (β i) x' (α' i) ≤ ω i) → g xs ≤ g x') ↔
      -- x* solves (46)
      (((xs ∈ X ∧ ∀ i, RUCVaR.MinFormula.CVaR P f (β i) xs ≤ ω i) ∧
          ∀ x' : Fin n → ℝ,
            (x' ∈ X ∧ ∀ i, RUCVaR.MinFormula.CVaR P f (β i) x' ≤ ω i) → g xs ≤ g x') ∧
        -- and F_{β_i}(x*, α*_i) ≤ ω_i for every i
        ∀ i, RUCVaR.MinFormula.Fbeta P f (β i) xs (αs i) ≤ ω i)) ∧
    -- Moreover, for a solution (x*, α*) of (47):
    (((xs ∈ X ∧ ∀ i, RUCVaR.MinFormula.Fbeta P f (β i) xs (αs i) ≤ ω i) ∧
        ∀ (x' : Fin n → ℝ) (α' : Fin l → ℝ),
          (x' ∈ X ∧ ∀ i, RUCVaR.MinFormula.Fbeta P f (β i) x' (α' i) ≤ ω i) → g xs ≤ g x') →
      (∀ i, RUCVaR.MinFormula.CVaR P f (β i) xs ≤ ω i) ∧
      ∀ i, RUCVaR.MinFormula.Fbeta P f (β i) xs (αs i) = ω i →
        IsMinOn (RUCVaR.MinFormula.Fbeta P f (β i) xs) Set.univ (αs i) →
        RUCVaR.MinFormula.CVaR P f (β i) xs = ω i) := by
          classical
          have hcore : ∀ x ∈ X, ∀ b : ℝ, 0 < b → b < 1 →
              IsLeast (Set.range (RUCVaR.MinFormula.Fbeta P f b x))
                (RUCVaR.MinFormula.CVaR P f b x) := by
            intro x hx b hb0 hb1
            let μ : Measure ℝ := P.map (f x)
            have hμ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (hf_meas x).aemeasurable
            let C := ProbabilityTheory.cdf μ
            let S : Set ℝ := {a | b ≤ C a}
            have hSnon : S.Nonempty := by
              obtain ⟨a, ha⟩ := (Filter.Eventually.exists
                ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually (eventually_gt_nhds hb1)))
              exact ⟨a, le_of_lt ha⟩
            have hSbdd : BddBelow S := by
              obtain ⟨a, ha⟩ := (Filter.Eventually.exists
                ((ProbabilityTheory.tendsto_cdf_atBot μ).eventually (eventually_lt_nhds hb0)))
              refine ⟨a, fun y hy => ?_⟩
              by_contra h
              have := C.mono (le_of_not_ge h)
              have : b ≤ C a := le_trans hy this
              exact (not_le_of_gt ha) this
            let q := sInf S
            have hbelow : ∀ a < q, C a < b := by
              intro a ha
              exact lt_of_not_ge (fun h => (not_le_of_gt ha) (csInf_le hSbdd h))
            have habove : ∀ a, q < a → b ≤ C a := by
              intro a ha
              obtain ⟨t, ht, hta⟩ := (csInf_lt_iff hSbdd hSnon).mp ha
              exact le_trans ht (C.mono hta.le)
            have hq : b ≤ C q := by
              rw [← C.iInf_Ioi_eq q]
              exact le_ciInf (fun a : Set.Ioi q => habove a a.property)
            have hqvar : RUCVaR.MinFormula.VaR P f b x = q := by
              change sInf _ = sInf S
              congr 1
              ext a
              change (ENNReal.ofReal b ≤ P {y | f x y ≤ a}) ↔ b ≤ C a
              rw [show P {y | f x y ≤ a} = μ (Set.Iic a) by
                exact (Measure.map_apply (hf_meas x) measurableSet_Iic).symm]
              rw [← ProbabilityTheory.ofReal_cdf μ a]
              exact ENNReal.ofReal_le_ofReal_iff (ProbabilityTheory.cdf_nonneg μ a)
            have hμC : C.measure = μ := ProbabilityTheory.measure_cdf μ
            have hleft : Function.leftLim C q ≤ b := by
              rw [C.mono.leftLim_eq_sSup]
              apply csSup_le
              · exact ⟨C (q - 1), ⟨q - 1, by simp, rfl⟩⟩
              · rintro _ ⟨a, ha, rfl⟩
                exact (hbelow a ha).le
            have hleft0 : 0 ≤ Function.leftLim C q := by
              have := C.measure_Iio (ProbabilityTheory.tendsto_cdf_atBot μ) q
              have := C.mono.le_leftLim (show q - 1 < q by linarith)
              exact (ProbabilityTheory.cdf_nonneg μ (q - 1)).trans this
            have hμlo : μ.real (Set.Iio q) ≤ b := by
              rw [← hμC, Measure.real, C.measure_Iio (ProbabilityTheory.tendsto_cdf_atBot μ)]
              simpa only [sub_zero, ENNReal.toReal_ofReal hleft0] using hleft
            have hcpos : 0 < (1 - b)⁻¹ := inv_pos.mpr (sub_pos.mpr hb1)
            have hdpos : 0 ≤ C q - b := sub_nonneg.mpr hq
            let ν : Measure ℝ := ENNReal.ofReal ((1 - b)⁻¹) •
              (μ.restrict (Set.Ioi q) + ENNReal.ofReal (C q - b) • Measure.dirac q)
            have hνval : ∀ a, ν (Set.Iic a) =
                ENNReal.ofReal (if a < q then 0 else (C a - b) / (1 - b)) := by
              intro a
              by_cases ha : a < q
              · have he : Set.Iic a ∩ Set.Ioi q = (∅ : Set ℝ) := by
                  ext z; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
                    iff_false, not_and]; intro hz; linarith
                simp [ν, Measure.restrict_apply measurableSet_Iic, he, ha, not_le.mpr ha]
              · have hqa : q ≤ a := le_of_not_gt ha
                have he : Set.Iic a ∩ Set.Ioi q = Set.Ioc q a := by ext z; simp [and_comm]
                have hCa : 0 ≤ C a - C q := sub_nonneg.mpr (C.mono hqa)
                simp only [ν, Measure.smul_apply, Measure.add_apply,
                  Measure.restrict_apply measurableSet_Iic, he, smul_eq_mul]
                rw [← hμC, C.measure_Ioc]
                simp only [Measure.dirac_apply_of_mem (Set.mem_Iic.mpr hqa), mul_one]
                rw [← ENNReal.ofReal_add hCa hdpos, ← ENNReal.ofReal_mul hcpos.le]
                congr 1
                simp only [if_neg ha]
                field_simp
                <;> ring
            have hνprob : IsProbabilityMeasure ν := by
              constructor
              have hu : ν Set.univ = ENNReal.ofReal ((1 - b)⁻¹) *
                  (ENNReal.ofReal (1 - C q) + ENNReal.ofReal (C q - b)) := by
                simp only [ν, Measure.smul_apply, Measure.add_apply, Measure.restrict_apply_univ,
                  Measure.dirac_apply_of_mem (Set.mem_univ q), smul_eq_mul, mul_one]
                rw [← hμC, C.measure_Ioi (ProbabilityTheory.tendsto_cdf_atTop μ)]
              rw [hu, ← ENNReal.ofReal_add (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one μ q)) hdpos,
                ← ENNReal.ofReal_mul hcpos.le]
              convert ENNReal.ofReal_one using 1
              congr 1
              field_simp [ne_of_gt (sub_pos.mpr hb1)]
              <;> ring
            have hνtail : RUCVaR.MinFormula.IsBetaTailDistribution P f b x ν := by
              refine ⟨hνprob, fun a => ?_⟩
              rw [Measure.real, hνval]
              unfold RUCVaR.MinFormula.PsiBeta RUCVaR.MinFormula.Psi
              rw [hqvar]
              have hcdf : P.real {y | f x y ≤ a} = C a := by
                rw [ProbabilityTheory.cdf_eq_real]
                exact (map_measureReal_apply (hf_meas x) measurableSet_Iic).symm
              rw [hcdf]
              apply ENNReal.toReal_ofReal
              split_ifs with ha
              · exact le_rfl
              · exact div_nonneg (sub_nonneg.mpr (hq.trans (C.mono (le_of_not_gt ha))))
                  (sub_pos.mpr hb1).le
            have htail : RUCVaR.MinFormula.tailDist P f b x = ν := by
              have hex : ∃ ρ, RUCVaR.MinFormula.IsBetaTailDistribution P f b x ρ := ⟨ν, hνtail⟩
              have hspec : RUCVaR.MinFormula.IsBetaTailDistribution P f b x
                  (RUCVaR.MinFormula.tailDist P f b x) := by
                unfold RUCVaR.MinFormula.tailDist
                rw [dif_pos hex]
                exact hex.choose_spec
              have := hspec.1
              apply Measure.ext_of_Iic
              intro a
              apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
              exact (hspec.2 a).trans (hνtail.2 a).symm
            have hi : Integrable (fun z : ℝ => z) μ := by
              exact (integrable_map_measure measurable_id.aestronglyMeasurable
                (hf_meas x).aemeasurable).mpr (hf_int x hx)
            have hmax : ∀ a : ℝ, Integrable (fun z : ℝ => max (z - a) 0) μ := by
              intro a
              exact (hi.sub (integrable_const a)).sup (integrable_const 0)
            have hmap : ∀ a : ℝ, (∫ z, max (z - a) 0 ∂μ) =
                ∫ y, max (f x y - a) 0 ∂P := by
              intro a
              exact integral_map (hf_meas x).aemeasurable
                ((measurable_id.sub measurable_const).max measurable_const).aestronglyMeasurable
            have hmass : μ.real (Set.Ioi q) = 1 - C q := by
              rw [← hμC, Measure.real, C.measure_Ioi (ProbabilityTheory.tendsto_cdf_atTop μ),
                ENNReal.toReal_ofReal (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one μ q))]
            have hmass' : 1 - b ≤ μ.real (Set.Ici q) := by
              have hc := probReal_add_probReal_compl (μ := μ) (s := Set.Iio q) measurableSet_Iio
              simp only [Set.compl_Iio] at hc
              linarith
            have hexc : (∫ z, max (z - q) 0 ∂μ) =
                (∫ z in Set.Ioi q, z ∂μ) - μ.real (Set.Ioi q) * q := by
              have hp : (fun z : ℝ => max (z - q) 0) =
                  (Set.Ioi q).indicator (fun z => z - q) := by
                funext z
                by_cases hz : q < z
                · simp [hz, max_eq_left (sub_nonneg.mpr hz.le)]
                · simp [hz, max_eq_right (sub_nonpos.mpr (le_of_not_gt hz))]
              rw [hp, integral_indicator measurableSet_Ioi,
                integral_sub hi.integrableOn (integrable_const q), setIntegral_const, smul_eq_mul]
            have hvalue : RUCVaR.MinFormula.CVaR P f b x =
                RUCVaR.MinFormula.Fbeta P f b x q := by
              have hdir : Integrable (fun z : ℝ => z)
                  (ENNReal.ofReal (C q - b) • Measure.dirac q) :=
                (integrable_dirac (by simp)).smul_measure (by simp)
              unfold RUCVaR.MinFormula.CVaR RUCVaR.MinFormula.Fbeta
              rw [htail]
              change (∫ z, z ∂ν) = _
              rw [show ν = ENNReal.ofReal ((1 - b)⁻¹) •
                  (μ.restrict (Set.Ioi q) + ENNReal.ofReal (C q - b) • Measure.dirac q) from rfl,
                integral_smul_measure, integral_add_measure hi.integrableOn hdir,
                integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hcpos.le,
                ENNReal.toReal_ofReal hdpos, smul_eq_mul, smul_eq_mul,
                ← hmap q, hexc, hmass]
              field_simp [ne_of_gt (sub_pos.mpr hb1)]
              <;> ring
            have hmin : ∀ a : ℝ, RUCVaR.MinFormula.Fbeta P f b x q ≤
                RUCVaR.MinFormula.Fbeta P f b x a := by
              intro a
              unfold RUCVaR.MinFormula.Fbeta
              rw [← hmap q, ← hmap a]
              have hbn : 1 - b ≠ 0 := ne_of_gt (sub_pos.mpr hb1)
              by_cases hqa : q ≤ a
              · have hind : Integrable ((Set.Ioi q).indicator (fun _ : ℝ => a - q)) μ :=
                  (integrable_const (a - q)).indicator measurableSet_Ioi
                have hp : ∀ z : ℝ, max (z - q) 0 ≤ max (z - a) 0 +
                    (Set.Ioi q).indicator (fun _ : ℝ => a - q) z := by
                  intro z
                  by_cases hz : q < z
                  · rw [Set.indicator_of_mem (show z ∈ Set.Ioi q from hz), max_eq_left (sub_nonneg.mpr hz.le)]
                    have := le_max_left (z - a) 0
                    linarith
                  · rw [Set.indicator_of_notMem (show z ∉ Set.Ioi q from hz), max_eq_right
                        (sub_nonpos.mpr (le_of_not_gt hz)), add_zero]
                    exact le_max_right _ _
                have hh := integral_mono (hmax q) ((hmax a).add hind) hp
                simp only [Pi.add_apply] at hh
                rw [integral_add (hmax a) hind, integral_indicator_const _ measurableSet_Ioi,
                  smul_eq_mul, hmass] at hh
                have hm : (1 - C q) * (a - q) ≤ (1 - b) * (a - q) :=
                  mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hqa)
                apply (mul_le_mul_iff_right₀ (sub_pos.mpr hb1)).mp
                simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hbn, one_mul]
                nlinarith
              · have haq : a < q := lt_of_not_ge hqa
                have hind : Integrable ((Set.Ici q).indicator (fun _ : ℝ => q - a)) μ :=
                  (integrable_const (q - a)).indicator measurableSet_Ici
                have hp : ∀ z : ℝ, max (z - q) 0 +
                    (Set.Ici q).indicator (fun _ : ℝ => q - a) z ≤ max (z - a) 0 := by
                  intro z
                  by_cases hz : q ≤ z
                  · rw [Set.indicator_of_mem (show z ∈ Set.Ici q from hz), max_eq_left (sub_nonneg.mpr hz),
                      max_eq_left (by linarith : 0 ≤ z - a)]
                    linarith
                  · rw [Set.indicator_of_notMem (show z ∉ Set.Ici q from hz), add_zero]
                    exact max_le_max (by linarith) le_rfl
                have hh := integral_mono ((hmax q).add hind) (hmax a) hp
                simp only [Pi.add_apply] at hh
                rw [integral_add (hmax q) hind, integral_indicator_const _ measurableSet_Ici,
                  smul_eq_mul] at hh
                have hm : (1 - b) * (q - a) ≤ μ.real (Set.Ici q) * (q - a) :=
                  mul_le_mul_of_nonneg_right hmass' (sub_pos.mpr haq).le
                apply (mul_le_mul_iff_right₀ (sub_pos.mpr hb1)).mp
                simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hbn, one_mul]
                nlinarith
            refine ⟨⟨q, hvalue.symm⟩, ?_⟩
            rintro _ ⟨a, rfl⟩
            rw [hvalue]
            exact hmin a
          have hbound : ∀ x ∈ X, ∀ i a,
              RUCVaR.MinFormula.CVaR P f (β i) x ≤ RUCVaR.MinFormula.Fbeta P f (β i) x a := by
            intro x hx i a
            exact (hcore x hx (β i) (hβ0 i) (hβ1 i)).2 (Set.mem_range_self a)
          have hlift : ∀ x ∈ X, (∀ i, RUCVaR.MinFormula.CVaR P f (β i) x ≤ ω i) →
              ∃ α : Fin l → ℝ, ∀ i, RUCVaR.MinFormula.Fbeta P f (β i) x (α i) ≤ ω i := by
            intro x hx hh
            have hex : ∀ i, ∃ a, RUCVaR.MinFormula.Fbeta P f (β i) x a =
                RUCVaR.MinFormula.CVaR P f (β i) x := by
              intro i
              exact (hcore x hx (β i) (hβ0 i) (hβ1 i)).1
            choose α hα using hex
            exact ⟨α, fun i => (hα i).le.trans (hh i)⟩
          constructor
          · constructor
            · rintro ⟨⟨hxs, hα⟩, hopt⟩
              refine ⟨⟨⟨hxs, fun i => (hbound xs hxs i (αs i)).trans (hα i)⟩, ?_⟩, hα⟩
              intro x hx
              obtain ⟨α, hα⟩ := hlift x hx.1 hx.2
              exact hopt x α ⟨hx.1, hα⟩
            · rintro ⟨⟨⟨hxs, _⟩, hopt⟩, hα⟩
              refine ⟨⟨hxs, hα⟩, ?_⟩
              intro x α hx
              exact hopt x ⟨hx.1, fun i => (hbound x hx.1 i (α i)).trans (hx.2 i)⟩
          · intro hs
            refine ⟨fun i => (hbound xs hs.1.1 i (αs i)).trans (hs.1.2 i), ?_⟩
            intro i heq hmin
            obtain ⟨a, ha⟩ := (hcore xs hs.1.1 (β i) (hβ0 i) (hβ1 i)).1
            apply le_antisymm
            · exact (hbound xs hs.1.1 i (αs i)).trans_eq heq
            · rw [← heq, ← ha]
              exact hmin (Set.mem_univ a)
