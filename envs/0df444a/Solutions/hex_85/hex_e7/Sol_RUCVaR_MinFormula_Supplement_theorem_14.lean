-- Prove2me | solution 1 for RUCVaR.MinFormula.Supplement.theorem_14
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:20:35.335599+00:00
-- url     : https://prove2.me/submissions/98636e70-156e-4c55-b691-477ce5e6ca6d

import Mathlib
import Definitions.hex_ed.hex_32.Def_MultistageStochastic_RiskFunctional
import Definitions.hex_7f.hex_91.Def_RUCVaR_MinFormula_Setting
open MeasureTheory

open RUCVaR
open RUCVaR.MinFormula

/-- Theorem 14 (optimization shortcut), p. 19, (43)–(44). The minimum over `X` in (43) is not
assumed attained, so (43) is the equality of the two infima, taken in `EReal`. -/
theorem solution {m n : ℕ} (P : Measure (Fin m → ℝ)) [IsProbabilityMeasure P]
    (X : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (hf_cont : ∀ y, ContinuousOn (fun x => f x y) X) (hf_meas : ∀ x, Measurable (f x))
    (hf_int : ∀ x ∈ X, Integrable (f x) P) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ((⨅ x ∈ X, (RUCVaR.MinFormula.CVaR P f β x : EReal)) =
      ⨅ x ∈ X, ⨅ α : ℝ, (RUCVaR.MinFormula.Fbeta P f β x α : EReal)) ∧
    ∀ (xs : Fin n → ℝ) (αs : ℝ),
      ((xs ∈ X ∧ IsMinOn (fun p : (Fin n → ℝ) × ℝ => RUCVaR.MinFormula.Fbeta P f β p.1 p.2)
          (X ×ˢ Set.univ) (xs, αs)) ↔
        (xs ∈ X ∧ IsMinOn (RUCVaR.MinFormula.CVaR P f β) X xs ∧
          IsMinOn (RUCVaR.MinFormula.Fbeta P f β xs) Set.univ αs)) := by
            have key : ∀ x ∈ X, (∀ α, RUCVaR.MinFormula.CVaR P f β x ≤ RUCVaR.MinFormula.Fbeta P f β x α) ∧
                RUCVaR.MinFormula.Fbeta P f β x (RUCVaR.MinFormula.VaR P f β x) =
                  RUCVaR.MinFormula.CVaR P f β x := by
              intro x hx
              have hZm : Measurable (f x) := hf_meas x
              have hZi : Integrable (f x) P := hf_int x hx
              set μ : Measure ℝ := P.map (f x) with hμ
              haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hZm.aemeasurable
              have hμapp : ∀ s, MeasurableSet s → μ s = P (f x ⁻¹' s) := fun s hs => Measure.map_apply hZm hs
              have hid : Integrable (fun z : ℝ => z) μ :=
                (integrable_map_measure (f := f x) (g := fun z : ℝ => z) (μ := P)
                  aestronglyMeasurable_id hZm.aemeasurable).2 hZi
              have hb1 : (0:ℝ) < 1 - β := by linarith
              have hPsi : ∀ a, RUCVaR.MinFormula.Psi P f x a = μ.real (Set.Iic a) := by
                intro a
                simp only [RUCVaR.MinFormula.Psi, measureReal_def, hμapp _ measurableSet_Iic]
                rfl
              have hF : ∀ α, RUCVaR.MinFormula.Fbeta P f β x α = α + (1 - β)⁻¹ * ∫ z, max (z - α) 0 ∂μ := by
                intro α
                simp only [RUCVaR.MinFormula.Fbeta]
                rw [integral_map hZm.aemeasurable
                  (by fun_prop : Continuous fun z : ℝ => max (z - α) 0).aestronglyMeasurable]
              set S : Set ℝ := {y : ℝ | β ≤ μ.real (Set.Iic y)} with hS
              have hVaR : RUCVaR.MinFormula.VaR P f β x = sInf S := by
                simp only [RUCVaR.MinFormula.VaR, MultistageStochastic.valueAtRisk]
                congr 1
                ext y
                simp only [Set.mem_setOf_eq, hS]
                rw [show P {ω | f x ω ≤ y} = μ (Set.Iic y) from (hμapp _ measurableSet_Iic).symm,
                  ← ofReal_measureReal (measure_ne_top _ _)]
                exact ENNReal.ofReal_le_ofReal_iff measureReal_nonneg
              have hmono : ∀ a b, a ≤ b → μ.real (Set.Iic a) ≤ μ.real (Set.Iic b) := fun a b h =>
                measureReal_mono (Set.Iic_subset_Iic.mpr h)
              have hSne : S.Nonempty := by
                have h1 := ProbabilityTheory.tendsto_cdf_atTop μ
                have : ∀ᶠ y in Filter.atTop, β < ProbabilityTheory.cdf μ y := h1.eventually (lt_mem_nhds hβ1)
                obtain ⟨y, hy⟩ := this.exists
                exact ⟨y, by rw [ProbabilityTheory.cdf_eq_real] at hy; exact hy.le⟩
              have hSbdd : BddBelow S := by
                have h1 := ProbabilityTheory.tendsto_cdf_atBot μ
                have : ∀ᶠ y in Filter.atBot, ProbabilityTheory.cdf μ y < β := h1.eventually (gt_mem_nhds hβ0)
                obtain ⟨y0, hy0⟩ := Filter.eventually_atBot.1 this
                refine ⟨y0, fun y hy => ?_⟩
                by_contra hlt
                push_neg at hlt
                have := hy0 y hlt.le
                rw [ProbabilityTheory.cdf_eq_real] at this
                exact absurd hy (not_le.2 this)
              set v := RUCVaR.MinFormula.VaR P f β x with hv
              have hvS : β ≤ μ.real (Set.Iic v) := by
                have hc := ((ProbabilityTheory.cdf μ).right_continuous v).mono_left
                  (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
                rw [← ProbabilityTheory.cdf_eq_real]
                refine ge_of_tendsto hc ?_
                filter_upwards [self_mem_nhdsWithin] with y hy
                have hy' : sInf S < y := by rw [← hVaR]; exact hy
                obtain ⟨s, hs, hsy⟩ := exists_lt_of_csInf_lt hSne hy'
                rw [ProbabilityTheory.cdf_eq_real]
                exact le_trans hs (hmono _ _ hsy.le)
              have hIio : μ.real (Set.Iio v) ≤ β := by
                have hmon : Monotone (fun n : ℕ => Set.Iic (v - 1 / ((n:ℝ) + 1))) := by
                  intro n m hnm
                  apply Set.Iic_subset_Iic.mpr
                  have : (n:ℝ) ≤ m := by exact_mod_cast hnm
                  gcongr
                have hU : (⋃ n : ℕ, Set.Iic (v - 1 / ((n:ℝ) + 1))) = Set.Iio v := by
                  ext z
                  simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
                  constructor
                  · rintro ⟨n, hn⟩
                    have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
                    linarith
                  · intro hz
                    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
                    exact ⟨n, by linarith⟩
                have ht := tendsto_measure_iUnion_atTop (μ := μ) hmon
                rw [hU] at ht
                have hle : μ (Set.Iio v) ≤ ENNReal.ofReal β := by
                  refine le_of_tendsto' ht (fun n => ?_)
                  have hn : v - 1 / ((n:ℝ) + 1) < sInf S := by
                    rw [← hVaR]
                    have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
                    linarith
                  have := notMem_of_lt_csInf hn hSbdd
                  simp only [hS, Set.mem_setOf_eq, not_le] at this
                  simp only [Function.comp]
                  rw [← ofReal_measureReal (measure_ne_top _ _)]
                  exact ENNReal.ofReal_le_ofReal this.le
                rw [measureReal_def]
                exact ENNReal.toReal_le_of_le_ofReal hβ0.le hle
              set p := μ.real (Set.Iic v) with hp
              have hIoi : μ.real (Set.Ioi v) = 1 - p := by
                rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
              have hIci : μ.real (Set.Ici v) = 1 - μ.real (Set.Iio v) := by
                rw [← Set.compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
              have hp1 : p ≤ 1 := by
                have : 0 ≤ μ.real (Set.Ioi v) := measureReal_nonneg
                linarith
              have hGint : ∀ α : ℝ, Integrable (fun z : ℝ => max (z - α) 0) μ := fun α =>
                (hid.sub (integrable_const α)).pos_part
              have hGv : ∫ z, max (z - v) 0 ∂μ = (∫ z in Set.Ioi v, z ∂μ) - (1 - p) * v := by
                have : (fun z : ℝ => max (z - v) 0) = (Set.Ioi v).indicator (fun z => z - v) := by
                  ext z
                  by_cases hz : v < z
                  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hz)]; exact max_eq_left (by linarith)
                  · rw [Set.indicator_of_notMem (fun h => hz (Set.mem_Ioi.1 h))]; exact max_eq_right (by linarith [not_lt.1 hz])
                rw [this, integral_indicator measurableSet_Ioi,
                  integral_sub hid.integrableOn (integrable_const v), setIntegral_const, hIoi, smul_eq_mul]
              set ν : Measure ℝ := ENNReal.ofReal ((1 - β)⁻¹) •
                (ENNReal.ofReal (p - β) • Measure.dirac v + μ.restrict (Set.Ioi v)) with hν
              have hνIic : ∀ a, ν (Set.Iic a) = ENNReal.ofReal (RUCVaR.MinFormula.PsiBeta P f β x a) := by
                intro a
                simp only [hν, Measure.smul_apply, Measure.add_apply,
                  Measure.restrict_apply measurableSet_Iic, smul_eq_mul, RUCVaR.MinFormula.PsiBeta]
                split_ifs with ha
                · rw [Measure.dirac_apply' _ measurableSet_Iic,
                    Set.indicator_of_notMem (by simpa using ha)]
                  have : Set.Iic a ∩ Set.Ioi v = ∅ := by
                    ext z
                    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
                      iff_false, not_and, not_lt]
                    intro h1; linarith
                  rw [this]; simp
                · push_neg at ha
                  rw [Measure.dirac_apply_of_mem (Set.mem_Iic.2 ha), Set.Iic_inter_Ioi, ← Set.Iic_sdiff_Iic,
                    measure_diff (Set.Iic_subset_Iic.2 ha) measurableSet_Iic.nullMeasurableSet
                      (measure_ne_top _ _)]
                  rw [hPsi, ← ofReal_measureReal (μ := μ) (s := Set.Iic a) (measure_ne_top _ _),
                    ← ofReal_measureReal (μ := μ) (s := Set.Iic v) (measure_ne_top _ _),
                    ← ENNReal.ofReal_sub _ measureReal_nonneg, mul_one,
                    ← ENNReal.ofReal_add (by linarith) (by linarith [hmono v a ha]),
                    ← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  rw [div_eq_inv_mul]; ring
              have hνuniv : ν Set.univ = 1 := by
                simp only [hν, Measure.smul_apply, Measure.add_apply,
                  Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul,
                  Measure.dirac_apply_of_mem (Set.mem_univ v)]
                rw [← ofReal_measureReal (μ := μ) (s := Set.Ioi v) (measure_ne_top _ _), hIoi, mul_one,
                  ← ENNReal.ofReal_add (by linarith) (by linarith),
                  ← ENNReal.ofReal_mul (by positivity)]
                rw [show (1 - β)⁻¹ * (p - β + (1 - p)) = 1 by field_simp; ring]
                simp
              have hνP : IsProbabilityMeasure ν := ⟨hνuniv⟩
              have hνtail : RUCVaR.MinFormula.IsBetaTailDistribution P f β x ν := by
                refine ⟨hνP, fun a => ?_⟩
                rw [measureReal_def, hνIic, ENNReal.toReal_ofReal]
                simp only [RUCVaR.MinFormula.PsiBeta]
                split_ifs with ha
                · exact le_refl _
                · apply div_nonneg _ hb1.le
                  rw [hPsi]; linarith [hmono v a (not_lt.1 ha)]
              have hex : ∃ μ', RUCVaR.MinFormula.IsBetaTailDistribution P f β x μ' := ⟨ν, hνtail⟩
              have htail : RUCVaR.MinFormula.tailDist P f β x = ν := by
                unfold RUCVaR.MinFormula.tailDist
                rw [dif_pos hex]
                obtain ⟨hP', hI'⟩ := hex.choose_spec
                apply Measure.ext_of_Iic
                intro a
                rw [← ofReal_measureReal (measure_ne_top _ _), hI', hνIic]
              have hCVaR : RUCVaR.MinFormula.CVaR P f β x =
                  (1 - β)⁻¹ * ((p - β) * v + ∫ z in Set.Ioi v, z ∂μ) := by
                simp only [RUCVaR.MinFormula.CVaR, htail, hν]
                rw [integral_smul_measure, integral_add_measure, integral_smul_measure, integral_dirac]
                · rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith),
                    smul_eq_mul, smul_eq_mul]
                · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
                · exact hid.restrict
              have hFv : RUCVaR.MinFormula.Fbeta P f β x v = RUCVaR.MinFormula.CVaR P f β x := by
                rw [hF, hCVaR, hGv]
                field_simp
                ring
              have hup : ∀ α, v ≤ α →
                  ∫ z, max (z - v) 0 ∂μ - (α - v) * (1 - p) ≤ ∫ z, max (z - α) 0 ∂μ := by
                intro α hα
                have : ∫ z, (max (z - v) 0 - (Set.Ioi v).indicator (fun _ => α - v) z) ∂μ ≤
                    ∫ z, max (z - α) 0 ∂μ := by
                  apply integral_mono ((hGint v).sub ((integrable_const _).indicator measurableSet_Ioi))
                    (hGint α)
                  intro z
                  simp only [Pi.sub_apply]
                  by_cases hz : v < z
                  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hz), max_eq_left (by linarith : (0:ℝ) ≤ z - v)]
                    linarith [le_max_left (z - α) 0]
                  · rw [Set.indicator_of_notMem (fun h => hz (Set.mem_Ioi.1 h)), max_eq_right (by linarith [not_lt.1 hz] : z - v ≤ 0)]
                    linarith [le_max_right (z - α) 0]
                rw [integral_sub (hGint v) ((integrable_const _).indicator measurableSet_Ioi),
                  integral_indicator_const _ measurableSet_Ioi, hIoi, smul_eq_mul] at this
                linarith
              have hdown : ∀ α, α ≤ v →
                  ∫ z, max (z - v) 0 ∂μ + (v - α) * μ.real (Set.Ici v) ≤ ∫ z, max (z - α) 0 ∂μ := by
                intro α hα
                have : ∫ z, (max (z - v) 0 + (Set.Ici v).indicator (fun _ => v - α) z) ∂μ ≤
                    ∫ z, max (z - α) 0 ∂μ := by
                  apply integral_mono ((hGint v).add ((integrable_const _).indicator measurableSet_Ici))
                    (hGint α)
                  intro z
                  simp only [Pi.add_apply]
                  by_cases hz : v ≤ z
                  · rw [Set.indicator_of_mem (Set.mem_Ici.2 hz), max_eq_left (by linarith : (0:ℝ) ≤ z - v),
                      max_eq_left (by linarith : (0:ℝ) ≤ z - α)]
                    linarith
                  · rw [Set.indicator_of_notMem (fun h => hz (Set.mem_Ici.1 h)),
                      max_eq_right (by linarith [not_le.1 hz] : z - v ≤ 0)]
                    linarith [le_max_right (z - α) 0]
                rw [integral_add (hGint v) ((integrable_const _).indicator measurableSet_Ici),
                  integral_indicator_const _ measurableSet_Ici, smul_eq_mul] at this
                linarith
              refine ⟨fun α => ?_, hFv⟩
              rw [← hFv, hF, hF]
              rcases le_total v α with hα | hα
              · have h1 := hup α hα
                have h2 : (1 - β)⁻¹ * (1 - p) ≤ 1 := by rw [inv_mul_le_iff₀ hb1]; linarith
                have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hb1.le)
                have h4 : (α - v) * ((1 - β)⁻¹ * (1 - p)) ≤ (α - v) * 1 :=
                  mul_le_mul_of_nonneg_left h2 (by linarith)
                nlinarith
              · have h1 := hdown α hα
                have h2 : 1 ≤ (1 - β)⁻¹ * μ.real (Set.Ici v) := by
                  rw [le_inv_mul_iff₀ hb1]; linarith
                have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hb1.le)
                have h4 : (v - α) * 1 ≤ (v - α) * ((1 - β)⁻¹ * μ.real (Set.Ici v)) :=
                  mul_le_mul_of_nonneg_left h2 (by linarith)
                nlinarith
            have hinf : ∀ x ∈ X, (⨅ α : ℝ, (RUCVaR.MinFormula.Fbeta P f β x α : EReal)) =
                (RUCVaR.MinFormula.CVaR P f β x : EReal) := by
              intro x hx
              apply le_antisymm
              · rw [← (key x hx).2]; exact iInf_le _ _
              · exact le_iInf fun α => EReal.coe_le_coe_iff.2 ((key x hx).1 α)
            refine ⟨?_, ?_⟩
            · exact iInf_congr fun x => iInf_congr fun hx => (hinf x hx).symm
            · intro xs αs
              constructor
              · rintro ⟨hxs, hmin⟩
                have hmin' := isMinOn_iff.1 hmin
                have hval : RUCVaR.MinFormula.Fbeta P f β xs αs = RUCVaR.MinFormula.CVaR P f β xs := by
                  apply le_antisymm
                  · have := hmin' (xs, RUCVaR.MinFormula.VaR P f β xs) ⟨hxs, Set.mem_univ _⟩
                    simp only at this
                    rw [(key xs hxs).2] at this
                    exact this
                  · exact (key xs hxs).1 αs
                refine ⟨hxs, isMinOn_iff.2 fun x hx => ?_, isMinOn_iff.2 fun α _ => ?_⟩
                · have := hmin' (x, RUCVaR.MinFormula.VaR P f β x) ⟨hx, Set.mem_univ _⟩
                  simp only at this
                  rw [(key x hx).2, hval] at this
                  exact this
                · rw [hval]; exact (key xs hxs).1 α
              · rintro ⟨hxs, hmin1, hmin2⟩
                refine ⟨hxs, isMinOn_iff.2 ?_⟩
                rintro ⟨x, α⟩ ⟨hx, -⟩
                have h1 := isMinOn_iff.1 hmin2 (RUCVaR.MinFormula.VaR P f β xs) (Set.mem_univ _)
                have h2 := isMinOn_iff.1 hmin1 x hx
                have h3 := (key x hx).1 α
                rw [(key xs hxs).2] at h1
                simp only
                linarith
