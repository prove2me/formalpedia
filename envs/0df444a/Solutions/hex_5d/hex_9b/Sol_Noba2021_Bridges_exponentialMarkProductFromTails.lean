-- Prove2me | solution 1 for Noba2021.Bridges.exponentialMarkProductFromTails
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:28:57.201686+00:00
-- url     : https://prove2.me/submissions/47938578-cc51-4fe1-8395-98d745668b86

import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : ℝ) (hr : 0<r)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (T J : Ω → ℝ) (hT : AEMeasurable T P) (hJ : AEMeasurable J P)
    (hPos : ∀ᵐ ω ∂P, 0<T ω)
    (hTail : ∀ t≥(0:ℝ), ∀ B : Set ℝ, MeasurableSet B →
      P {ω | t<T ω ∧ J ω∈B}=ENNReal.ofReal (Real.exp (-r*t))*F B) :
    P.map (fun ω => (T ω,J ω))=(expMeasure r).prod F := by
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let μ := P.map (fun ω => (T ω,J ω))
  have hm : AEMeasurable (fun ω => (T ω,J ω)) P := hT.prodMk hJ
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hm
  refine (Measure.prod_eq (μ:=expMeasure r) (ν:=F) (μν:=μ) ?_).symm
  intro A B hA hB
  let Z : Measure ℝ := (μ.restrict (univ ×ˢ B)).map Prod.fst
  let R : Measure ℝ := F B • expMeasure r
  have hZ (S : Set ℝ) (hS : MeasurableSet S) :
      Z S=P {ω | T ω∈S ∧ J ω∈B} := by
    unfold Z μ
    rw [Measure.map_apply measurable_fst hS,
      Measure.restrict_apply (measurable_fst hS)]
    have he : Prod.fst ⁻¹' S ∩ (univ ×ˢ B)=S ×ˢ B := by ext a; simp [Set.mem_prod]
    rw [he,Measure.map_apply_of_aemeasurable hm (hS.prod hB)]
    rfl
  have hBtotal : Z univ=F B := by
    rw [hZ _ MeasurableSet.univ]
    have hAE : {ω | T ω∈(univ : Set ℝ) ∧ J ω∈B}=ᵐ[P] {ω | 0<T ω ∧ J ω∈B} := by
      filter_upwards [hPos] with ω ho
      apply propext
      change (T ω∈(univ : Set ℝ) ∧ J ω∈B) ↔ (0<T ω ∧ J ω∈B)
      simp [ho]
    rw [measure_congr hAE,hTail 0 le_rfl _ hB]
    simp
  have hR (t : ℝ) (ht : 0≤t) : R (Ioi t)=ENNReal.ofReal (Real.exp (-r*t))*F B := by
    simp only [R,Measure.smul_apply,smul_eq_mul]
    rw [AvramDividend.Classical.avram_ws01e_b_expMeasure_strict_survival_real r t hr ht,mul_comm,neg_mul]
  have hIoi (t : ℝ) : Z (Ioi t)=R (Ioi t) := by
    by_cases ht : 0≤t
    · rw [hZ _ measurableSet_Ioi,hR _ ht]
      exact hTail t ht _ hB
    · have hZR (s : ℝ) (hs : s≤0) : Z (Ioi s)=F B := by
        rw [hZ _ measurableSet_Ioi,← hBtotal,hZ _ MeasurableSet.univ]
        apply measure_congr
        filter_upwards [hPos] with ω ho
        apply propext
        change (T ω∈Ioi s ∧ J ω∈B) ↔ (T ω∈(univ : Set ℝ) ∧ J ω∈B)
        simp [hs.trans_lt ho]
      have hR0 : R (Ioi (0:ℝ))=F B := by rw [hR 0 le_rfl]; simp
      have hU : R univ=F B := by simp [R]
      have hMono := measure_mono (μ:=R) (Ioi_subset_Ioi (le_of_not_ge ht))
      rw [hR0] at hMono
      have hUpper : R (Ioi t)≤F B := by rw [← hU]; exact measure_mono (subset_univ _)
      exact (hZR t (le_of_not_ge ht)).trans ((le_antisymm hUpper hMono).symm)
  have hU : R univ=F B := by simp [R]
  haveI : IsFiniteMeasure Z := ⟨by rw [hBtotal]; exact measure_lt_top F _⟩
  haveI : IsFiniteMeasure R := ⟨by rw [hU]; exact measure_lt_top F _⟩
  have he : Z=R := by
    apply Measure.ext_of_Iic
    intro t
    rw [← compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top Z _),
      measure_compl measurableSet_Ioi (measure_ne_top R _),hIoi,hBtotal,hU]
  have hZA : Z A = μ (A ×ˢ B) := by
    unfold Z
    rw [Measure.map_apply measurable_fst hA,Measure.restrict_apply (measurable_fst hA)]
    congr 1
    ext a
    simp [Set.mem_prod]
  rw [← hZA,he,Measure.smul_apply,smul_eq_mul,mul_comm]
