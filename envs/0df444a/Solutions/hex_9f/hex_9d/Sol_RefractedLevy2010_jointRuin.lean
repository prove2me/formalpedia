-- Prove2me | solution 1 for RefractedLevy2010.jointRuin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:53:38.501205+00:00
-- url     : https://prove2.me/submissions/3bcff89b-900d-42a3-a9af-eaa209361313

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_25.hex_71.Thm_RefractedLevy2010_Bridges_refractedJumpDelta
import Theorems.hex_72.hex_54.Thm_RefractedLevy2010_Bridges_predictablePrestate
import Theorems.hex_f3.hex_d0.Thm_RefractedLevy2010_Bridges_strictLowerJumpDensity
import Theorems.hex_c4.hex_e8.Thm_RefractedLevy2010_Bridges_profitableLowerDensityZero
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X 0 W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) 0 V)
    (hm : Integrable (X.X 1) P) (hprofit : δ < ∫ ω, X.X 1 ω ∂P)
    (hx : 0 ≤ x) (hb : 0 ≤ b)
    (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAneg : A ⊆ Iio 0) (hBpos : B ⊆ Ici 0) :
    P {ω | lower U 0 ω < ⊤ ∧ U (lower U 0 ω).toNNReal ω ∈ A ∧
      leftValue U (lower U 0 ω).toNNReal ω ∈ B} =
      ∫⁻ y in B, X.ν {z | y+z ∈ A} *
        ENNReal.ofReal (w W V δ b x 0 * (1-δ*W (b-y))/(1-δ*W b) -
          kernel W V δ b x y) := by
  let τ := lower U 0
  let Y (ω : Ω) := U (τ ω).toNNReal ω
  let L (ω : Ω) := leftValue U (τ ω).toNNReal ω
  let D (y : ℝ) := w W V δ b x 0 * (1-δ*W (b-y))/(1-δ*W b) - kernel W V δ b x y
  let E : Set Ω := {ω | τ ω < ⊤ ∧ Y ω ∈ A ∧ L ω ∈ B}
  let f : ℝ → ℝ := A.indicator (fun _ => 1)
  let g : ℝ → ℝ := B.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hA
  have hg : Measurable g := measurable_const.indicator hB
  have hν : IsLevyMeasure X.ν :=
    ⟨measure_mono_null (singleton_subset_iff.mpr (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)) X.ν_Ici,
      X.ν_integrable⟩
  letI : SigmaFinite X.ν := hν.sigmaFinite
  have h0 : ∀ᵐ ω ∂P, 0 ≤ U 0 ω := by
    filter_upwards [hU.2.2] with ω hUω
    simpa [hUω 0,X.X_zero ω] using hx
  have hStop := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 0).2
  have hTm : Measurable τ := hStop.measurable.mono hStop.measurableSpace_le le_rfl
  have hY : Measurable Y := hU.2.1.1.comp (hTm.ennreal_toNNReal.prodMk measurable_id)
  have hLe : 𝓕.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) := by
    apply MeasurableSpace.generateFrom_le
    rintro E (⟨C,hC,rfl⟩ | ⟨t,C,hC,rfl⟩)
    · exact (measurableSet_singleton (0 : ℝ≥0)).prod (𝓕.le 0 C hC)
    · exact (measurableSet_Ioi (a := t)).prod (𝓕.le t C hC)
  have hL : Measurable L := ((Bridges.predictablePrestate 𝓕 U hU.1 hU.2.1).mono hLe le_rfl).comp
    (hTm.ennreal_toNNReal.prodMk measurable_id)
  have hE : MeasurableSet E := (measurableSet_lt hTm measurable_const).inter
    ((hY hA).inter (hL hB))
  have hD := Bridges.profitableLowerDensityZero X hcomplete δ b x hδ hb hx hm hprofit W V hW hV U hU
  have H := Bridges.strictLowerJumpDensity X U hU.1 hU.2.1 h0
    (Bridges.refractedJumpDelta X δ b x U hU) 0 _ hD f g hf hg
  change P E = ∫⁻ y in B, X.ν {z | y+z ∈ A} * ENNReal.ofReal (D y)
  calc
    P E = ∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
      rw [lintegral_indicator hE,lintegral_const,one_mul,Measure.restrict_apply_univ]
    _ = _ := by
      convert H using 1
      · apply lintegral_congr
        intro ω
        by_cases ht : τ ω < ⊤ <;> by_cases hy : Y ω ∈ A <;> by_cases hl : L ω ∈ B
        all_goals try simp [E,ht,hy,hl,τ,Y,L,f,g]
        · have hh : U (lower U 0 ω).toNNReal ω < 0 := hAneg hy
          simp [E,ht,hy,hl,τ,Y,L,f,g,hh]
      · rw [← lintegral_indicator hB]
        apply lintegral_congr
        intro y
        by_cases hy : y ∈ B
        · have hy0 : 0 ≤ y := hBpos hy
          have hmA : MeasurableSet {z : ℝ | y+z ∈ A} := measurable_const.add measurable_id hA
          have hneg : {z : ℝ | y+z ∈ A} ⊆ Iio 0 := by
            intro z hz
            have h : y+z < 0 := hAneg hz
            change z < 0
            linarith
          have hInner : (fun z => if y+z < 0 then ENNReal.ofReal (f (y+z)*g y) else 0) =
              {z : ℝ | y+z ∈ A}.indicator (fun _ => (1 : ℝ≥0∞)) := by
            funext z
            by_cases hz : y+z ∈ A
            · have hz0 : y+z < 0 := hAneg hz
              simp [f,g,hy,hz,hz0]
            · simp [f,g,hy,hz]
          rw [indicator_of_mem hy,if_pos hy0,hInner,lintegral_indicator hmA,lintegral_const,one_mul,
            Measure.restrict_apply_univ,Measure.restrict_apply hmA,inter_eq_left.mpr hneg,mul_comm]
        · rw [indicator_of_notMem hy]
          have hI : (fun z => if y+z < 0 then ENNReal.ofReal (f (y+z)*g y) else 0) = fun _ => 0 := by
            funext z
            simp [g,hy]
          rw [hI,lintegral_zero,mul_zero]
