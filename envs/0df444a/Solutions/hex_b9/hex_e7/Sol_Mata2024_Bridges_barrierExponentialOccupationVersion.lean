-- Prove2me | solution 1 for Mata2024.Bridges.barrierExponentialOccupationVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:03:07.558793+00:00
-- url     : https://prove2.me/submissions/955f1258-8c88-4f6b-9e23-11b353869a4b

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_37.hex_51.Thm_Mata2024_Bridges_exponentialProductOccupationAtRate
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (α a x : ℝ) (hα : 0<α) (ha : 0<a)
    (w : ℝ→ℝ) (hw : ContinuousOn w (Ici 0))
    (V : Ω×ℝ→ℝ) (hmV : Measurable V) (hV : ∀ᵐ ω ∂P, ∀ t,
      V (ω,t)=reserve M x (barrier M a x) t.toNNReal ω) :
    let μ := P.prod (expMeasure α)
    Integrable (fun z => w (V z)) μ ∧
      (∫ z, w (V z) ∂μ) = α*fullOccupation M α x (barrier M a x) w := by
  dsimp only
  let μ := P.prod (expMeasure α)
  letI : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let π := barrier M a x
  let f (z : ℝ) := w (max 0 z)
  have hfc : Continuous f :=
    hw.comp_continuous (continuous_const.max continuous_id) (fun y => le_max_left 0 y)
  have hB := (Noba2021.reflection_exists P F N a x (Or.inl ha)).1.2
  have H (ω : Ω) (hω : ∀ t,V (ω,t)=reserve M x π t.toNNReal ω)
      (hb : ∀ t : ℝ≥0,reserve M x π t ω∈Icc 0 a) (t : ℝ) :
      V (ω,t)∈Icc 0 a := by rw [hω]; exact hb _
  have hJ : ∀ᵐ ω ∂P, ∀ t,V (ω,t)∈Icc 0 a := by
    filter_upwards [hV,hB] with ω ho hb
    exact H ω ho hb.1
  have hK : ∀ᵐ z ∂μ,V z∈Icc 0 a :=
    (Measure.quasiMeasurePreserving_fst.ae hJ).mono (fun z hz => by
      obtain ⟨ω,t⟩ := z
      exact hz t)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hfc.continuousOn (s:=Icc 0 a))
  have hi : Integrable (fun z => f (V z)) μ :=
    Integrable.of_bound (hfc.measurable.comp hmV).aestronglyMeasurable C (hK.mono (fun z hz => hC _ hz))
  have he : (fun z => f (V z)) =ᵐ[μ] fun z => w (V z) :=
    hK.mono (fun z hz => by simp only [f,max_eq_right hz.1])
  refine ⟨hi.congr he,?_⟩
  rw [← integral_congr_ae he]
  have H₀ := Mata2024.Bridges.exponentialProductOccupationAtRate P α hα
    (fun z => f (V z)) (hfc.measurable.comp hmV) hi
  rw [H₀]
  congr 1
  unfold fullOccupation occupation
  apply integral_congr_ae
  filter_upwards [hV,hJ] with ω ho hj
  apply setIntegral_congr_fun measurableSet_Ici
  intro t _
  have ht : (t.toNNReal:WithTop ℝ≥0)<⊤ := WithTop.coe_lt_top _
  dsimp only [f]
  rw [if_pos ht,← ho t,max_eq_right (hj t).1]
