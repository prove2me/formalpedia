-- Prove2me | solution 1 for Mata2024.Bridges.rawLevyFixedLevelOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:13:12.283618+00:00
-- url     : https://prove2.me/submissions/aa09b2b8-0bc6-4593-a7c4-571ce2442ef3

import Theorems.hex_38.hex_88.Thm_Mata2024_Bridges_rawPathEvaluation
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (μ : Measure ℝ) [SFinite μ]
    (hLevel : ∀ a : ℝ, ∀ᵐ t ∂μ, P {ω | M.X t.toNNReal ω = a} = 0) :
    let D := P.map (fun ω u => M.X u ω)
    ∃ G : ℝ≥0×(ℝ≥0→ℝ)→ℝ, Measurable G ∧
      (∀ X : ℝ≥0→ℝ,(∀ t, ContinuousWithinAt X (Ici t) t) → ∀ t,G (t,X) = X t) ∧
      ∀ a : ℝ, (D.prod μ) {z | G (z.2.toNNReal,z.1) = a} = 0 := by
  dsimp only
  let X (ω : Ω) (t : ℝ≥0) := M.X t ω
  let D := P.map X
  have hmX : Measurable X := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  letI : IsProbabilityMeasure D := Measure.isProbabilityMeasure_map hmX.aemeasurable
  obtain ⟨G,hmG,hG⟩ := Mata2024.Bridges.rawPathEvaluation
  refine ⟨G,hmG,hG,fun a => ?_⟩
  let K : Set ((ℝ≥0→ℝ)×ℝ) := {z | G (z.2.toNNReal,z.1) = a}
  have hmK : MeasurableSet K := measurableSet_eq_fun
    (hmG.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)) measurable_const
  change (D.prod μ) K = 0
  rw [Measure.prod_apply_symm hmK]
  have h (t : ℝ) : D ((fun u => (u,t)) ⁻¹' K) = P {ω | M.X t.toNNReal ω = a} := by
    have H : MeasurableSet ((fun u : ℝ≥0→ℝ => (u,t)) ⁻¹' K) :=
      hmK.preimage (measurable_id.prodMk measurable_const)
    rw [show D = P.map X from rfl,Measure.map_apply hmX H]
    apply measure_congr
    filter_upwards [M.levy.cadlag_ae] with ω ho
    change (G (t.toNNReal,X ω) = a) = (M.X t.toNNReal ω = a)
    rw [hG (X ω) (fun u => (ho u).1)]
  simp_rw [h]
  rw [lintegral_congr_ae (hLevel a),lintegral_zero]
