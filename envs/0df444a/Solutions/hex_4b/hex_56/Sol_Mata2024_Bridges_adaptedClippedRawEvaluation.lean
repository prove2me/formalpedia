-- Prove2me | solution 1 for Mata2024.Bridges.adaptedClippedRawEvaluation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:41.238687+00:00
-- url     : https://prove2.me/submissions/3cae4d84-a5b2-4eb3-ac3d-fc462cc0a5f7

import Theorems.hex_38.hex_88.Thm_Mata2024_Bridges_rawPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (Z : ℝ≥0→Ω→ℝ) (hZ : Adapted F Z)
    (hC : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => Z s ω) (Ici t) t)
    (u : ℝ≥0) :
    ∃ G : ℝ≥0×Ω→ℝ, Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod (F u)] G ∧
      ∀ᵐ ω ∂P, ∀ t, G (t,ω) = Z (min u t) ω := by
  obtain ⟨W,hmW,hW⟩ := Mata2024.Bridges.rawPathEvaluation
  let Y (ω : Ω) (s : ℝ≥0) := Z (min u s) ω
  let G (z : ℝ≥0×Ω) := W (z.1,Y z.2)
  have hmY : Measurable[F u] Y :=
    @measurable_pi_lambda Ω ℝ≥0 (fun _ => ℝ) (F u) (fun _ => inferInstance) Y
      (fun s => (hZ (min u s)).mono (F.mono (min_le_left _ _)) le_rfl)
  letI : MeasurableSpace Ω := F u
  have hmG : Measurable G := hmW.comp (measurable_fst.prodMk (hmY.comp measurable_snd))
  refine ⟨G,hmG,?_⟩
  filter_upwards [hC] with ω ho
  have h (t : ℝ≥0) : ContinuousWithinAt (Y ω) (Ici t) t :=
    (ho (min u t)).comp (continuous_const.min continuous_id).continuousWithinAt
      (fun s hs => min_le_min_left u hs)
  intro t
  exact hW _ h t
