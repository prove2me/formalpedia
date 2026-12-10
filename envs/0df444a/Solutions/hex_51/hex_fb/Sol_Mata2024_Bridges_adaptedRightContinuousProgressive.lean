-- Prove2me | solution 1 for Mata2024.Bridges.adaptedRightContinuousProgressive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:37:48.532152+00:00
-- url     : https://prove2.me/submissions/0668047d-58aa-419f-b066-4fe43eb47835

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} (Z : ℝ≥0→Ω→ℝ) (hZa : Adapted F Z)
    (hZc : ∀ ω t, ContinuousWithinAt (fun s => Z s ω) (Ici t) t) :
    IsStronglyProgressive F Z := by
  obtain ⟨Eval,hEval,hEq⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  intro t
  letI : MeasurableSpace Ω := F t
  let W (p : Iic t × Ω) (s : ℝ≥0) := Z (min s t) p.2
  have hW : Measurable W := by
    apply measurable_pi_lambda
    intro s
    exact ((hZa _).mono (F.mono (min_le_right s t)) le_rfl).comp measurable_snd
  have hc (p : Iic t × Ω) (s : ℝ≥0) : ContinuousWithinAt (W p) (Ici s) s := by
    have hh : ContinuousWithinAt (fun u : ℝ≥0 => min u t) (Ici s) s :=
      (continuous_id.min continuous_const).continuousWithinAt
    have hm : MapsTo (fun u : ℝ≥0 => min u t) (Ici s) (Ici (min s t)) :=
      fun u hu => show min s t ≤ min u t from min_le_min hu le_rfl
    exact (hZc p.2 (min s t)).comp (f := fun u : ℝ≥0 => min u t) hh hm
  have H := hEval.comp (hW.prodMk (continuous_subtype_val.measurable.comp measurable_fst))
  have hF : (fun p : Iic t × Ω => Eval (W p,p.1.val)) =
      fun p : Iic t × Ω => Z p.1.val p.2 := by
    funext p
    rw [hEq (W p) (hc p)]
    dsimp only [W]
    rw [min_eq_left p.1.2]
  change Measurable (fun p : Iic t × Ω => Eval (W p,p.1.val)) at H
  rw [hF] at H
  exact H.stronglyMeasurable
