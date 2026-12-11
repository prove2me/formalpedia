-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.actual_conditioned_levy_occupation_density_clean2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T16:44:46.791528+00:00
-- url     : https://prove2.me/submissions/e2edf0bd-4564-4954-abe2-a6ede0960994

--
-- CLEAN RE-PUBLICATION, SECOND GENERATION (campaign round 59, route B6b).
-- First generation card : Kyprianou.Ch10.Exercise102Repair.actual_conditioned_levy_occupation_density_clean
-- Original card        : Kyprianou.Ch10.Exercise102Repair.actual_conditioned_levy_occupation_density
-- Original proof       : submission 5045acb2-9363-454a-8f15-43d4ac138f6b by WillR (2026-12-07T01:46:12.036566+00:00)
-- Same statement, same mathematics.  The only change: this card names its
-- children by their second-generation names, so that the historical
-- decomposition rows of the original cards - the rows that carried the
-- false-as-typed children - are not reproduced.
-- Attribution: the proof above is the work of WillR.
--

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_9e.hex_76.Thm_Kyprianou_Ch10_Exercise102Repair_actual_upper_killed_occupation_clean2
import Theorems.hex_41.hex_0d.Thm_Kyprianou_Ch10_Exercise102Repair_levy_conditioned_measure_sigma_finite
import Theorems.hex_b5.hex_fb.Thm_Kyprianou_Ch10_Exercise102Repair_levy_conditioned_occupation_from_killed_density
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning IsZeroScaleFunction)

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0)
    (hs : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope)
    (hg : MechanismGrows T)
    (x : Time) (hx : 0 < x) (C : Conditioning.CandidateLaw Ω)
    (W : Time → ℝ) (hC : IsLevyConditioning X x C) (hW : IsZeroScaleFunction T W)
    (hc : Continuous W) (hWp : ∀ a : Time, 0 < a → 0 < W a)
    (B : Set ℝ) (hB : MeasurableSet B) :
    (∫⁻ t in Ici (0 : ℝ), C.tilted {w | X.path (Real.toNNReal t) w ∈ B}) =
      ∫⁻ y in B ∩ Ici (0 : ℝ), ENNReal.ofReal ((y / (x : ℝ)) *
        (W (Real.toNNReal y) - (if y < (x : ℝ) then 0 else W (Real.toNNReal (y-(x : ℝ)))))) := by
  have hJ : Measurable (fun p : Time × Ω => X.path p.1 p.2) :=
    AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X.path
      X.coordinate_measurable hX.1
  letI : SigmaFinite C.tilted :=
    Kyprianou.Ch10.Exercise102Repair.levy_conditioned_measure_sigma_finite X x hx C hC
  let d : ℝ → ℝ := fun y => W (Real.toNNReal y) -
      (if y < (x : ℝ) then 0 else W (Real.toNNReal (y-(x : ℝ))))
  have hd : Measurable d := (hc.measurable.comp continuous_real_toNNReal.measurable).sub
    (Measurable.ite measurableSet_Iio measurable_const (hc.measurable.comp
      (continuous_real_toNNReal.measurable.comp (measurable_id.sub_const (x : ℝ)))))
  exact Kyprianou.Ch10.Exercise102Repair.levy_conditioned_occupation_from_killed_density
    X hX hJ x hx C hC d hd
    (fun A hA => Kyprianou.Ch10.Exercise102Repair.actual_upper_killed_occupation_clean2
      X T hX hJ hL hk hg hs x hx W hW hc hWp A hA) B hB
