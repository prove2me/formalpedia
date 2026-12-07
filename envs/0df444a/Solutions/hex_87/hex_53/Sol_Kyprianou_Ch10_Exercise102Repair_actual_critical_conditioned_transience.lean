-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.actual_critical_conditioned_transience
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T06:21:20.383913+00:00
-- url     : https://prove2.me/submissions/f2d825b6-b68e-441c-930d-8c60dea9df75

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_5b.hex_aa.Thm_Kyprianou_Ch10_result_10_11_v2
import Theorems.hex_8f.hex_25.Thm_Kyprianou_Ch10_Bridges_conditionedAliveDensityMeasurable
import Theorems.hex_3a.hex_7d.Thm_Kyprianou_Ch10_Bridges_conditioned_levy_never_strict_negative
import Theorems.hex_f3.hex_3a.Thm_Kyprianou_Ch10_Exercise102Repair_conditioned_occupation_forces_unbounded_range
import Theorems.hex_43.hex_ee.Thm_Kyprianou_Ch10_Exercise102Repair_actual_conditioned_escape

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0)
    (hs : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope)
    (hCritical : CriticalMechanism (Mechanism.psi T))
    (x : Time) (hx : 0 < x) (C : Conditioning.CandidateLaw Ω)
    (hC : IsLevyConditioning X x C) (W : Time → ℝ)
    (hc : Continuous W) (hWn : ∀ a, 0 ≤ W a)
    (hOcc : ∀ b : ℝ, 0 ≤ b →
       (∫⁻ t in Ici (0 : ℝ), C.tilted {w | X.path (Real.toNNReal t) w ∈ Icc (0 : ℝ) b}) =
        ∫⁻ y in Icc (0 : ℝ) b, ENNReal.ofReal ((y/(x : ℝ)) *
         (W (Real.toNNReal y) - (if y < (x : ℝ) then 0 else W (Real.toNNReal (y-(x : ℝ))))))) :
    C.tilted univ = 1 ∧
      (∀ᵐ w ∂C.tilted, Tendsto (fun t : Time => X.path t w) atTop atTop) ∧
      C.tilted {w | Tendsto (fun t : Time => X.path t w) atTop atTop} = 1 := by
  have hd (t : Time) (B : Set Ω) (ht : 0 < t) (hB : MeasurableSet[levyNaturalPast X t] B) :
      C.tilted B = ∫⁻ w in B, levyDensity X x t w ∂X.law (x : ℝ) :=
    hC.2.2 t B ht (by rwa [hC.2.1])
  have hMass : C.tilted univ = 1 := by
    have H := ((Kyprianou.Ch10.result_10_11_v2 Ω m X T hX hL hk hs x 1 hx zero_lt_one).1).2 hCritical
    rw [hd 1 univ zero_lt_one MeasurableSet.univ]
    exact ((Kyprianou.Ch10.Bridges.conditionedAliveDensityMeasurable X hX x 1).2 univ MeasurableSet.univ).symm.trans H
  have hS := Kyprianou.Ch10.Bridges.conditioned_levy_never_strict_negative X hX x C.tilted hd
  have hN : ∀ᵐ w ∂C.tilted, ∀ t : ℝ, 0 ≤ t → 0 ≤ X.path (Real.toNNReal t) w := by
    filter_upwards [hS] with w hw t _
    by_contra! h
    have hle : Levy.firstStrictNegative X.path w ≤ (Real.toNNReal t : Mass) :=
      sInf_le ⟨ENNReal.coe_ne_top, by simpa using h⟩
    exact ENNReal.coe_ne_top (top_le_iff.mp (hw ▸ hle))
  have hU := Kyprianou.Ch10.Exercise102Repair.conditioned_occupation_forces_unbounded_range C.tilted
    (fun t : ℝ => X.path (Real.toNNReal t)) W hc hWn (x : ℝ) (by exact_mod_cast hx) hN hOcc
  have hE := Kyprianou.Ch10.Exercise102Repair.actual_conditioned_escape X hX x hx C hC hMass.le hS hU
  have hEq : {w | Tendsto (fun t : Time => X.path t w) atTop atTop} =ᵐ[C.tilted] univ := by
    filter_upwards [hE] with w hw
    exact propext (iff_of_true hw (mem_univ w))
  exact ⟨hMass,hE,(measure_congr hEq).trans hMass⟩
