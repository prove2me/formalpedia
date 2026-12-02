-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.tof_box_int_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:07:52.787276+00:00
-- url     : https://prove2.me/submissions/3a681239-68f0-482a-9792-060725edbfee

import Definitions.hex_66.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddLattice
import Definitions.hex_b9.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealDirection
import Theorems.hex_73.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_I2_contDiff_of_differentiable_fd
import Theorems.hex_89.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_I2_tof_box_measurable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col Topology
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {d : ℕ} {G : V → ℂ} (hG : Differentiable ℂ G)
    {φ : (Fin d → ℝ) → V} (hφ : Continuous φ) :
    Differentiable ℂ (fun v => ∫ t in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}, G (v + φ t)) := by
  intro x₀
  have hcd : ContDiff ℂ (1 : ℕ) G := contDiff_of_differentiable_fd hG 1
  have hG' : Continuous (fderiv ℂ G) := hcd.continuous_fderiv (by norm_num)
  set B := {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} with hB
  have hBsub : B ⊆ Set.Icc 0 1 := fun x hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩
  have hIcc : IsCompact (Set.Icc (0 : Fin d → ℝ) 1) := isCompact_Icc
  have hBm : MeasurableSet B := tof_box_measurable d
  have hfin : volume B < ⊤ := (measure_mono hBsub).trans_lt hIcc.measure_lt_top
  haveI : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hfin.ne
  have hKc : IsCompact ((fun p : V × (Fin d → ℝ) => p.1 + φ p.2) ''
      (Metric.closedBall x₀ 1 ×ˢ Set.Icc 0 1)) :=
    ((isCompact_closedBall x₀ 1).prod hIcc).image (continuous_fst.add (hφ.comp continuous_snd))
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hG'.continuousOn
  have hcont : ∀ x, Continuous fun t => G (x + φ t) := fun x =>
    hG.continuous.comp (continuous_const.add hφ)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict B)
    (F := fun v t => G (v + φ t)) (F' := fun v t => fderiv ℂ G (v + φ t)) (x₀ := x₀)
    (bound := fun _ => C) (Metric.ball_mem_nhds x₀ one_pos)
    (Filter.Eventually.of_forall fun x => (hcont x).aestronglyMeasurable)
    (((hcont x₀).continuousOn.integrableOn_compact hIcc).mono_set hBsub)
    ((hG'.comp (continuous_const.add hφ)).aestronglyMeasurable)
    ((ae_restrict_iff' hBm).2 (Filter.Eventually.of_forall fun t ht x hx =>
      hC _ ⟨(x, t), ⟨Metric.ball_subset_closedBall hx, hBsub ht⟩, rfl⟩))
    (integrable_const C)
    (Filter.Eventually.of_forall fun t x _ => by
      have h1 := (hG (x + φ t)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (φ t))
      simp only [ContinuousLinearMap.comp_id] at h1
      exact h1)
  exact h.differentiableAt
end ReciprocityTheory.ChartRestriction.G.I2
