-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.tof_torus_parseval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:51:25.020582+00:00
-- url     : https://prove2.me/submissions/95619cb4-d7c5-4029-99d0-f2092e18b3de

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Theorems.hex_2a.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_I2_tof_torLift_mk
import Theorems.hex_a3.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_I2_tof_coeff_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex UnitAddTorus Topology
noncomputable section
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_9
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_10
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_12
private theorem measurePreserving_coe_unitAddCircle_restrict_Ioc :
    MeasurePreserving (fun x : ℝ => (x : UnitAddCircle)) (volume.restrict (Set.Ioc (0 : ℝ) 1))
      (volume : Measure UnitAddCircle) := by
  have h := AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [zero_add] at h
  convert h using 1
  all_goals (try (rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]))
  all_goals (try rfl)
private theorem measurePreserving_torMk_restrict_Ioc (d : ℕ) :
    MeasurePreserving (tof_torMk d)
      ((volume : Measure (Fin d → ℝ)).restrict {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1})
      (volume : Measure (UnitAddTorus (Fin d))) := by
  have hbox : {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin d => Set.Ioc (0 : ℝ) 1) := by
    ext x
    simp
  rw [hbox, show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ => volume) from rfl,
    Measure.restrict_pi_pi]
  first
  | exact measurePreserving_pi _ _ (fun _ => measurePreserving_coe_unitAddCircle_restrict_Ioc)
  | exact measurePreserving_pi (fun _ => measurePreserving_coe_unitAddCircle_restrict_Ioc)
private theorem integral_torus_eq_setIntegral_Ioc_torMk {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] (g : UnitAddTorus (Fin d) → E) (hg : Continuous g) :
    ∫ t, g t = ∫ x in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}, g (tof_torMk d x) := by
  have hmp := measurePreserving_torMk_restrict_Ioc d
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]
private theorem hasSum_norm_sq_mFourierCoeff_eq_integral_norm_sq {d : ℕ} (f : C(UnitAddTorus (Fin d), ℂ)) :
    HasSum (fun n : Fin d → ℤ => ‖mFourierCoeff f n‖ ^ 2) (∫ t, ‖f t‖ ^ 2) := by
  have hae : (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ f :
      UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] f := by
    first
    | exact ContinuousMap.coeFn_toLp f
    | exact ContinuousMap.coeFn_toLp (μ := volume) f
    | exact ContinuousMap.coeFn_toLp ℂ f
    | exact ContinuousMap.coeFn_toLp _ _ _ f
  have h := hasSum_sq_mFourierCoeff
    (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ f)
  have e1 : ∀ n, mFourierCoeff
      (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ f) n =
        mFourierCoeff f n := by
    intro n
    first
    | exact mFourierCoeff_toLp f n
    | exact mFourierCoeff_toLp n
    | exact mFourierCoeff_toLp (f := f) n
    | simp [mFourierCoeff_toLp]
  have e2 : ∫ t, ‖(ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ f) t‖ ^ 2
      = ∫ t, ‖f t‖ ^ 2 :=
    integral_congr_ae (hae.mono fun t ht => by simp only [ht])
  simp only [e1] at h
  rw [e2] at h
  exact h
end
end ReciprocityTheory.ChartRestriction.G.I2
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex UnitAddTorus Topology
noncomputable section
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_9
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_10
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_12
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution {d : ℕ} (F : (Fin d → ℝ) → ℂ) (hF : Continuous F)
    (hper : ∀ (x : Fin d → ℝ) (n : Fin d → ℤ), F (x + fun i => (n i : ℝ)) = F x) :
    HasSum (fun n : Fin d → ℤ => ‖∫ x in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1},
      cexp (-(2 * Real.pi * I * ∑ i, (n i : ℂ) * x i)) * F x‖ ^ 2)
      (∫ x in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}, ‖F x‖ ^ 2) := by
  obtain ⟨f, hfx⟩ : ∃ f : C(UnitAddTorus (Fin d), ℂ), ∀ y, f (tof_torMk d y) = F y :=
    ⟨tof_torLift F hF hper, tof_torLift_mk F hF hper⟩
  have hp := hasSum_norm_sq_mFourierCoeff_eq_integral_norm_sq f
  have e2 : ∫ t, ‖f t‖ ^ 2 = ∫ x in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}, ‖F x‖ ^ 2 :=
    (integral_torus_eq_setIntegral_Ioc_torMk (fun t => ‖f t‖ ^ 2) (f.continuous.norm.pow 2)).trans
      (congrArg (integral _) (funext fun x => by simp only [hfx]))
  rw [e2] at hp
  simpa only [tof_coeff_eq f F hfx] using hp
end ReciprocityTheory.ChartRestriction.G.I2
