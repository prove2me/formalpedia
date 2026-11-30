-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.tof_coeff_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:34:39.308058+00:00
-- url     : https://prove2.me/submissions/01168675-c09b-46c1-bf4a-8f51a168af66

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Theorems.hex_89.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_I2_tof_box_measurable
import Theorems.hex_7a.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_I2_tof_mFourier_torMk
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
theorem _root_.solution {d : ℕ} (f : C(UnitAddTorus (Fin d), ℂ)) (F : (Fin d → ℝ) → ℂ)
    (hfx : ∀ y, f (tof_torMk d y) = F y) (n : Fin d → ℤ) :
    mFourierCoeff f n = ∫ x in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1},
      cexp (-(2 * Real.pi * I * ∑ i, (n i : ℂ) * x i)) * F x := by
  have key : ∀ x ∈ {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1},
      mFourier (-n) (tof_torMk d x) • f (tof_torMk d x) =
        cexp (-(2 * Real.pi * I * ∑ i, (n i : ℂ) * x i)) * F x := by
    intro x _
    rw [hfx, tof_mFourier_torMk, smul_eq_mul]
    congr 2
    first
    | simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]
    | (simp [Finset.sum_neg_distrib]; ring)
  have e : mFourierCoeff f n = ∫ t, mFourier (-n) t • f t := rfl
  rw [e]
  refine (integral_torus_eq_setIntegral_Ioc_torMk (fun t => mFourier (-n) t • f t)
    ((mFourier (-n)).continuous.smul f.continuous)).trans ?_
  first
  | exact setIntegral_congr_fun (tof_box_measurable d) key
  | exact setIntegral_congr (tof_box_measurable d) key
  | exact setIntegral_congr_fun₀ (tof_box_measurable d).nullMeasurableSet key
end ReciprocityTheory.ChartRestriction.G.I2
