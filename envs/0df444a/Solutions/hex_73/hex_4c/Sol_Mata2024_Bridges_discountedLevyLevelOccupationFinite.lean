-- Prove2me | solution 1 for Mata2024.Bridges.discountedLevyLevelOccupationFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:58.279739+00:00
-- url     : https://prove2.me/submissions/7db0ab6e-d6c6-4d4a-85b8-26cbf2555406

import Theorems.hex_49.hex_a9.Thm_Mata2024_Bridges_levyLevelIntegrableFromUnitMoment
import Theorems.hex_cb.hex_5c.Thm_Mata2024_Bridges_levyAbsoluteMeanLinear
import Theorems.hex_69.hex_e9.Thm_Mata2024_Bridges_discountedAffineTimeIntegrable
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Integrable (M.X 1) P) (q : ℝ) (hq : 0 < q)
    (G : Ω×ℝ≥0→ℝ) (hmG : Measurable G)
    (hG : ∀ᵐ ω ∂P, ∀ t, G (ω,t) = M.X t ω) :
    Integrable (fun z : Ω×ℝ => Real.exp (-q*z.2)*G (z.1,z.2.toNNReal))
      (P.prod (volume.restrict (Ici (0:ℝ)))) := by
  let μ := volume.restrict (Ici (0:ℝ))
  let D (t : ℝ) := Real.exp (-q*t)
  let A (p : ℝ×Ω) := D p.1*G (p.2,p.1.toNNReal)
  have hmD : Measurable D := Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have hmA : Measurable A := (hmD.comp measurable_fst).mul
    (hmG.comp (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst)))
  have hi (t : ℝ≥0) := Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM t
  obtain ⟨C,hC,H⟩ := Mata2024.Bridges.levyAbsoluteMeanLinear P F M hM
  have hA : Integrable A (μ.prod P) := by
    apply (integrable_prod_iff hmA.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun t => ?_),?_⟩
    · exact ((hi t.toNNReal).const_mul (D t)).congr (hG.mono (fun ω h => congrArg (D t*·) (h t.toNNReal).symm))
    · have hJ := ((Mata2024.Bridges.discountedAffineTimeIntegrable q hq).const_mul C)
      refine hJ.mono' hmA.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))] with t ht
      have hEq : (∫ ω,‖A (t,ω)‖ ∂P) = D t*(∫ ω,|M.X t.toNNReal ω| ∂P) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hG] with ω ho
        simp only [A,ho,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ D t from Real.exp_nonneg _)]
      rw [hEq,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (integral_nonneg (fun _ => abs_nonneg _)))]
      have h := mul_le_mul_of_nonneg_left (H t.toNNReal) (Real.exp_nonneg (-q*t))
      rw [Real.coe_toNNReal _ ht] at h
      simpa only [D,mul_left_comm,mul_comm,mul_assoc] using h
  exact hA.swap
