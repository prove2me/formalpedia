-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_triplet_from_compensated_compact_representation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T23:51:32.087572+00:00
-- url     : https://prove2.me/submissions/4d8ca8a6-54b4-4277-ad74-8468c11b6b66

import Theorems.hex_54.hex_ed.Thm_Kyprianou_Ch10_Grey_exp_compensator_change_integrable
import Theorems.hex_86.hex_0d.Thm_Kyprianou_Ch10_Grey_continuous_compensated_laplace_kernel_extended
import Theorems.hex_63.hex_7b.Thm_Kyprianou_Ch10_Grey_reweight_compact_measure_to_levy_measure
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    (μ : Measure Mass) [IsFiniteMeasure μ] (hInf : μ {⊤} = 0)
    (ψ : Time → ℝ) (h0 : ψ 0 ≤ 0)
    (hrep : ∀ q : Time, 0 < q →
      (∫ z, (if z = 0 then (q:ℝ)*((q:ℝ)-1)/2 else if z = ⊤ then (q:ℝ)-1 else
        (Real.exp (-((q:ℝ)*z.toReal)) - 1 + (q:ℝ)*(1-Real.exp (-z.toReal))) /
          (1-Real.exp (-z.toReal))^2) ∂μ) =
      ψ q - ψ 0 + (q:ℝ)*(ψ 0 - ψ 1)) :
    ∃ T : Mechanism.Parameters, Mechanism.psi T = ψ := by
  obtain ⟨π,hπ,hInt,hChange⟩ := Kyprianou.Ch10.Grey.reweight_compact_measure_to_levy_measure μ
  let k := Real.toNNReal (-ψ 0)
  let σ := (μ {0}).toNNReal
  let T0 : Mechanism.Parameters := ⟨k,0,σ,π,hπ,hInt⟩
  let D := fun z : Time => 1 - Real.exp (-(z:ℝ)) - (if z < 1 then (z:ℝ) else 0)
  let b := ψ 1 - ψ 0 - (σ:ℝ)/2 + ∫ z, D z ∂π
  let T : Mechanism.Parameters := ⟨k,-b,σ,π,hπ,hInt⟩
  refine ⟨T,funext ?_⟩
  intro q
  have hk : (k : ℝ) = -ψ 0 := Real.coe_toNNReal _ (neg_nonneg.mpr h0)
  by_cases hq : q = 0
  · subst q
    simp [Mechanism.psi, Mechanism.jumpIntegrand, T, hk]
  have hqp : 0 < q := pos_iff_ne_zero.mpr hq
  let G := fun z : Mass => if z = 0 then (q:ℝ)*((q:ℝ)-1)/2 else if z = ⊤ then (q:ℝ)-1 else
        (Real.exp (-((q:ℝ)*z.toReal)) - 1 + (q:ℝ)*(1-Real.exp (-z.toReal))) /
          (1-Real.exp (-z.toReal))^2
  let J := fun z : Time => Real.exp (-((q:ℝ)*(z:ℝ))) - 1 + (q:ℝ)*(1-Real.exp (-(z:ℝ)))
  have hJm : Measurable J := by unfold J; fun_prop
  have hG : Continuous G := Kyprianou.Ch10.Grey.continuous_compensated_laplace_kernel_extended q (by exact_mod_cast hqp)
  have hGi : Integrable G μ := hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace G)
  have hNJ : (∫ z, J z ∂π) = ∫ z in Ioo (0:Mass) ⊤, G z ∂μ := by
    rw [hChange J hJm]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    have hz0 : z ≠ 0 := hz.1.ne'
    have hzt : z ≠ ⊤ := hz.2.ne
    simp only [G, hz0, hzt, if_false, J, ENNReal.coe_toNNReal_eq_toReal, div_eq_mul_inv]
    ring
  have hGsplit : (∫ z, G z ∂μ) = (σ:ℝ)*((q:ℝ)*((q:ℝ)-1)/2) + ∫ z, J z ∂π := by
    have hS : ({0} : Set Mass)ᶜ =ᵐ[μ] Ioo (0:Mass) ⊤ := by
      have ha : ∀ᵐ z ∂μ, z ≠ ⊤ := ae_iff.mpr (by simpa using hInf)
      filter_upwards [ha] with z hz
      change (z ∉ ({0}:Set Mass)) = (z ∈ Ioo (0:Mass) ⊤)
      apply propext
      constructor
      · intro h
        exact ⟨pos_iff_ne_zero.mpr h,lt_top_iff_ne_top.mpr hz⟩
      · exact fun hz' => hz'.1.ne'
    have hSC : (∫ z in ({0}:Set Mass)ᶜ, G z ∂μ) = ∫ z in Ioo (0:Mass) ⊤, G z ∂μ :=
      setIntegral_congr_set hS
    rw [← integral_add_compl (measurableSet_singleton (0:Mass)) hGi,
      hSC, ← hNJ, integral_singleton, smul_eq_mul]
    simp only [G, if_pos rfl, σ, ENNReal.coe_toNNReal_eq_toReal, measureReal_def]
  have hJi : (∫ z, J z ∂π) = (∫ z, Mechanism.jumpIntegrand q z ∂π) + (q:ℝ)*(∫ z, D z ∂π) := by
    have hStd : Integrable (Mechanism.jumpIntegrand q) π :=
      (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T0).1 q
    have hD : Integrable D π := Kyprianou.Ch10.Grey.exp_compensator_change_integrable T0
    have hEq : J = fun z => Mechanism.jumpIntegrand q z + (q:ℝ)*D z := by
      funext z
      by_cases hz : z < 1 <;> simp only [J,D,Mechanism.jumpIntegrand,hz,if_false,if_true,neg_mul] <;> ring
    rw [hEq, integral_add hStd (hD.const_mul _), integral_const_mul]
  have hr := hrep q hqp
  change (∫ z, G z ∂μ) = _ at hr
  rw [hGsplit, hJi] at hr
  change -(k:ℝ) - (-b) * (q:ℝ) + (σ:ℝ)*(q:ℝ)^2/2 +
      (∫ z, Mechanism.jumpIntegrand q z ∂π) = ψ q
  rw [hk]
  dsimp only [b]
  linarith
