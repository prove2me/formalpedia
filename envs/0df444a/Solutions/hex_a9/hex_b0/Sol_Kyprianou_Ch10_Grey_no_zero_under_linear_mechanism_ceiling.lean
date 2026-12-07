-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.no_zero_under_linear_mechanism_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:46:28.753126+00:00
-- url     : https://prove2.me/submissions/cb6d6006-00fc-4af6-a4c4-d098e0ce2b2c

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_af.hex_72.Thm_Kyprianou_Ch10_Grey_actual_finite_extinction_equals_integer_zero_supremum
import Theorems.hex_8d.hex_9d.Thm_Kyprianou_Ch10_Grey_zero_probability_of_unbounded_cumulant
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey
open Kyprianou.Ch10.StageD (extinction extinctionProbability)

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hM : HasPathMarkov Y) (hCd : HasCadlagPaths Y)
    (hY : HasIdentifiedMechanism Y T) (c : ℝ)
    (hC : ∀ q : Time, Mechanism.psi T q ≤ c*(q : ℝ)) (x : Time) (hx : 0 < x) :
    Y.law x {w | ∀ t : Time, 0 < Y.process t w} = 1 := by
  letI := Y.probability x
  obtain ⟨u,hu,hL⟩ := hY
  have hLower (t : Time) (θ : Time) : (θ : ℝ) * Real.exp (-c*(t : ℝ)) ≤ u t θ := by
    let G := fun s : ℝ => Real.exp (c*s) * u s θ
    have hD (r : ℝ) (hr : 0 < r) : HasDerivAt G
        (Real.exp (c*r) * (c*u r θ - Mechanism.psi T (u r θ).toNNReal)) r := by
      have h1 : HasDerivAt (fun s : ℝ => c*s) c r := by
        simpa using (hasDerivAt_id r).const_mul c
      have h2 := (hu.2 r hr.le θ).2.hasDerivAt (Ici_mem_nhds hr)
      have he : Real.exp (c*r)*c*u r θ + Real.exp (c*r)*(-Mechanism.psi T (u r θ).toNNReal) =
          Real.exp (c*r)*(c*u r θ - Mechanism.psi T (u r θ).toNNReal) := by ring
      rw [← he]
      exact h1.exp.mul h2
    have hm : MonotoneOn G (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
      · exact (by fun_prop : Continuous (fun r : ℝ => Real.exp (c*r))).continuousOn.mul
          (fun r hr => (hu.2 r hr θ).2.continuousWithinAt)
      · intro s hs
        rw [interior_Ici] at hs
        exact (hD s hs).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        rw [(hD s hs).deriv]
        have H := hC (u s θ).toNNReal
        rw [Real.coe_toNNReal _ (hu.2 s hs.le θ).1] at H
        exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr H)
    have hG : (θ : ℝ) ≤ Real.exp (c*(t : ℝ)) * u t θ := by
      simpa [G,hu.1] using hm (show (0 : ℝ) ∈ Ici 0 by simp) (mem_Ici.mpr t.coe_nonneg) t.coe_nonneg
    have H := (div_le_iff₀ (Real.exp_pos (c*(t : ℝ)))).mpr (by simpa [mul_comm] using hG)
    simpa [div_eq_mul_inv,← Real.exp_neg,neg_mul] using H
  have hZ (t : Time) : Y.law x {w | Y.process t w = 0} = 0 := by
    refine zero_probability_of_unbounded_cumulant Y (u (t : ℝ)) x t hx
      (fun θ => (hu.2 t t.coe_nonneg θ).1) (hL x t) ?_
    have H : Tendsto ((↑) : Time → ℝ) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
    exact tendsto_atTop_mono (hLower t) (H.atTop_mul_const (Real.exp_pos _))
  have hE : extinctionProbability Y x = 0 := by
    rw [actual_finite_extinction_equals_integer_zero_supremum Y T hM hCd ⟨u,hu,hL⟩ x]
    simp [hZ]
  have hBad : Y.law x {w | ¬ ∀ t : Time, 0 < Y.process t w} = 0 := by
    have hSub : {w | ¬ ∀ t : Time, 0 < Y.process t w} ⊆
        {w | Y.process 0 w = 0} ∪ {w | extinction Y w < ⊤} := by
      intro w hw
      obtain ⟨t,ht⟩ := not_forall.mp hw
      have h0 := le_antisymm (le_of_not_gt ht) (zero_le (a := Y.process t w))
      by_cases ht0 : t = 0
      · exact Or.inl (ht0 ▸ h0)
      · right
        have hmem : (t : Mass) ∈ {r : Mass | r ≠ ⊤ ∧ 0 < r ∧ Y.process r.toNNReal w = 0} := by
          simp [ht0,h0,pos_iff_ne_zero]
        exact (sInf_le hmem).trans_lt ENNReal.coe_lt_top
    exact le_antisymm ((measure_mono hSub).trans (by rw [measure_union_null (hZ 0) hE])) zero_le
  have hAE : ∀ᵐ w ∂Y.law x, w ∈ {w | ∀ t : Time, 0 < Y.process t w} := ae_iff.mpr hBad
  have he : {w | ∀ t : Time, 0 < Y.process t w} =ᵐ[Y.law x] (univ : Set Ω) :=
    hAE.mono fun w hw => propext ⟨fun _ => trivial,fun _ => hw⟩
  rw [measure_congr he,measure_univ]
