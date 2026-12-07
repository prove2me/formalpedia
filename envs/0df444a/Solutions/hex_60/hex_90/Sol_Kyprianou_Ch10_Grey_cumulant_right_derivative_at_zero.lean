-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.cumulant_right_derivative_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:54:51.528251+00:00
-- url     : https://prove2.me/submissions/29301bbe-1ace-437c-9550-65061c2e1f10

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_77.hex_5a.Thm_Kyprianou_Ch10_Grey_cumulant_exponential_squeeze
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (hn : ∀ r : Time, 0 ≤ Mechanism.psi T r)
    (h0 : Mechanism.psi T 0 = 0) (ρ : ℝ)
    (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun θ : Time => u t θ / (θ : ℝ)) (nhdsWithin (0 : Time) (Ioi 0))
      (nhds (Real.exp (-ρ*t))) := by
  let l := nhdsWithin (0 : Time) (Ioi 0)
  let r := fun θ : Time => Mechanism.psi T θ / (θ : ℝ)
  have hr : Tendsto r l (nhds ρ) := by
    apply EReal.tendsto_coe.mp
    simpa only [HasRightSlope,h0,sub_zero,r,l,EReal.coe_div,EReal.coe_sub,EReal.coe_zero] using hρ
  have bound (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ θ in l, Real.exp (-(ρ+ε)*t) ≤ u t θ / (θ : ℝ) ∧
         u t θ / (θ : ℝ) ≤ Real.exp (-(ρ-ε)*t) := by
    have hh : ∀ᶠ θ : Time in l, ρ-ε < r θ ∧ r θ < ρ+ε :=
      hr.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    obtain ⟨δ,hδ,hδm⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hh)
    have hnb : ∀ᶠ θ : Time in nhds 0, θ ∈ Metric.ball (0 : Time) δ := Metric.ball_mem_nhds _ hδ
    have hnear : ∀ᶠ θ : Time in l, θ ∈ Metric.ball (0 : Time) δ :=
      hnb.filter_mono nhdsWithin_le_nhds
    filter_upwards [hnear,self_mem_nhdsWithin] with θ hθ (hθp : (0 : Time) < θ)
    have hR : 0 < (θ : ℝ) := by exact_mod_cast hθp
    have hBounds (v : ℝ) (hv : 0 ≤ v) (hle : v ≤ (θ : ℝ)) :
        (ρ-ε)*v ≤ Mechanism.psi T v.toNNReal ∧ Mechanism.psi T v.toNNReal ≤ (ρ+ε)*v := by
      rcases hv.eq_or_lt with h | hp
      · simp [← h,h0]
      have hn' : v.toNNReal ∈ Metric.ball (0 : Time) δ := by
        have hθb : (θ : ℝ) < δ := by
          change dist (θ : ℝ) 0 < δ at hθ
          simpa [Real.dist_eq,abs_of_nonneg θ.coe_nonneg] using hθ
        change dist (v.toNNReal : ℝ) 0 < δ
        simpa [Real.dist_eq,Real.coe_toNNReal _ hv,abs_of_nonneg hv] using hle.trans_lt hθb
      obtain ⟨hL,hU⟩ := hδm hn' (Real.toNNReal_pos.mpr hp)
      change ρ-ε < Mechanism.psi T v.toNNReal / (v.toNNReal : ℝ) at hL
      change Mechanism.psi T v.toNNReal / (v.toNNReal : ℝ) < ρ+ε at hU
      rw [Real.coe_toNNReal _ hv] at hL hU
      exact ⟨(lt_div_iff₀ hp).mp hL |>.le,(div_lt_iff₀ hp).mp hU |>.le⟩
    obtain ⟨hL,hU⟩ := Kyprianou.Ch10.Grey.cumulant_exponential_squeeze T u hu hn θ (ρ-ε) (ρ+ε) hBounds t ht
    exact ⟨(le_div_iff₀ hR).mpr (by simpa only [mul_comm] using hL),
      (div_le_iff₀ hR).mpr (by simpa only [mul_comm] using hU)⟩
  have hChoose (f : ℝ → ℝ) (hf : Continuous f) (A : Set ℝ) (hA : A ∈ nhds (f 0)) :
      ∃ ε : ℝ, 0 < ε ∧ f ε ∈ A := by
    have hh := (hf.continuousAt (x := (0 : ℝ))).tendsto.eventually hA
    have he := hh.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hx : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Ioi 0), 0 < ε := self_mem_nhdsWithin
    exact (hx.and he).exists
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    have hf : Continuous (fun ε : ℝ => Real.exp (-(ρ+ε)*t)) := by fun_prop
    obtain ⟨ε,hε,hx⟩ := hChoose _ hf (Ioi a) (Ioi_mem_nhds (by simpa using ha))
    filter_upwards [bound ε hε] with q hq
    exact (show a < Real.exp (-(ρ+ε)*t) from hx).trans_le hq.1
  · intro a ha
    have hf : Continuous (fun ε : ℝ => Real.exp (-(ρ-ε)*t)) := by fun_prop
    obtain ⟨ε,hε,hx⟩ := hChoose _ hf (Iio a) (Iio_mem_nhds (by simpa using ha))
    filter_upwards [bound ε hε] with q hq
    exact hq.2.trans_lt (show Real.exp (-(ρ-ε)*t) < a from hx)
