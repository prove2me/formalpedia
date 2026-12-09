-- Prove2me | solution 1 for Noba2021.Bridges.discountedCashFiniteToPerpetual
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:10:35.83658+00:00
-- url     : https://prove2.me/submissions/04561e28-761b-4e93-a170-ade68eda80ec

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℝ≥0 → Ω → ℝ) (q : ℝ)
    (hSupport : ∀ᵐ ω ∂P, pathMeasure (fun t => A t ω) (Ici (0:ℝ))ᶜ=0)
    (hMeas : ∀ n : ℕ, AEMeasurable (fun ω =>
      ∫⁻ s in Icc (0:ℝ) (n:ℝ),ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure (fun t => A t ω)) P)
    (hFin : (∫⁻ ω,discountedIntegral q (fun t => A t ω) ∂P) < ⊤) :
    Tendsto (fun n : ℕ =>
      (∫⁻ ω,∫⁻ s in Icc (0:ℝ) (n:ℝ),ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure (fun t => A t ω) ∂P).toReal)
      atTop (𝓝 (∫⁻ ω,discountedIntegral q (fun t => A t ω) ∂P).toReal) := by
  let f (s : ℝ) := ENNReal.ofReal (Real.exp (-q*s))
  let V (n : ℕ) (ω : Ω) := ∫⁻ s in Icc (0:ℝ) (n:ℝ),f s ∂pathMeasure (fun t => A t ω)
  let H (n : ℕ) := ∫⁻ ω,V n ω ∂P
  have hm : Monotone V := fun n m hnm ω =>
    lintegral_mono' (Measure.restrict_mono_set _ (Icc_subset_Icc_right (by exact_mod_cast hnm))) le_rfl
  have hH : Monotone H := fun n m hnm => lintegral_mono (hm hnm)
  have he : (⋃ n : ℕ,Icc (0:ℝ) (n:ℝ))=Ici (0:ℝ) := by
    ext x
    rw [mem_iUnion,mem_Ici]
    refine ⟨fun ⟨n,hn⟩ => hn.1,fun hx => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_ge x
    exact ⟨n,hx,hn⟩
  have hEq : (fun ω => ⨆ n,V n ω)=ᵐ[P] (fun ω => discountedIntegral q (fun t => A t ω)) := by
    filter_upwards [hSupport] with ω ho
    have H := setLIntegral_iUnion_of_directed
      (μ:=pathMeasure (fun t => A t ω)) f (s:=fun n : ℕ => Icc (0:ℝ) (n:ℝ))
      (fun i j => ⟨max i j,Icc_subset_Icc_right (by exact_mod_cast le_max_left i j),
        Icc_subset_Icc_right (by exact_mod_cast le_max_right i j)⟩)
    rw [he] at H
    change (⨆ n,V n ω)=∫⁻ s,f s ∂pathMeasure (fun t => A t ω)
    rw [← H,Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ho)]
  have hs : (⨆ n,H n)=∫⁻ ω,discountedIntegral q (fun t => A t ω) ∂P := by
    unfold H
    rw [← lintegral_iSup' (fun n => hMeas n) (Eventually.of_forall fun ω _ _ hj => hm hj ω),lintegral_congr_ae hEq]
  exact ((ENNReal.continuousAt_toReal hFin.ne).tendsto.comp
    (by simpa only [hs] using tendsto_atTop_iSup hH))
