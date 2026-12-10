-- Prove2me | solution 1 for Mata2024.Bridges.dspaceClosed
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:42:13.580215+00:00
-- url     : https://prove2.me/submissions/87c62f2d-d26e-4766-9bbd-a74ad0fbc5b2

import Theorems.hex_18.hex_06.Thm_Mata2024_hat_properties
import Theorems.hex_21.hex_3a.Thm_Mata2024_Bridges_concaveBoundedDifference
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (u : ℕ → ℝ → E → ℝ) (v : ℝ → E → ℝ) (hv : Bspace v)
    (hu : ∀ n, Dspace S β (u n)) (hlim : Tendsto (fun n => supDist (u n) v) atTop (𝓝 0)) :
    Dspace S β v := by
  classical
  have hFin : ∀ᶠ n in atTop, supDist (u n) v < ⊤ :=
    hlim.eventually (Iio_mem_nhds (show (0:ℝ≥0∞) < ⊤ from ENNReal.zero_lt_top))
  have hDist (n : ℕ) (hn : supDist (u n) v < ⊤) (x : ℝ) (hx : 0 ≤ x) (i : E) :
      |hat S β (u n) x i - hat S β v x i| ≤ (supDist (u n) v).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hn.ne).mp
    have H := (Mata2024.hat_properties S hS β hβ).2 (u n) v (hu n).1 hv hn
    refine le_trans ?_ H
    unfold supDist
    exact le_iSup_of_le x (le_iSup_of_le i (by simp [hx]))
  have hAll (x : ℝ) (hx : 0 ≤ x) (i : E) :
      Tendsto (fun n => hat S β (u n) x i) atTop (𝓝 (hat S β v x i)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
    have hReal' : Tendsto (fun n => (supDist (u n) v).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def,ENNReal.toReal_zero] using hReal
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hReal'
      (Eventually.of_forall (fun n => dist_nonneg)) ?_
    filter_upwards [hFin] with n hn
    simpa only [Real.dist_eq] using hDist n hn x hx i
  refine ⟨hv,?_⟩
  intro i
  have hvC : ConcaveOn ℝ (Ici 0) (fun x => hat S β v x i) := by
    refine ⟨convex_Ici _,?_⟩
    intro x hx y hy a b ha hb hab
    have hz : a • x + b • y ∈ Ici (0:ℝ) := (convex_Ici (0:ℝ)) hx hy ha hb hab
    exact le_of_tendsto_of_tendsto ((hAll x hx i).const_smul a |>.add ((hAll y hy i).const_smul b))
      (hAll _ hz i) (Eventually.of_forall (fun n => ((hu n).2 i).1.2 hx hy ha hb hab))
  have hvL : ∀ x ≥ 0, ∀ y ≥ x, 0 ≤ hat S β v y i - hat S β v x i ∧
        hat S β v y i - hat S β v x i ≤ β*(y-x) := by
    intro x hx y hxy
    have H := (hAll y (hx.trans hxy) i).sub (hAll x hx i)
    exact ⟨ge_of_tendsto H (Eventually.of_forall (fun n => ((hu n).2 i).2.1 x hx y hxy |>.1)),
      le_of_tendsto H (Eventually.of_forall (fun n => ((hu n).2 i).2.1 x hx y hxy |>.2))⟩
  obtain ⟨n,hn⟩ := hFin.exists
  obtain ⟨hC,hL,_,l,_,hl,hLlim⟩ := (hu n).2 i
  refine ⟨hvC,hvL,?_⟩
  exact Mata2024.Bridges.concaveBoundedDifference (fun x => hat S β v x i) (fun x => hat S β (u n) x i)
    β (supDist (u n) v).toReal l hvC hC hvL hL
    (fun x hx => by rw [abs_sub_comm]; exact hDist n hn x hx i) hl hLlim
