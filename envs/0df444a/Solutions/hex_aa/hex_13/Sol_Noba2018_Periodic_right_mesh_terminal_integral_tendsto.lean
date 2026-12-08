-- Prove2me | solution 1 for Noba2018.Periodic.right_mesh_terminal_integral_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:41:56.322064+00:00
-- url     : https://prove2.me/submissions/55812eb9-0ce5-44e3-88a4-918ae5323259

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_ba.hex_e1.Def_Noba2018_Periodic_rightMeshIndex
import Theorems.hex_43.hex_38.Thm_Noba2018_Periodic_right_closed_cell_endpoints_tendsto

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem exists_uniform_positive_horizon_mesh (H : ℝ≥0) (hH : 0 < H) :
    ∃ (Δ : ℕ → ℝ≥0) (u : ℕ → ℕ → ℝ≥0),
      Tendsto Δ atTop (𝓝 0) ∧ (∀ m, 0 < Δ m) ∧
      (∀ m, StrictMono (u m)) ∧ (∀ m, u m 0 = 0) ∧
      (∀ m i, u m (i+1) = u m i+Δ m) ∧ (∀ m, u m (m+1) = H) ∧
      (∀ m t, ∃ i, t ≤ u m i) := by
  let Δ := fun m : ℕ => H/((m+1 : ℕ) : ℝ≥0)
  let u := fun (m i : ℕ) => (i : ℝ≥0)*Δ m
  have hD (m : ℕ) : 0 < Δ m := div_pos hH (by positivity)
  have hΔ : Tendsto Δ atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.1
    have H' := (tendsto_const_div_atTop_nhds_zero_nat (H : ℝ)).comp
      (tendsto_add_atTop_nat 1)
    simpa [Δ,Function.comp_def] using H'
  refine ⟨Δ,u,hΔ,hD,?_,?_,?_,?_,?_⟩
  · intro m i j hij
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) (hD m)
  · intro m
    simp [u]
  · intro m i
    simp [u,Nat.cast_succ,add_mul]
  · intro m
    have hm : ((m.succ : ℕ) : ℝ≥0) ≠ 0 := by positivity
    dsimp [u,Δ]
    exact mul_div_cancel₀ _ (show ((m+1 : ℕ) : ℝ≥0) ≠ 0 by positivity)
  · intro m t
    obtain ⟨i,hi⟩ := exists_nat_ge (t/Δ m)
    exact ⟨i,(div_le_iff₀ (hD m)).1 hi⟩

theorem expected_three_term_stopped_grid_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E D J : ℕ → Ω → ℝ) (e d j : Ω → ℝ) (v₀ : ℝ)
    (hD : ∀ m, Integrable (D m) P) (hJ : ∀ m, Integrable (J m) P)
    (hEq : ∀ m, ∀ᵐ ω ∂P, E m ω = v₀ + D m ω + J m ω)
    (hElim : Tendsto (fun m => ∫ ω, E m ω ∂P) atTop (𝓝 (∫ ω, e ω ∂P)))
    (hDlim : Tendsto (fun m => ∫ ω, D m ω ∂P) atTop (𝓝 (∫ ω, d ω ∂P)))
    (hJlim : Tendsto (fun m => ∫ ω, J m ω ∂P) atTop (𝓝 (∫ ω, j ω ∂P))) :
    (∫ ω, e ω ∂P) = v₀ + (∫ ω, d ω ∂P) + (∫ ω, j ω ∂P) := by
  have H (m : ℕ) : (∫ ω, E m ω ∂P) =
      v₀ + (∫ ω, D m ω ∂P) + (∫ ω, J m ω ∂P) := by
    rw [integral_congr_ae (hEq m)]
    change (∫ ω, (((fun _ : Ω => v₀) + D m) + J m) ω ∂P) = _
    rw [integral_add' ((integrable_const v₀).add (hD m)) (hJ m),
      integral_add' (integrable_const v₀) (hD m), integral_const]
    simp
  exact tendsto_nhds_unique hElim (((tendsto_const_nhds.add hDlim).add hJlim).congr
    (fun m => (H m).symm))

end Noba2018.Periodic

open Noba2018.Periodic

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (θ : Ω → ℝ≥0) (U : ℝ≥0 → Ω → ℝ)
    (hU : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (w : ℝ → ℝ) (hw : Continuous w)
    (M q : ℝ) (hM : ∀ y, ‖w y‖ ≤ M) (hq : 0 ≤ q)
    (u : ℕ → ℕ → ℝ≥0) (K : ℕ → ℕ)
    (hCover : ∀ m ω, θ ω ≤ u m (K m)) (hu0 : ∀ m, u m 0 = 0)
    (Δ : ℕ → ℝ≥0) (hΔ : Tendsto Δ atTop (𝓝 0)) (hWidth : ∀ m i, u m (i+1) ≤ u m i+Δ m)
    (hStepMeas : ∀ m, AEStronglyMeasurable (fun ω =>
      let t := u m (rightMeshIndex (u m) (θ ω) ⟨K m,hCover m ω⟩)
      Real.exp (-q*(t : ℝ)) * w (U t ω)) P) :
    Tendsto (fun m => ∫ ω,
      let t := u m (rightMeshIndex (u m) (θ ω) ⟨K m,hCover m ω⟩)
      Real.exp (-q*(t : ℝ)) * w (U t ω) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (-q*(θ ω : ℝ)) * w (U (θ ω) ω) ∂P)) := by
  let v (m : ℕ) (ω : Ω) : ℝ≥0 := u m (rightMeshIndex (u m) (θ ω) ⟨K m,hCover m ω⟩)
  change Tendsto (fun m => ∫ ω, Real.exp (-q*(v m ω : ℝ)) * w (U (v m ω) ω) ∂P) atTop _
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall hStepMeas) ?_ (integrable_const _) ?_
  · filter_upwards with m
    filter_upwards with ω
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-q*(v m ω : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (v m ω).2)
    exact (mul_le_mul he (hM _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · filter_upwards [hU] with ω hω
    have hl (m : ℕ) : θ ω ≤ v m ω := rightMeshIndex_spec _ _ _
    have hu (m : ℕ) : v m ω ≤ θ ω+Δ m := rightMeshIndex_overshoot _ _ _ _ (hu0 m) (hWidth m)
    have hlim : Tendsto (fun m => v m ω) atTop (𝓝 (θ ω)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := θ ω)).add hΔ) hl hu
    have hright : Tendsto (fun m => v m ω) atTop (𝓝[Ici (θ ω)] (θ ω)) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hl⟩
    have hd : Continuous (fun t : ℝ≥0 => Real.exp (-q*(t : ℝ))) := by fun_prop
    exact (hd.continuousAt.tendsto.comp hlim).mul
      (hw.continuousAt.tendsto.comp ((hω (θ ω)).tendsto.comp hright))
