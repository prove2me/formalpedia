-- Prove2me | solution 1 for Noba2018.Periodic.periodic_paid_mesh_closed_stop_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:45:05.442205+00:00
-- url     : https://prove2.me/submissions/20b9b87e-1f5a-4c65-9b7e-413c6fd9863f

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_ba.hex_e1.Def_Noba2018_Periodic_rightMeshIndex
import Theorems.hex_c9.hex_20.Thm_Noba2018_Periodic_finite_arrival_mesh_correction_tendsto
import Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry
import Theorems.hex_6a.hex_98.Thm_Noba2018_Periodic_paid_jump_at_epoch
import Theorems.hex_ff.hex_9f.Thm_Noba2018_Periodic_paid_path_geometry

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

private theorem periodic_paid_mesh_cell_limit {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r x q : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) (w : ℝ → ℝ) (hw : Continuous w)
    (ω : Ω) (n : ℕ) {l : Filter ι} (s t : ι → ℝ≥0)
    (hs : Tendsto s l (𝓝[<] (T n ω))) (ht : Tendsto t l (𝓝[Ici (T n ω)] (T n ω))) :
    Tendsto (fun i => Real.exp (-q*(t i : ℝ)) *
      (w (reserve L x T a (t i) ω) - w (x+L.X (t i) ω-paid T a (s i) ω)))
      l (𝓝 (Real.exp (-q*(T n ω : ℝ)) *
        (w (available L x T a n ω - a n ω) - w (available L x T a n ω)))) := by
  have hP := paid_path_geometry T a ω
    (hT.2.2.1 ω).1 (hT.2.2.1 ω).2.1 (hT.2.2.1 ω).2.2
  have hX := (L.rightCont ω (T n ω)).tendsto.comp ht
  have hLs := (hP.2.1 n).comp hs
  have hRt := ((hP.1 (T n ω)).tendsto).comp ht
  have hcost : Tendsto (fun i => x+L.X (t i) ω-paid T a (s i) ω) l
      (𝓝 (available L x T a n ω)) := (tendsto_const_nhds.add hX).sub hLs
  have hres : Tendsto (fun i => reserve L x T a (t i) ω) l
      (𝓝 (available L x T a n ω-a n ω)) := by
    have hh : reserve L x T a (T n ω) ω = available L x T a n ω-a n ω := by
      unfold reserve riskProcess available
      rw [paid_jump_at_epoch T a ω (hT.2.2.1 ω).2.1 n]
      ring
    rw [← hh]
    exact (tendsto_const_nhds.add hX).sub hRt
  have he : Continuous (fun t : ℝ≥0 => Real.exp (-q*(t : ℝ))) := by fun_prop
  exact (he.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)).mul
    ((hw.continuousAt.tendsto.comp hres).sub (hw.continuousAt.tendsto.comp hcost))

end Noba2018.Periodic

open Noba2018.Periodic

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r x q : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) (w : ℝ → ℝ) (hw : Continuous w)
    (ω : Ω) (θ : ℝ≥0)
    (u : ℕ → ℕ → ℝ≥0) (K : ℕ → ℕ) (hCover : ∀ m, θ ≤ u m (K m))
    (hu : ∀ m, StrictMono (u m)) (hu0 : ∀ m, u m 0 = 0)
    (Δ : ℕ → ℝ≥0) (hΔ : Tendsto Δ atTop (𝓝 0)) (hWidth : ∀ m i, u m (i+1) ≤ u m i+Δ m) :
    let U := reserve L x T a
    let V := fun m i => x+L.X (u m (i+1)) ω-paid T a (u m i) ω
    let J := fun m i => Real.exp (-q*(u m (i+1) : ℝ)) *
      (w (U (u m (i+1)) ω)-w (V m i))
    let Z := fun n => Real.exp (-q*(T n ω : ℝ)) *
      (w (available L x T a n ω-a n ω)-w (available L x T a n ω))
    Tendsto (fun m => ∑ i ∈ Finset.range
      (rightMeshIndex (u m) θ ⟨K m,hCover m⟩), J m i) atTop
      (𝓝 (∑ j ∈ Finset.range (count T θ ω), Z j)) := by
  dsimp only
  have H := hT.2.2.1 ω
  have hpos (j : ℕ) : 0 < T j ω := H.1.trans_le (H.2.1.monotone (Nat.zero_le j))
  have hc := (count_path_geometry T ω H.2.1 H.2.2).1
  apply finite_arrival_mesh_correction_tendsto (fun j => T j ω) hpos H.2.1 θ (count T θ ω)
    (fun j => hc j θ) u K hCover hu hu0 Δ hΔ hWidth
  · intro m i hEmpty
    have Hpaid : paid T a (u m (i+1)) ω=paid T a (u m i) ω := by
      apply tsum_congr fun j => ?_
      by_cases hj : T j ω ≤ u m i
      · rw [if_pos hj, if_pos (hj.trans ((hu m).monotone (Nat.le_succ i)))]
      · rw [if_neg hj, if_neg (fun h => hEmpty ⟨j,lt_of_not_ge hj,h⟩)]
    simp [reserve,riskProcess,Hpaid]
  · intro j hj c hs ht
    exact periodic_paid_mesh_cell_limit L r x q T hT a w hw ω j
      (fun m => u m (c m)) (fun m => u m (c m+1)) hs ht
