-- Prove2me | solution 1 for Noba2018.Periodic.expected_uniform_left_source_mesh_tendsto_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:41:43.32466+00:00
-- url     : https://prove2.me/submissions/0816625f-9869-4cff-8ba9-e80f9010495e

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_ba.hex_e1.Def_Noba2018_Periodic_rightMeshIndex
import Theorems.hex_43.hex_38.Thm_Noba2018_Periodic_right_closed_cell_endpoints_tendsto
import Theorems.hex_26.hex_e2.Thm_Noba2018_Periodic_closed_stopped_source_mesh_integral_tendsto

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

-- PROVE2ME TARGET PREAMBLE END

namespace Noba2018.Periodic

theorem measurable_right_mesh_index {Ω : Type*} [MeasurableSpace Ω]
    (u : ℕ → ℝ≥0) (hu : Monotone u) (θ : Ω → ℝ≥0) (hθ : Measurable θ)
    (hCover : ∀ ω, ∃ i, θ ω ≤ u i) :
    Measurable (fun ω => rightMeshIndex u (θ ω) (hCover ω)) := by
  apply measurable_of_Iic
  intro i
  have E : (fun ω => rightMeshIndex u (θ ω) (hCover ω)) ⁻¹' Iic i = θ ⁻¹' Iic (u i) := by
    ext ω
    change rightMeshIndex u (θ ω) (hCover ω) ≤ i ↔ θ ω ≤ u i
    exact ⟨fun h => (rightMeshIndex_spec _ _ _).trans (hu h), rightMeshIndex_le _ _ _⟩
  rw [E]
  exact hθ measurableSet_Iic

noncomputable def leftMeshTime (u : ℕ → ℝ≥0) (hCover : ∀ t, ∃ i, t ≤ u i)
    (t : ℝ≥0) : ℝ≥0 :=
  u (rightMeshIndex u t (hCover t)-1)

private theorem measurable_left_mesh_time (u : ℕ → ℝ≥0) (hu : Monotone u)
    (hCover : ∀ t, ∃ i, t ≤ u i) :
    Measurable (leftMeshTime u hCover) :=
  (measurable_of_countable (fun n : ℕ => u (n-1))).comp
    (measurable_right_mesh_index u hu id measurable_id hCover)

private theorem left_mesh_time_strict_and_tends_to
    (u : ℕ → ℕ → ℝ≥0) (hCover : ∀ m t, ∃ i, t ≤ u m i)
    (hu : ∀ m, StrictMono (u m)) (hu0 : ∀ m, u m 0 = 0)
    (Δ : ℕ → ℝ≥0) (hΔ : Tendsto Δ atTop (𝓝 0)) (hWidth : ∀ m i, u m (i+1) ≤ u m i+Δ m)
    (t : ℝ≥0) (ht : 0 < t) :
    (∀ m, leftMeshTime (u m) (hCover m) t < t) ∧
      Tendsto (fun m => leftMeshTime (u m) (hCover m) t) atTop (𝓝[<] t) := by
  let c := fun m => rightMeshIndex (u m) t (hCover m t)-1
  have hc (m : ℕ) : u m (c m) < t ∧ t ≤ u m (c m+1) := by
    have H := rightMeshIndex_epoch_cell (u m) (hu m) (hu0 m) t ht (hCover m t)
    exact ⟨H.1,H.2.1⟩
  exact ⟨fun m => (hc m).1,(right_closed_cell_endpoints_tendsto u Δ hΔ hWidth t c hc).1⟩

private theorem finite_left_mesh_step_value
    (u : ℕ → ℝ≥0) (hCover : ∀ t, ∃ i, t ≤ u i)
    (hu : StrictMono u) (hu0 : u 0 = 0) (N : ℕ)
    (t : ℝ≥0) (ht : t ∈ Ioc 0 (u N)) (F : ℕ → ℝ) :
    F (rightMeshIndex u t (hCover t)-1) =
      ∑ i ∈ Finset.range N, (Ioc (u i) (u (i+1))).indicator (1 : ℝ≥0 → ℝ) t * F i := by
  let k := rightMeshIndex u t (hCover t)-1
  have H := rightMeshIndex_epoch_cell u hu hu0 t ht.1 (hCover t)
  have hk : k<N := by
    have hk' : rightMeshIndex u t (hCover t) ≤ N := rightMeshIndex_le _ _ _ ht.2
    have hpos : 0 < rightMeshIndex u t (hCover t) := by
      by_contra! h
      have hh := rightMeshIndex_spec u t (hCover t)
      have he : rightMeshIndex u t (hCover t) = 0 := by omega
      rw [he,hu0] at hh
      exact (not_le_of_gt ht.1) hh
    dsimp [k]
    omega
  symm
  rw [Finset.sum_eq_single k]
  · have hI : t ∈ Ioc (u k) (u (k+1)) := ⟨H.1,H.2.1⟩
    rw [Set.indicator_of_mem hI,Pi.one_apply,one_mul]
  · intro j hj hjk
    have hn : t ∉ Ioc (u j) (u (j+1)) := fun h => hjk (H.2.2 _ h.1 h.2)
    rw [Set.indicator_of_notMem hn,zero_mul]
  · exact fun hn => False.elim (hn (Finset.mem_range.2 hk))

end Noba2018.Periodic

open Noba2018.Periodic

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : ℝ≥0) (θ : Ω → ℝ≥0) (hθ : Measurable θ)
    (U V : ℝ≥0 → Ω → ℝ) (hU : ∀ t, Measurable (U t))
    (q R : ℝ) (hq : 0 ≤ q) (G : ℝ → ℝ)
    (hG : ContinuousOn G (Icc 0 R)) (hGm : Measurable G)
    (hBand : ∀ ω s, s < θ ω → U s ω ∈ Icc 0 R)
    (hV : ∀ ω t, 0 < t → Tendsto (U · ω) (𝓝[<] t) (𝓝 (V t ω)))
    (u : ℕ → ℕ → ℝ≥0) (Δ : ℕ → ℝ≥0) (K : ℕ → ℕ)
    (hCover : ∀ m t, ∃ i, t ≤ u m i) (hH : ∀ m, u m (K m) = H)
    (hu : ∀ m, StrictMono (u m)) (hu0 : ∀ m, u m 0 = 0)
    (hWidth : ∀ m i, u m (i+1) = u m i+Δ m) (hΔ : Tendsto Δ atTop (𝓝 0)) :
    let μ := ((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal
    let F := fun m i ω =>
      if u m i < θ ω then Real.exp (-q*(u m i : ℝ)) * G (U (u m i) ω) else 0
    Tendsto (fun m => ∑ i ∈ Finset.range (K m), (Δ m : ℝ) * (∫ ω, F m i ω ∂P)) atTop
      (𝓝 (∫ p : ℝ≥0×Ω,
        if p.1 ≤ θ p.2 then Real.exp (-q*(p.1 : ℝ))*G (V p.1 p.2) else 0 ∂(μ.prod P))) := by
  dsimp only
  let μ := ((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal
  let F := fun m i ω =>
    if u m i < θ ω then Real.exp (-q*(u m i : ℝ)) * G (U (u m i) ω) else 0
  let ℓ := fun m => leftMeshTime (u m) (hCover m)
  let f := fun m (p : ℝ≥0×Ω) =>
    if ℓ m p.1 < θ p.2 then Real.exp (-q*(ℓ m p.1 : ℝ)) * G (U (ℓ m p.1) p.2) else 0
  letI : IsFiniteMeasure μ := ⟨by
    simp [μ,Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
      Measure.restrict_apply,Real.volume_Ioc]⟩
  have hWin : ∀ᵐ p : ℝ≥0 × Ω ∂μ.prod P, p.1 ∈ Ioc 0 H := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
    exact (nnreal_physical_window_ae_closed_and_positive H).mono (fun t ht => ae_of_all _ fun _ => ht)
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) R)).exists_bound_of_continuousOn hG
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hIntegrable (m i : ℕ) : Integrable (F m i) P := by
    apply (integrable_const M).mono'
    · exact ((measurable_const.mul (hGm.comp (hU _))).ite
        (measurableSet_lt measurable_const hθ) measurable_const).aestronglyMeasurable
    · filter_upwards with ω
      dsimp [F]
      split
      · rename_i h
        change ‖Real.exp (-q*(u m i : ℝ)) * G (U (u m i) ω)‖ ≤ M
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have he : Real.exp (-q*(u m i : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (u m i).2)
        exact (mul_le_mul he ((hB _ (hBand _ _ h)).trans (le_max_left _ _))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · simpa only [abs_zero] using hM
  have hLes := fun t ht => left_mesh_time_strict_and_tends_to u hCover hu hu0 Δ hΔ
    (fun m i => (hWidth m i).le) t ht
  have hMeas (m : ℕ) : AEStronglyMeasurable (f m) (μ.prod P) := by
    have hm : Measurable (ℓ m) := measurable_left_mesh_time _ (hu m).monotone _
    have hi := measurable_right_mesh_index (u m) (hu m).monotone id measurable_id (hCover m)
    have hEval : Measurable (fun p : ℝ≥0×Ω => U (ℓ m p.1) p.2) := by
      have hEval' : Measurable (fun p : Ω×ℕ => U (u m (p.2-1)) p.1) :=
        measurable_from_prod_countable_left (fun i => by
          change Measurable (U (u m (i-1)))
          exact hU _)
      exact hEval'.comp (measurable_snd.prodMk (hi.comp measurable_fst))
    exact (((measurable_const.mul (measurable_coe_nnreal_real.comp (hm.comp measurable_fst))).exp.mul
      (hGm.comp hEval)).ite (measurableSet_lt (hm.comp measurable_fst) (hθ.comp measurable_snd))
      measurable_const).aestronglyMeasurable
  have hLim := closed_stopped_source_mesh_integral_tendsto (μ.prod P)
    (hWin.mono (fun _ hp => hp.1)) θ U V q R hq G hG
    (ae_of_all _ fun p s hs => hBand p.2 s hs)
    (hWin.mono (fun p hp => hV p.2 p.1 hp.1))
    ℓ (fun m t ht => (hLes t ht).1 m) (fun t ht => (hLes t ht).2) hMeas
  have hRow (m : ℕ) : (∫ p, f m p ∂μ.prod P) =
      ∑ i ∈ Finset.range (K m), (Δ m : ℝ) * (∫ ω, F m i ω ∂P) := by
    calc
      _ = ∫ p : ℝ≥0×Ω, ∑ i ∈ Finset.range (K m),
          (Ioc (u m i) (u m (i+1))).indicator (1 : ℝ≥0 → ℝ) p.1 *
            F m i p.2 ∂(μ.prod P) := by
        apply integral_congr_ae
        filter_upwards [hWin] with p hp
        rw [← hH m] at hp
        exact finite_left_mesh_step_value (u m) (hCover m) (hu m) (hu0 m)
          (K m) p.1 hp (fun i => F m i p.2)
      _ = ∑ i ∈ Finset.range (K m), μ.real (Ioc (u m i) (u m (i+1))) *
          (∫ ω, F m i ω ∂P) :=
        finite_source_mesh_integral_eq μ (u m) (K m) (F m) (fun i _ => hIntegrable m i)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        have hle : u m (i+1) ≤ H := ((hu m).monotone
          (Nat.succ_le_of_lt (Finset.mem_range.1 hi))).trans_eq (hH m)
        rw [nnreal_physical_window_right_closed_cell_length H _ _
          ((hu m).monotone (Nat.le_succ i)) hle, hWidth, NNReal.coe_add, add_sub_cancel_left]
  exact hLim.congr hRow
