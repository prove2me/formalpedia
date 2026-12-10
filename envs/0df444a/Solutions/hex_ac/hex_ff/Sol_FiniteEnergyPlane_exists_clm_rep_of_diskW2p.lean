-- Prove2me | solution 1 for FiniteEnergyPlane.exists_clm_rep_of_diskW2p
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-10T10:35:31.717881+00:00
-- url     : https://prove2.me/submissions/8f79a89f-3bfa-46c0-9517-2891e49858f0

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Theorems.hex_f7.hex_63.Thm_FiniteEnergyPlane_exists_clm_boundedContinuous_rep_diskW2p
import Theorems.hex_68.hex_1a.Thm_FiniteEnergyPlane_hasFDerivWithinAt_of_ae_eq_diskW2p



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real BoundedContinuousFunction

/-- Evaluation of the two components of a bounded family of continuous functions (plumbing). -/
theorem rep_plumb {X Y₁ Y₂ Y₃ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃] (U : X →L[ℝ] (ℂ →ᵇ Y₁ × Y₂)) (φ : Y₂ ≃ₗᵢ[ℝ] Y₃) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ev : ℂ → X →L[ℝ] Y₁, ∃ dev : ℂ → X →L[ℝ] Y₃,
      (∀ z, ‖ev z‖ ≤ C ∧ ‖dev z‖ ≤ C) ∧ (∀ x, Continuous fun z => ev z x) ∧
      (∀ x, Continuous fun z => dev z x) ∧ (∀ z x, ev z x = (U x z).1) ∧
      ∀ z x, dev z x = φ (U x z).2 := by
  obtain ⟨C, hC, hUC⟩ := U.bound
  have hpt : ∀ z x, ‖U x z‖ ≤ C * ‖x‖ := fun z x => ((U x).norm_coe_le_norm z).trans (hUC x)
  have hadd : ∀ z x y, U (x + y) z = U x z + U y z := fun z x y => by rw [map_add]; rfl
  have hsmul : ∀ z (r : ℝ) x, U (r • x) z = r • U x z := fun z r x => by rw [map_smul]; rfl
  refine ⟨C, hC.le, fun z => LinearMap.mkContinuous
      { toFun := fun x => (U x z).1
        map_add' := fun x y => by rw [hadd, Prod.fst_add]
        map_smul' := fun r x => by rw [hsmul, Prod.smul_fst, RingHom.id_apply] } C
      (fun x => (norm_fst_le _).trans (hpt z x)),
    fun z => LinearMap.mkContinuous
      { toFun := fun x => φ (U x z).2
        map_add' := fun x y => by rw [hadd, Prod.snd_add, map_add]
        map_smul' := fun r x => by rw [hsmul, Prod.smul_snd, map_smul, RingHom.id_apply] } C
      (fun x => (φ.norm_map _).le.trans ((norm_snd_le _).trans (hpt z x))),
    fun z => ⟨LinearMap.mkContinuous_norm_le _ hC.le _, LinearMap.mkContinuous_norm_le _ hC.le _⟩,
    fun x => continuous_fst.comp (U x).continuous,
    fun x => φ.continuous.comp (continuous_snd.comp (U x).continuous),
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- The glue over an abstract normed space `X` in place of `W^{2,4}_T` (plumbing). -/
theorem rep_glue {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : X →L[ℝ] (ℂ →ᵇ V 1 × (ℂ [×1]→L[ℝ] V 1))) (x₀ : X → ℂ → V 1)
    (x₁ : X → ℂ → ℂ [×1]→L[ℝ] V 1) (T : ℝ → Set (V 1))
    (hU : ∀ x, ∀ᵐ z ∂diskMeasure, U x z = (x₀ x z, x₁ x z))
    (H : ∀ (C : ℝ) (ev : ℂ → X →L[ℝ] V 1) (dev : ℂ → X →L[ℝ] (ℂ →L[ℝ] V 1)),
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖dev z‖ ≤ C) →
      (∀ x, ContinuousOn (fun z => ev z x) (closedBall 0 1)) →
      (∀ x, ContinuousOn (fun z => dev z x) (closedBall 0 1)) →
      (∀ x, ∀ᵐ z ∂diskMeasure, x₀ x z = ev z x) →
      (∀ x, ∀ᵐ z ∂diskMeasure, continuousMultilinearCurryFin1 ℝ ℂ (V 1) (x₁ x z) = dev z x) →
      ∀ x, (∀ z ∈ closedBall (0 : ℂ) 1,
        HasFDerivWithinAt (fun z => ev z x) (dev z x) (closedBall 0 1) z) ∧
        ∀ t, ev (ccwLoop 1 t) x ∈ T t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ev : ℂ → X →L[ℝ] V 1, ∃ dev : ℂ → X →L[ℝ] (ℂ →L[ℝ] V 1),
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖ev z‖ ≤ C ∧ ‖dev z‖ ≤ C) ∧
      ∀ x : X,
        ContDiffOn ℝ 1 (fun z => ev z x) (closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          fderivWithin ℝ (fun z => ev z x) (closedBall 0 1) z = dev z x) ∧
        (x₀ x =ᵐ[diskMeasure] fun z => ev z x) ∧
        (x₁ x =ᵐ[diskMeasure] iteratedFDeriv ℝ 1 (fun z => ev z x)) ∧
        ∀ t, ev (ccwLoop 1 t) x ∈ T t := by
  obtain ⟨C, hC, ev, dev, hn, hevc, hdevc, h1, h2⟩ :=
    rep_plumb U (continuousMultilinearCurryFin1 ℝ ℂ (V 1))
  have hev : ∀ x, ∀ᵐ z ∂diskMeasure, x₀ x z = ev z x := fun x => by
    filter_upwards [hU x] with z hz
    rw [h1, hz]
  have hdev : ∀ x, ∀ᵐ z ∂diskMeasure,
      continuousMultilinearCurryFin1 ℝ ℂ (V 1) (x₁ x z) = dev z x := fun x => by
    filter_upwards [hU x] with z hz
    rw [h2, hz]
  have hu : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by
      rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)
  refine ⟨C, hC, ev, dev, fun z _ => hn z, fun x => ?_⟩
  obtain ⟨hx, hxt⟩ := H C ev dev (fun z _ => (hn z).2)
    (fun x => (hevc x).continuousOn) (fun x => (hdevc x).continuousOn) hev hdev x
  have hfd : ∀ z ∈ closedBall (0 : ℂ) 1,
      fderivWithin ℝ (fun z => ev z x) (closedBall 0 1) z = dev z x :=
    fun z hz => (hx z hz).fderivWithin (hu z hz)
  refine ⟨?_, hfd, hev x, ?_, hxt⟩
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm, contDiffOn_succ_iff_fderivWithin hu]
    exact ⟨fun z hz => (hx z hz).differentiableWithinAt, by simp,
      contDiffOn_zero.2 ((hdevc x).continuousOn.congr hfd)⟩
  · filter_upwards [hdev x, ae_restrict_mem measurableSet_ball] with z h1 hz
    have h2 := ((hx z (ball_subset_closedBall hz)).hasFDerivAt
      (closedBall_mem_nhds_of_mem hz)).fderiv
    apply (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).injective
    rw [h1, ← h2]
    ext w
    simp

set_option maxHeartbeats 1000000 in
theorem exists_clm_rep_of_diskW2p_aux (e : ℂ → V 1) (c₀ : ℝ → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ev : ℂ → diskW2p e c₀ →L[ℝ] V 1,
      ∃ dev : ℂ → diskW2p e c₀ →L[ℝ] (ℂ →L[ℝ] V 1),
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖ev z‖ ≤ C ∧ ‖dev z‖ ≤ C) ∧
      ∀ x : diskW2p e c₀,
        ContDiffOn ℝ 1 (fun z => ev z x) (closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          fderivWithin ℝ (fun z => ev z x) (closedBall 0 1) z = dev z x) ∧
        (((x : DiskJet2).1 : ℂ → V 1) =ᵐ[diskMeasure] fun z => ev z x) ∧
        (((x : DiskJet2).2.1 : ℂ → ℂ [×1]→L[ℝ] V 1) =ᵐ[diskMeasure]
          iteratedFDeriv ℝ 1 (fun z => ev z x)) ∧
        ∀ t, ev (ccwLoop 1 t) x ∈ Set.range (fderiv ℝ e (c₀ t)) :=
  Exists.elim (exists_clm_boundedContinuous_rep_diskW2p e c₀) fun U hU =>
    rep_glue U (fun x => ((x : DiskJet2).1 : ℂ → V 1))
      (fun x => ((x : DiskJet2).2.1 : ℂ → ℂ [×1]→L[ℝ] V 1))
      (fun t => Set.range (fderiv ℝ e (c₀ t))) hU (hasFDerivWithinAt_of_ae_eq_diskW2p e c₀)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (e : ℂ → V 1) (c₀ : ℝ → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ev : ℂ → diskW2p e c₀ →L[ℝ] V 1,
      ∃ dev : ℂ → diskW2p e c₀ →L[ℝ] (ℂ →L[ℝ] V 1),
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖ev z‖ ≤ C ∧ ‖dev z‖ ≤ C) ∧
      ∀ x : diskW2p e c₀,
        ContDiffOn ℝ 1 (fun z => ev z x) (closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          fderivWithin ℝ (fun z => ev z x) (closedBall 0 1) z = dev z x) ∧
        (((x : DiskJet2).1 : ℂ → V 1) =ᵐ[diskMeasure] fun z => ev z x) ∧
        (((x : DiskJet2).2.1 : ℂ → ℂ [×1]→L[ℝ] V 1) =ᵐ[diskMeasure]
          iteratedFDeriv ℝ 1 (fun z => ev z x)) ∧
        ∀ t, ev (ccwLoop 1 t) x ∈ Set.range (fderiv ℝ e (c₀ t)) :=
  exists_clm_rep_of_diskW2p_aux e c₀
