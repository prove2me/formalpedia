-- Prove2me | solution 1 for FiniteEnergyPlane.hasFDerivWithinAt_of_ae_eq_diskW2p
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-10T09:25:37.882766+00:00
-- url     : https://prove2.me/submissions/0ffccdb5-eb25-40ab-8c90-ead992b34b89

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Theorems.hex_2a.hex_de.Thm_FiniteEnergyPlane_diskJet2_coeFn_ae_eq
import Theorems.hex_1a.hex_6a.Thm_FiniteEnergyPlane_eqOn_closedBall_of_ae_eq_diskMeasure
import Theorems.hex_47.hex_49.Thm_FiniteEnergyPlane_hasFDerivWithinAt_of_tendstoUniformlyOn_fderivWithin_of_convex



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real BoundedContinuousFunction

set_option maxHeartbeats 1000000 in
theorem hasFDerivWithinAt_of_ae_eq_diskW2p_aux (e : ℂ → V 1) (c₀ : ℝ → ℂ) (C : ℝ)
    (ev : ℂ → diskW2p e c₀ →L[ℝ] V 1) (dev : ℂ → diskW2p e c₀ →L[ℝ] (ℂ →L[ℝ] V 1))
    (hdevn : ∀ z ∈ closedBall (0 : ℂ) 1, ‖dev z‖ ≤ C)
    (hevc : ∀ x, ContinuousOn (fun z => ev z x) (closedBall 0 1))
    (hdevc : ∀ x, ContinuousOn (fun z => dev z x) (closedBall 0 1))
    (hev : ∀ x : diskW2p e c₀, ∀ᵐ z ∂diskMeasure, (x : DiskJet2).1 z = ev z x)
    (hdev : ∀ x : diskW2p e c₀, ∀ᵐ z ∂diskMeasure,
      continuousMultilinearCurryFin1 ℝ ℂ (V 1) ((x : DiskJet2).2.1 z) = dev z x)
    (x : diskW2p e c₀) :
    (∀ z ∈ closedBall (0 : ℂ) 1,
      HasFDerivWithinAt (fun z => ev z x) (dev z x) (closedBall 0 1) z) ∧
    ∀ t, ev (ccwLoop 1 t) x ∈ Set.range (fderiv ℝ e (c₀ t)) := by
  have hu : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by
      rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)
  have hloop : ∀ t, ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 := by
    intro t
    rw [mem_closedBall_zero_iff]
    unfold ccwLoop
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
    simp
  -- the good elements form a submodule
  let G : Submodule ℝ (diskW2p e c₀) :=
    { carrier := {x | (∀ z ∈ closedBall (0 : ℂ) 1,
          HasFDerivWithinAt (fun z => ev z x) (dev z x) (closedBall 0 1) z) ∧
          ∀ t, ev (ccwLoop 1 t) x ∈ LinearMap.range (fderiv ℝ e (c₀ t)).toLinearMap}
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨fun z hz => ?_, fun t => ?_⟩
        · simp only [map_add]
          exact (hx z hz).add (hy z hz)
        · rw [map_add]
          exact Submodule.add_mem _ (hx' t) (hy' t)
      zero_mem' := by
        refine ⟨fun z hz => ?_, fun t => ?_⟩
        · simp only [map_zero]
          exact hasFDerivWithinAt_const _ _ _
        · rw [map_zero]
          exact Submodule.zero_mem _
      smul_mem' := by
        rintro r x ⟨hx, hx'⟩
        refine ⟨fun z hz => ?_, fun t => ?_⟩
        · simp only [map_smul]
          exact (hx z hz).const_smul r
        · rw [map_smul]
          exact Submodule.smul_mem _ _ (hx' t) }
  -- jets of smooth tangent sections are good
  have hjet : Submodule.span ℝ (diskJet2 '' diskTangentSections e c₀) ≤
      G.map (diskW2p e c₀).subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    have hm : diskJet2 v ∈ diskW2p e c₀ :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v, hv, rfl⟩)
    refine ⟨⟨_, hm⟩, ?_, rfl⟩
    obtain ⟨j0, j1, -⟩ := diskJet2_coeFn_ae_eq v hv.1
    have hd1 : DifferentiableOn ℝ v (closedBall 0 1) := hv.1.differentiableOn (by simp)
    have e0 : Set.EqOn (fun z => ev z ⟨_, hm⟩) v (closedBall 0 1) := by
      refine eqOn_closedBall_of_ae_eq_diskMeasure _ _ (hevc _) hv.1.continuousOn ?_
      filter_upwards [hev ⟨_, hm⟩, j0] with z h1 h2
      rw [← h1]; exact h2
    have e1 : Set.EqOn (fun z => dev z ⟨_, hm⟩) (fderivWithin ℝ v (closedBall 0 1))
        (closedBall 0 1) := by
      refine eqOn_closedBall_of_ae_eq_diskMeasure _ _ (hdevc _)
        (hv.1.continuousOn_fderivWithin hu (by simp)) ?_
      filter_upwards [hdev ⟨_, hm⟩, j1, ae_restrict_mem measurableSet_ball] with z h1 h2 hz
      rw [fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hz), ← h1]
      show continuousMultilinearCurryFin1 ℝ ℂ (V 1) ((diskJet2 v).2.1 z) = _
      rw [h2]
      ext w
      simp
    refine ⟨fun z hz => ?_, fun t => ?_⟩
    · have h := (hd1 z hz).hasFDerivWithinAt
      rw [← e1 hz] at h
      exact h.congr e0 (e0 hz)
    · have h := e0 (hloop t)
      simp only at h
      rw [h]
      exact hv.2 t
  -- every element is good, by closure
  have hall : ∀ x : diskW2p e c₀, x ∈ G := by
    intro x
    obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1
      (show (x : DiskJet2) ∈ closure (Submodule.span ℝ (diskJet2 '' diskTangentSections e c₀) :
        Set DiskJet2) from x.2)
    choose g hgG hgy using fun n => hjet (hy n)
    have hgx : Tendsto g atTop (𝓝 x) := by
      rw [tendsto_subtype_rng]
      exact hyx.congr fun n => (hgy n).symm
    have hn : Tendsto (fun n => C * ‖x - g n‖) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := x)).sub hgx).norm.const_mul C
      simpa using this
    refine ⟨fun z hz => ?_, fun t => ?_⟩
    · refine hasFDerivWithinAt_of_tendstoUniformlyOn_fderivWithin_of_convex
        (convex_closedBall (0 : ℂ) 1) (fun n z => ev z (g n)) (fun z => ev z x)
        (fun z => dev z x) (fun n z hz => ((hgG n).1 z hz).differentiableWithinAt) ?_
        (hdevc x) (fun z _ => ((ev z).continuous.tendsto x).comp hgx) hz
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hn.eventually (gt_mem_nhds hε)] with n hnε z hz
      rw [((hgG n).1 z hz).fderivWithin (hu z hz), dist_eq_norm, ← map_sub]
      exact (((dev z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hdevn z hz) (norm_nonneg _))).trans_lt hnε
    · exact (Submodule.closed_of_finiteDimensional _).mem_of_tendsto
        (((ev (ccwLoop 1 t)).continuous.tendsto x).comp hgx)
        (Eventually.of_forall fun n => (hgG n).2 t)
  exact hall x

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (e : ℂ → V 1) (c₀ : ℝ → ℂ) (C : ℝ)
    (ev : ℂ → diskW2p e c₀ →L[ℝ] V 1) (dev : ℂ → diskW2p e c₀ →L[ℝ] (ℂ →L[ℝ] V 1))
    (hdevn : ∀ z ∈ closedBall (0 : ℂ) 1, ‖dev z‖ ≤ C)
    (hevc : ∀ x, ContinuousOn (fun z => ev z x) (closedBall 0 1))
    (hdevc : ∀ x, ContinuousOn (fun z => dev z x) (closedBall 0 1))
    (hev : ∀ x : diskW2p e c₀, ∀ᵐ z ∂diskMeasure, (x : DiskJet2).1 z = ev z x)
    (hdev : ∀ x : diskW2p e c₀, ∀ᵐ z ∂diskMeasure,
      continuousMultilinearCurryFin1 ℝ ℂ (V 1) ((x : DiskJet2).2.1 z) = dev z x)
    (x : diskW2p e c₀) :
    (∀ z ∈ closedBall (0 : ℂ) 1,
      HasFDerivWithinAt (fun z => ev z x) (dev z x) (closedBall 0 1) z) ∧
    ∀ t, ev (ccwLoop 1 t) x ∈ Set.range (fderiv ℝ e (c₀ t)) :=
  hasFDerivWithinAt_of_ae_eq_diskW2p_aux e c₀ C ev dev hdevn hevc hdevc hev hdev x
