-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_spatialMin_slope_isCoboundedUnder
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:22:46.82802+00:00
-- url     : https://prove2.me/submissions/38ce4888-8628-40ba-9892-9052201077cd

import Definitions.hex_00.hex_12.Def_Chemotaxis_Paper3_CompactMinDanskin
import Definitions.hex_74.hex_5f.Def_Chemotaxis_Paper3_IntervalDomainPersistenceActualLinearCompactFamily
import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
lemma IsPaper2GlobalClassicalSolution.classical
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {p : CM2Params} {T : ℝ}
    {u v : ℝ → D.Point → ℝ}
    (h : IsPaper2GlobalClassicalSolution D p u v) (hT : 0 < T) :
    IsPaper2ClassicalSolution D p T u v :=
  h T hT
end
end Chemotaxis.Paper2
end

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
lemma PositiveGlobalBoundedSolution.classical
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2GlobalClassicalSolution D p u v :=
  h.1
end
end Chemotaxis.Paper3
end

section
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
 theorem intervalDomain_range_eq_lift_image
    (f : intervalDomain.Point → ℝ) :
    Set.range f = intervalDomainLift f '' Set.Icc (0 : ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, x.2, intervalDomainLift_coe_apply f x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, (intervalDomainLift_apply_of_mem f hx).symm⟩
/-- The `sInf (range (u t))` spatial minimum used by the P3 Dini frontier is
the compact-slice infimum over `[0,1]`. -/
theorem intervalDomainSpatialMin_eq_lift_sInf
    (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) :
    intervalDomainSpatialMin u t =
      sInf (intervalDomainLift (u t) '' Set.Icc (0 : ℝ) 1) := by
  unfold intervalDomainSpatialMin
  rw [intervalDomain_range_eq_lift_image]
/-- For continuous interval slices, the spatial infimum is attained. -/
theorem intervalDomainSpatialMin_attained
    {u : ℝ → intervalDomain.Point → ℝ} {t : ℝ}
    (hcont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1)) :
    ∃ x : intervalDomain.Point, u t x = intervalDomainSpatialMin u t := by
  have himg : IsCompact (intervalDomainLift (u t) '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hcont
  have hne : (intervalDomainLift (u t) '' Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨intervalDomainLift (u t) 0,
      Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x, hx, hxsInf⟩ := himg.sInf_mem hne
  refine ⟨⟨x, hx⟩, ?_⟩
  rw [intervalDomainSpatialMin_eq_lift_sInf, ← hxsInf]
  simp [intervalDomainLift, hx]
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
theorem intervalDomainM_lift_slice_continuousOn_of_positive
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {s : ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v) (hs : 0 < s) :
    ContinuousOn (intervalDomainLift (u s)) (Set.Icc (0 : ℝ) 1) := by
  have hT : 0 < s + 1 := by linarith
  have hclass := hsol.classical.classical (T := s + 1) hT
  obtain ⟨_, _, _, _, _, _, hField⟩ := hclass.regularity
  intro y hy
  have hc := hField.1 (s, y) ⟨⟨hs, by linarith⟩, hy⟩
  exact (hc.comp (Continuous.continuousWithinAt (by fun_prop))
    (fun z hz => ⟨⟨hs, by linarith⟩, hz⟩) :
      ContinuousWithinAt (fun z => intervalDomainLift (u s) z)
        (Set.Icc (0 : ℝ) 1) y)
theorem intervalDomainM_generalM_compactMinFamily
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    CompactMinFamily (Set.Icc (0 : ℝ) 1)
      (intervalDomainActualLinearDanskinF u) (intervalDomainSpatialMin u) := by
  constructor
  · intro s x hx
    by_cases hs : 0 < s
    · have hcont :=
        intervalDomainM_lift_slice_continuousOn_of_positive
          (p := p) (v := v) hsol hs
      have hbdd : BddBelow
          (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) :=
        (isCompact_Icc.image_of_continuousOn hcont).bddBelow
      rw [intervalDomainActualLinearDanskinF, if_pos hs,
        intervalDomainSpatialMin_eq_lift_sInf]
      exact csInf_le hbdd (Set.mem_image_of_mem _ hx)
    · simp [intervalDomainActualLinearDanskinF, hs]
  · intro s
    by_cases hs : 0 < s
    · have hcont :=
        intervalDomainM_lift_slice_continuousOn_of_positive
          (p := p) (v := v) hsol hs
      rcases intervalDomainSpatialMin_attained hcont with ⟨x, hx⟩
      refine ⟨x.1, x.2, ?_⟩
      rw [intervalDomainActualLinearDanskinF, if_pos hs]
      have hlift : intervalDomainLift (u s) x.1 = u s x :=
        intervalDomainLift_coe_apply (u s) x
      rw [hlift]
      exact hx
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp [intervalDomainActualLinearDanskinF, hs]
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper3

theorem solution
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      IsCoboundedUnder GE.ge (𝓝[>] (0 : ℝ))
        (fun h : ℝ =>
          (intervalDomainSpatialMin u (t + h) -
              intervalDomainSpatialMin u t) / h) := by
  intro t ht
  have htpos : 0 < t := ht
  have hTpos : 0 < t + 1 := by linarith
  have hclass := hsol.classical.classical (T := t + 1) hTpos
  obtain ⟨_, hTime, _, _, _, hJDt, hField⟩ := hclass.regularity
  set F : ℝ → ℝ → ℝ := fun s x => intervalDomainLift (u s) x
  set dF : ℝ → ℝ → ℝ := fun s x => deriv (fun r => F r x) s
  have hslab : Set.Icc t (t + 1 / 2) ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      Set.Ioo (0 : ℝ) (t + 1) ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨s, x⟩ hsx
    exact ⟨⟨lt_of_lt_of_le htpos hsx.1.1, by linarith [hsx.1.2]⟩, hsx.2⟩
  have hdFc : ContinuousOn (Function.uncurry dF)
      (Set.Icc t (t + 1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
    hJDt.1.mono hslab
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hdFc
  have H := intervalDomainM_generalM_compactMinFamily (p := p) (v := v) hsol
  rcases H.exists_min t with ⟨x0, hx0K, hx0eq⟩
  have hx0arg : F t x0 = intervalDomainSpatialMin u t := by
    simpa [F, intervalDomainActualLinearDanskinF, htpos] using hx0eq
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
  refine isCoboundedUnder_ge_of_eventually_le (𝓝[>] (0 : ℝ)) (x := M) ?_
  filter_upwards [hev] with h hh
  have hh0 : 0 < h := hh.1
  have hhhalf : h < 1 / 2 := hh.2
  have hFcont : ContinuousOn (Function.uncurry F)
      (Set.Icc t (t + h) ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine hField.1.mono ?_
    rintro ⟨s, y⟩ hsy
    exact ⟨⟨lt_of_lt_of_le htpos hsy.1.1,
      by linarith [hsy.1.2, hhhalf]⟩, hsy.2⟩
  have hslice_cont : ContinuousOn (fun r => F r x0) (Set.Icc t (t + h)) := by
    have hmaps : Set.MapsTo (fun r : ℝ => (r, x0)) (Set.Icc t (t + h))
        (Set.Icc t (t + h) ×ˢ Set.Icc (0 : ℝ) 1) :=
      fun r hr => ⟨hr, hx0K⟩
    exact hFcont.comp (Continuous.continuousOn (by fun_prop)) hmaps
  have hslice_diff : ∀ s ∈ Set.Ioo t (t + h),
      HasDerivAt (fun r => F r x0) (deriv (fun r => F r x0) s) s := by
    intro s hs
    have hsInt : s ∈ Set.Ioo (0 : ℝ) (t + 1) :=
      ⟨lt_trans htpos hs.1, by linarith [hs.2, hhhalf]⟩
    have hfun : (fun r => F r x0) = fun r => u r ⟨x0, hx0K⟩ := by
      funext r
      simp only [F, intervalDomainLift]
      rw [dif_pos hx0K]
    rw [hfun]
    exact ((hTime ⟨x0, hx0K⟩ s hsInt).1.1).hasDerivAt
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope
    (fun r => F r x0) (deriv (fun r => F r x0))
    (by linarith : t < t + h) hslice_cont hslice_diff
  have hξK : (ξ, x0) ∈ Set.Icc t (t + 1 / 2) ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨⟨hξ.1.le, by linarith [hξ.2, hhhalf]⟩, hx0K⟩
  have hderiv_ub : deriv (fun r => F r x0) ξ ≤ M := by
    have hb := hM (ξ, x0) hξK
    rw [Real.norm_eq_abs] at hb
    exact (abs_le.mp hb).2
  have hslice_quot : (F (t + h) x0 - F t x0) / h ≤ M := by
    have hq : (F (t + h) x0 - F t x0) / h =
        deriv (fun r => F r x0) ξ := by
      rw [hξ_eq]
      ring_nf
    rw [hq]
    exact hderiv_ub
  have hpos_th : 0 < t + h := add_pos htpos hh0
  have hzle := H.z_le (t + h) x0 hx0K
  have hnum : intervalDomainSpatialMin u (t + h) -
      intervalDomainSpatialMin u t ≤ F (t + h) x0 - F t x0 := by
    have hzleF : intervalDomainSpatialMin u (t + h) ≤ F (t + h) x0 := by
      simpa [F, intervalDomainActualLinearDanskinF, hpos_th] using hzle
    rw [hx0arg]
    linarith
  exact (div_le_div_of_nonneg_right hnum hh0.le).trans hslice_quot
