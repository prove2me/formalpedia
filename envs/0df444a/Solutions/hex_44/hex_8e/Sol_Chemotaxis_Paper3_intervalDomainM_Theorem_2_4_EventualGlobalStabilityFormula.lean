-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_Theorem_2_4_EventualGlobalStabilityFormula
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:39:12.592796+00:00
-- url     : https://prove2.me/submissions/d0109249-5007-4d9b-a9ac-824e5d4c6d06

import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_2a.hex_b0.Def_Chemotaxis_Paper2_IntervalDomainFluxIntegrandDeriv
import Definitions.hex_d1.hex_6d.Def_Chemotaxis_Paper2_IntervalDomainL2UDifferenceEnergy
import Definitions.hex_dd.hex_d9.Def_Chemotaxis_Paper2_UnitPointLogisticODE
import Definitions.hex_ed.hex_93.Def_Chemotaxis_Paper3_EventualGlobalStability
import Definitions.hex_f9.hex_14.Def_Chemotaxis_Paper3_IntervalDomainLinearizationAtUnitExponent
import Definitions.hex_a6.hex_49.Def_Chemotaxis_Paper3_IntervalDomainNegativeSensitivityMassConvergence
import Definitions.hex_31.hex_9b.Def_Chemotaxis_Paper3_IntervalDomainPersistenceGeneralMDini
import Definitions.hex_77.hex_4b.Def_Chemotaxis_Paper3_IntervalDomainPersistenceLinearDini
import Mathlib
import Theorems.hex_6f.hex_12.Thm_Chemotaxis_Paper3_chiStrong1Formula_le_four_sqrt
import Theorems.hex_00.hex_66.Thm_Chemotaxis_Paper3_chiStrong2Formula_le_four_sqrt
import Theorems.hex_38.hex_78.Thm_Chemotaxis_Paper3_generalM_liminf_ge_of_RightLowerDiniGE
import Theorems.hex_a3.hex_f0.Thm_Chemotaxis_Paper3_intervalDomainM_chiNonpos_uniform_u_converges
import Theorems.hex_0e.hex_84.Thm_Chemotaxis_Paper3_intervalDomainM_entropySlope_le_strong2MFloorCoefficient
import Theorems.hex_86.hex_bd.Thm_Chemotaxis_Paper3_intervalDomainM_entropySlope_le_strongMCoefficient
import Theorems.hex_c4.hex_77.Thm_Chemotaxis_Paper3_intervalDomainM_entropy_hasDerivAt
import Theorems.hex_12.hex_a6.Thm_Chemotaxis_Paper3_intervalDomainM_eventualC1_of_lateSupClose
import Theorems.hex_ac.hex_85.Thm_Chemotaxis_Paper3_intervalDomainM_exists_late_supClose_of_thetaDissipation
import Theorems.hex_20.hex_35.Thm_Chemotaxis_Paper3_intervalDomainM_generalM_uniformRightDerivLower
import Theorems.hex_a9.hex_fe.Thm_Chemotaxis_Paper3_intervalDomainM_infValue_v_isCoboundedUnder
import Theorems.hex_e8.hex_0d.Thm_Chemotaxis_Paper3_intervalDomainM_rectangleLogGap_tendsto_zero_of_weighted_strong3
import Theorems.hex_af.hex_55.Thm_Chemotaxis_Paper3_intervalDomainM_rectangleLogGap_tendsto_zero_strong4
import Theorems.hex_37.hex_46.Thm_Chemotaxis_Paper3_intervalDomainM_spatialMin_slope_isBoundedUnder
import Theorems.hex_bf.hex_03.Thm_Chemotaxis_Paper3_intervalDomainM_spatialMin_slope_isCoboundedUnder
import Theorems.hex_f8.hex_07.Thm_Chemotaxis_Paper3_intervalDomainSpatialMin_slope_isBoundedUnder_of_positiveGlobalBoundedSolution
import Theorems.hex_e6.hex_5c.Thm_Chemotaxis_Paper3_intervalDomainSpatialMin_slope_isCoboundedUnder_of_positiveGlobalBoundedSolution
import Theorems.hex_cd.hex_11.Thm_Chemotaxis_Paper3_intervalDomain_actualLinear_boundary_min_point_left
import Theorems.hex_d8.hex_13.Thm_Chemotaxis_Paper3_intervalDomain_actualLinear_boundary_min_point_right
import Theorems.hex_aa.hex_df.Thm_Chemotaxis_Paper3_intervalDomain_actualLinear_uniformRightDerivLower
import Theorems.hex_b6.hex_9e.Thm_Chemotaxis_Paper3_intervalDomain_generalM_boundary_min_point_left
import Theorems.hex_1c.hex_17.Thm_Chemotaxis_Paper3_intervalDomain_generalM_boundary_min_point_right
import Theorems.hex_f9.hex_21.Thm_Chemotaxis_Paper3_intervalDomain_infValue_v_isCoboundedUnder_of_positiveGlobalBoundedSolution
import Theorems.hex_5f.hex_34.Thm_Chemotaxis_Paper3_interval_elliptic_lower_bound_of_source_ge
import Theorems.hex_04.hex_9d.Thm_Chemotaxis_Paper3_strong2MFloorCoefficient_exists_floor

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Second-derivative test at a local minimum.**  If `f` is
differentiable near `x`, its derivative has derivative `D` at `x`, and
`x` is a local minimum of `f`, then `0 ≤ D`. -/
theorem deriv2_nonneg_of_isLocalMin {f : ℝ → ℝ} {x D : ℝ}
    (hmin : IsLocalMin f x)
    (hdiff : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y)
    (hf'' : HasDerivAt (deriv f) D x) :
    0 ≤ D := by
  by_contra hD
  push Not at hD
  -- The derivative vanishes at the local minimum.
  have hf'0 : deriv f x = 0 := hmin.deriv_eq_zero
  -- The slope of `deriv f` at `x` tends to `D < 0`; to the right of `x`
  -- this forces `deriv f y < 0`.
  have hslope : Filter.Tendsto (slope (deriv f) x)
      (nhdsWithin x {x}ᶜ) (nhds D) :=
    hasDerivAt_iff_tendsto_slope.mp hf''
  have hev : ∀ᶠ y in nhdsWithin x {x}ᶜ,
      slope (deriv f) x y < D / 2 :=
    hslope.eventually_lt_const (by linarith)
  have hIoi_sub : Set.Ioi x ⊆ ({x}ᶜ : Set ℝ) := fun y hy =>
    Set.mem_compl_singleton_iff.mpr (ne_of_gt hy)
  have hev' : ∀ᶠ y in nhdsWithin x (Set.Ioi x),
      slope (deriv f) x y < D / 2 :=
    hev.filter_mono (nhdsWithin_mono x hIoi_sub)
  have hneg : ∀ᶠ y in nhdsWithin x (Set.Ioi x), deriv f y < 0 := by
    filter_upwards [hev', self_mem_nhdsWithin] with y hy hyI
    have hyx : 0 < y - x := sub_pos.mpr hyI
    have hslope_eq : slope (deriv f) x y = deriv f y / (y - x) := by
      rw [slope_def_field, hf'0]
      ring
    rw [hslope_eq] at hy
    have hD2 : D / 2 < 0 := by linarith
    have := (div_lt_iff₀ hyx).mp (lt_trans hy hD2)
    linarith [this]
  -- Extract concrete radii from the three eventual facts.
  obtain ⟨u, hu_mem, hu_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  have hboth : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y ∧ f x ≤ f y :=
    hdiff.and hmin
  rw [Metric.eventually_nhds_iff] at hboth
  obtain ⟨ε, hε, hball⟩ := hboth
  set η : ℝ := min ((u - x) / 2) (ε / 2) with hη_def
  have hux : 0 < u - x := sub_pos.mpr hu_mem
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  -- All points of `[x, x+η]` are differentiable and ≥ f x.
  have hIcc_props : ∀ y ∈ Set.Icc x (x + η),
      DifferentiableAt ℝ f y ∧ f x ≤ f y := by
    intro y hy
    apply hball
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor
    · have : η ≤ ε / 2 := min_le_right _ _
      linarith [hy.1, hy.2]
    · linarith [hy.1, hy.2, hε]
  -- `deriv f < 0` on the open part.
  have hderiv_neg : ∀ y ∈ Set.Ioo x (x + η), deriv f y < 0 := by
    intro y hy
    apply hu_sub
    have : η ≤ (u - x) / 2 := min_le_left _ _
    exact ⟨hy.1, by linarith [hy.2]⟩
  -- Strict decrease on `[x, x+η]` contradicts the local minimum.
  have hcont : ContinuousOn f (Set.Icc x (x + η)) := fun y hy =>
    ((hIcc_props y hy).1.continuousAt).continuousWithinAt
  have hanti : StrictAntiOn f (Set.Icc x (x + η)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
    intro y hy
    rw [interior_Icc] at hy
    exact hderiv_neg y hy
  have hlt : f (x + η) < f x :=
    hanti (Set.left_mem_Icc.mpr (by linarith))
      (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  have hge : f x ≤ f (x + η) :=
    (hIcc_props (x + η) (Set.right_mem_Icc.mpr (by linarith))).2
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The spatial minimum is attained and bounds slices from below. -/
theorem sliceMin_isMinOn {F : ℝ → ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Icc a b)
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      F t x = sInf (F t '' Set.Icc (0:ℝ) 1) := by
  have hslice : ContinuousOn (F t) (Set.Icc (0:ℝ) 1) := by
    intro x hx
    have := hF (t, x) ⟨ht, hx⟩
    exact (this.comp (Continuous.continuousWithinAt (by fun_prop))
      (fun y hy => ⟨ht, hy⟩) : ContinuousWithinAt (fun y => F t y) _ x)
  have himg : IsCompact (F t '' Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice
  have hne : (F t '' Set.Icc (0:ℝ) 1).Nonempty :=
    ⟨F t 0, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x, hx, hxeq⟩ := himg.sInf_mem hne
  exact ⟨x, hx, hxeq⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Continuity of the minimum trajectory** on a compact slab. -/
theorem sliceMin_continuousOn {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t => sInf (F t '' Set.Icc (0:ℝ) 1))
      (Set.Icc a b) := by
  -- Uniform continuity on the compact slab.
  have hcpt : IsCompact (Set.Icc a b ×ˢ Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hcpt.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hmod⟩ := huc (ε / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro s hs hst
  -- One-sided estimate `m s ≤ m t + ε/2` (and symmetrically).
  have hkey : ∀ r r' : ℝ, r ∈ Set.Icc a b → r' ∈ Set.Icc a b →
      dist r r' < δ →
      sInf (F r '' Set.Icc (0:ℝ) 1)
        ≤ sInf (F r' '' Set.Icc (0:ℝ) 1) + ε / 2 := by
    intro r r' hr hr' hrr'
    obtain ⟨x', hx', hx'eq⟩ := sliceMin_isMinOn hr' hF
    have hbdd : BddBelow (F r '' Set.Icc (0:ℝ) 1) := by
      have hslice : ContinuousOn (F r) (Set.Icc (0:ℝ) 1) := by
        intro x hx
        exact ((hF (r, x) ⟨hr, hx⟩).comp
          (Continuous.continuousWithinAt (by fun_prop))
          (fun y hy => ⟨hr, hy⟩) :
            ContinuousWithinAt (fun y => F r y) _ x)
      exact (isCompact_Icc.image_of_continuousOn hslice).bddBelow
    have hmem : F r x' ∈ F r '' Set.Icc (0:ℝ) 1 :=
      Set.mem_image_of_mem _ hx'
    have h1 : sInf (F r '' Set.Icc (0:ℝ) 1) ≤ F r x' := csInf_le hbdd hmem
    have h2 : dist (F r x') (F r' x') < ε / 2 := by
      have := hmod (r, x') ⟨hr, hx'⟩ (r', x') ⟨hr', hx'⟩ ?_
      · simpa [Function.uncurry] using this
      · rw [Prod.dist_eq]
        simp only [dist_self]
        rw [max_eq_left dist_nonneg]
        exact hrr'
    rw [Real.dist_eq] at h2
    have h3 : F r x' ≤ F r' x' + ε / 2 := by
      have := (abs_lt.mp h2).2
      linarith
    rw [← hx'eq]
    linarith
  have hfwd := hkey s t hs ht hst
  have hbwd := hkey t s ht hs (by rwa [dist_comm])
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Filter Topology
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem compactMin_liminf_ge_of_eventually_ge_sub
    {ι : Type*} {l : Filter ι} {q : ι → ℝ} {G : ℝ}
    (hcobdd : IsCoboundedUnder GE.ge l q)
    (hbdd : IsBoundedUnder GE.ge l q)
    (h : ∀ eps > 0, ∀ᶠ x in l, G - eps ≤ q x) :
    G ≤ Filter.liminf q l := by
  rw [Filter.le_liminf_iff' hcobdd hbdd]
  intro y hy
  have heps : 0 < G - y := sub_pos.mpr hy
  filter_upwards [h (G - y) heps] with x hx
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem lowerRightDini_min_ge_of_near_argmin_ft_lower
    {K : Set ℝ} {f ft : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {t G : ℝ}
    (H : CompactMinFamily K f z)
    (hderiv : UniformRightDerivLowerOnCompact K f ft t)
    (htime : UniformTimeContinuityOnCompact K f t)
    (hnear : ∀ eps > 0, ∃ rho > 0, ∀ x, x ∈ K →
      f t x ≤ z t + rho → G - eps ≤ ft t x)
    (hcobdd :
      IsCoboundedUnder GE.ge (𝓝[>] (0 : ℝ))
        (fun h : ℝ => (z (t + h) - z t) / h))
    (hbdd :
      IsBoundedUnder GE.ge (𝓝[>] (0 : ℝ))
        (fun h : ℝ => (z (t + h) - z t) / h)) :
    G ≤ compactMinLowerRightDini z t := by
  refine compactMin_liminf_ge_of_eventually_ge_sub hcobdd hbdd ?_
  intro eps heps
  let e := eps / 3
  have he : 0 < e := by dsimp [e]; linarith
  rcases hnear e he with ⟨rho, hrho, hnear'⟩
  rcases htime (rho / 4) (by positivity) with ⟨etaT, hetaT, hT⟩
  rcases hderiv e he with ⟨etaD, hetaD, hD⟩
  let eta := min etaT etaD
  have heta : 0 < eta := lt_min hetaT hetaD
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo (0 : ℝ) eta :=
    Ioo_mem_nhdsGT heta
  filter_upwards [hev] with h hh
  have hh0 : 0 < h := hh.1
  have hhT : h < etaT := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hhD : h < etaD := lt_of_lt_of_le hh.2 (min_le_right _ _)
  rcases H.exists_min (t + h) with ⟨xh, hxhK, hxh⟩
  rcases H.exists_min t with ⟨x0, hx0K, hx0⟩
  have htxh_abs := hT h hh0 hhT xh hxhK
  have htx0_abs := hT h hh0 hhT x0 hx0K
  have htxh_le : f t xh ≤ f (t + h) xh + rho / 4 := by
    have := (abs_le.mp htxh_abs).1
    linarith
  have htx0_le : f (t + h) x0 ≤ f t x0 + rho / 4 := by
    have := (abs_le.mp htx0_abs).2
    linarith
  have hnear_xh : f t xh ≤ z t + rho := by
    have hz0 : z (t + h) ≤ f (t + h) x0 := H.z_le (t + h) x0 hx0K
    linarith
  have hft : G - e ≤ ft t xh := hnear' xh hxhK hnear_xh
  have hquot1 : ft t xh - e ≤ (f (t + h) xh - f t xh) / h :=
    hD h hh0 hhD xh hxhK
  have hnum : f (t + h) xh - f t xh ≤ z (t + h) - z t := by
    have hz : z t ≤ f t xh := H.z_le t xh hxhK
    linarith
  have hquot2 :
      (f (t + h) xh - f t xh) / h ≤ (z (t + h) - z t) / h :=
    div_le_div_of_nonneg_right hnum (le_of_lt hh0)
  have h2e : 2 * e ≤ eps := by dsimp [e]; linarith
  linarith
end
end Chemotaxis.Paper3
end

section
open Filter Topology
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem compact_near_argmin_lower_of_exact
    {K : Set ℝ} {F dF : ℝ → ℝ} {z G : ℝ}
    (hK : IsCompact K)
    (hzle : ∀ x, x ∈ K → z ≤ F x)
    (hF : ContinuousOn F K)
    (hdF : ContinuousOn dF K)
    (hexact : ∀ x, x ∈ K → F x = z → G ≤ dF x) :
    ∀ eps > 0, ∃ rho > 0, ∀ x, x ∈ K → F x ≤ z + rho →
      G - eps ≤ dF x := by
  intro eps heps
  by_contra h
  push Not at h
  have hbad : ∀ n : ℕ, ∃ x, x ∈ K ∧
      F x ≤ z + (1 : ℝ) / ((n : ℝ) + 1) ∧ dF x < G - eps := by
    intro n
    exact h ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
  choose xs hxsK hxsNear hxsBad using hbad
  obtain ⟨xstar, hxstarK, φ, hφmono, hxlim⟩ := hK.tendsto_subseq hxsK
  have hF_lim : Tendsto (fun k => F (xs (φ k))) atTop (nhds (F xstar)) := by
    have hcwa : ContinuousWithinAt F K xstar := hF xstar hxstarK
    exact hcwa.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hxlim, Filter.Eventually.of_forall (fun k => hxsK (φ k))⟩)
  have hupper_lim :
      Tendsto (fun k : ℕ => z + (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (nhds z) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) := by
      apply Tendsto.div_atTop tendsto_const_nhds
      exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add (h0.comp hφmono.tendsto_atTop)
  have hF_to_z : Tendsto (fun k => F (xs (φ k))) atTop (nhds z) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hupper_lim ?_ ?_
    · intro k
      exact hzle (xs (φ k)) (hxsK (φ k))
    · intro k
      exact hxsNear (φ k)
  have hFx : F xstar = z := tendsto_nhds_unique hF_lim hF_to_z
  have hdF_lim : Tendsto (fun k => dF (xs (φ k))) atTop (nhds (dF xstar)) := by
    have hcwa : ContinuousWithinAt dF K xstar := hdF xstar hxstarK
    exact hcwa.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hxlim, Filter.Eventually.of_forall (fun k => hxsK (φ k))⟩)
  have hdF_le : dF xstar ≤ G - eps :=
    le_of_tendsto hdF_lim
      (Filter.Eventually.of_forall (fun k => le_of_lt (hxsBad (φ k))))
  have hdF_ge : G ≤ dF xstar := hexact xstar hxstarK hFx
  linarith
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma IsPaper2GlobalClassicalSolution.classical
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {p : CM2Params} {T : ℝ}
    {u v : ℝ → D.Point → ℝ}
    (h : IsPaper2GlobalClassicalSolution D p u v) (hT : 0 < T) :
    IsPaper2ClassicalSolution D p T u v :=
  h T hT
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma Theta_beta_pos {beta : ℝ} (hbeta : 0 < beta) :
    0 < Theta_beta beta := by
  unfold Theta_beta
  positivity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma Theta_beta_zero :
    Theta_beta 0 = 1 := by
  norm_num [Theta_beta]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma Theta_beta_pos_of_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 < Theta_beta beta := by
  by_cases hzero : beta = 0
  · subst beta
    rw [Theta_beta_zero]
    norm_num
  · exact Theta_beta_pos (lt_of_le_of_ne hbeta (Ne.symm hzero))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma Theta_beta_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 ≤ Theta_beta beta := by
  exact (Theta_beta_pos_of_nonneg hbeta).le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma Psi_beta_eq_beta_mul_Theta_beta {beta : ℝ} (hbeta : 0 < beta) :
    Psi_beta beta = beta * Theta_beta beta := by
  have hden_pos : 0 < 1 + beta := by linarith
  unfold Psi_beta Theta_beta
  rw [Real.div_rpow hbeta.le hden_pos.le]
  rw [show 1 + beta = beta + 1 by ring]
  rw [Real.rpow_add_one hbeta.ne' beta]
  have hden_nonneg : 0 ≤ beta + 1 := by linarith
  rw [Real.rpow_neg hden_nonneg]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos (by linarith : 0 < beta + 1) (beta + 1))]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Direct scalar form of Paper2 Lemma 2.5, without going through the
theorem-shaped `Prop` wrapper. -/
theorem Lemma_2_5_direct
    {beta v : ℝ} (hbeta : 0 < beta) (hv : 0 < v) :
    beta * v / (1 + v) ^ (1 + beta) ≤ Psi_beta beta := by
  have hden_pos : 0 < 1 + beta := by linarith
  have hvden_pos : 0 < 1 + v := by linarith
  have hweights : 1 / (1 + beta) + beta / (1 + beta) = 1 := by
    field_simp [ne_of_gt hden_pos]
  have hgm :=
    Real.geom_mean_le_arith_mean2_weighted
      (show 0 ≤ 1 / (1 + beta) by positivity)
      (show 0 ≤ beta / (1 + beta) by positivity)
      (mul_nonneg hbeta.le hv.le)
      (show 0 ≤ (1 : ℝ) by norm_num)
      hweights
      (p₁ := beta * v) (p₂ := 1)
  have hgm' :
      (beta * v) ^ (1 / (1 + beta)) ≤ beta * (1 + v) / (1 + beta) := by
    calc
      (beta * v) ^ (1 / (1 + beta))
          ≤ beta / (beta + 1) + (beta + 1)⁻¹ * (beta * v) := by
            simpa [Real.one_rpow, one_div, add_comm] using hgm
      _ = beta * (1 + v) / (1 + beta) := by
            field_simp [ne_of_gt hden_pos]
            ring
  have hpow :=
    Real.rpow_le_rpow
      (Real.rpow_nonneg (mul_nonneg hbeta.le hv.le) _)
      hgm' (show 0 ≤ 1 + beta by linarith)
  have hleft_eq :
      ((beta * v) ^ (1 / (1 + beta))) ^ (1 + beta) = beta * v := by
    rw [← Real.rpow_mul (mul_nonneg hbeta.le hv.le)]
    have hprod : 1 / (1 + beta) * (1 + beta) = 1 := by
      field_simp [ne_of_gt hden_pos]
    rw [hprod, Real.rpow_one]
  have hrhs_eq :
      (beta * (1 + v) / (1 + beta)) ^ (1 + beta) =
        Psi_beta beta * (1 + v) ^ (1 + beta) := by
    have hbase : beta * (1 + v) / (1 + beta) = (beta / (1 + beta)) * (1 + v) := by
      ring
    rw [hbase]
    rw [Real.mul_rpow (div_nonneg hbeta.le hden_pos.le) hvden_pos.le]
    rfl
  have hmain : beta * v ≤ Psi_beta beta * (1 + v) ^ (1 + beta) := by
    rw [hleft_eq, hrhs_eq] at hpow
    exact hpow
  have hden_rpow_pos : 0 < (1 + v) ^ (1 + beta) :=
    Real.rpow_pos_of_pos hvden_pos _
  exact (div_le_iff₀ hden_rpow_pos).mpr hmain
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Normalized `Theta_beta` form of Paper2 Lemma 2.5.  This is the same sharp
bound after dividing the Lemma 2.5 expression by the positive parameter
`beta`. -/
theorem Lemma_2_5_normalized_Theta_bound
    {beta v : ℝ} (hbeta : 0 < beta) (hv : 0 < v) :
    v / (1 + v) ^ (1 + beta) ≤ Theta_beta beta := by
  have h :=
    Chemotaxis.Paper2.Lemma_2_5_direct (beta := beta) (v := v) hbeta hv
  rw [Psi_beta_eq_beta_mul_Theta_beta hbeta] at h
  have hmul :
      beta * (v / (1 + v) ^ (1 + beta)) ≤
        beta * Theta_beta beta := by
    simpa [mul_div_assoc] using h
  exact le_of_mul_le_mul_left hmul hbeta
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Chemotaxis divergence at a spatial critical point.**  If `u_x(x*) = 0`,
the chemical profile `v = lift` is `C²` near `x*` with `1+v ≥ 1 > 0` (from
`v ≥ 0`), then the chemotaxis divergence equals `u(x*)·P'`, `P'` the flux
coefficient. -/
theorem chemDiv_at_critical
    {p : CM2Params} {u v : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    {vx vxx : ℝ}
    (hux : HasDerivAt (intervalDomainLift u) 0 x.1)
    (hv : HasDerivAt (intervalDomainLift v) vx x.1)
    (hvxx : HasDerivAt (deriv (intervalDomainLift v)) vxx x.1)
    (hvnn : ∀ y, 0 ≤ intervalDomainLift v y) :
    intervalDomainChemotaxisDiv p u v x =
      intervalDomainLift u x.1 *
        (-p.β * (1 + intervalDomainLift v x.1) ^ (-p.β - 1) * vx ^ 2
          + (1 + intervalDomainLift v x.1) ^ (-p.β) * vxx) := by
  set V : ℝ → ℝ := intervalDomainLift v with hV_def
  set U : ℝ → ℝ := intervalDomainLift u with hU_def
  -- `1 + V y > 0` everywhere (V ≥ 0).
  have hpos : ∀ y, (0:ℝ) < 1 + V y := fun y => by
    have := hvnn y; rw [hV_def]; linarith [hvnn y]
  -- Division form of the flux integrand equals the `rpow`-`(−β)` form.
  have hPeq : (fun y => deriv V y / (1 + V y) ^ p.β)
      = (fun y => deriv V y * (1 + V y) ^ (-p.β)) := by
    funext y
    rw [Real.rpow_neg (le_of_lt (hpos y)), div_eq_mul_inv]
  -- The flux integrand has derivative `P'` at `x.1`.
  have hP : HasDerivAt (fun y => deriv V y / (1 + V y) ^ p.β)
      (-p.β * (1 + V x.1) ^ (-p.β - 1) * vx ^ 2
        + (1 + V x.1) ^ (-p.β) * vxx) x.1 := by
    rw [hPeq]
    exact flux_integrand_hasDerivAt hv hvxx (hpos x.1)
  -- `chemDiv = deriv (U · P_div) x.1`, factored via `mul_div_assoc`.
  have hFeq : (fun y => U y * deriv V y / (1 + V y) ^ p.β)
      = (fun y => U y * (deriv V y / (1 + V y) ^ p.β)) := by
    funext y; rw [mul_div_assoc]
  -- Product rule with `U_x = 0` (annotate the lambda so `.deriv` matches).
  have hmul : HasDerivAt (fun y => U y * (deriv V y / (1 + V y) ^ p.β))
      (0 * (deriv V x.1 / (1 + V x.1) ^ p.β)
        + U x.1 * (-p.β * (1 + V x.1) ^ (-p.β - 1) * vx ^ 2
          + (1 + V x.1) ^ (-p.β) * vxx)) x.1 := hux.mul hP
  rw [intervalDomainChemotaxisDiv, ← hU_def, ← hV_def, hFeq, hmul.deriv]
  ring
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Chemotaxis.IntervalDomain Filter Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The zero-extension lift attains a local minimum (over `ℝ`) at an interior
spatial argmin. -/
theorem intervalDomainLift_isLocalMin_of_argmin
    {u : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (hmin : ∀ y, u x ≤ u y) (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1) :
    IsLocalMin (intervalDomainLift u) x.1 := by
  -- `x.1 ∈ Icc`, so `lift u x.1 = u x`.
  have hxIcc : x.1 ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hint
  have hlift_x : intervalDomainLift u x.1 = u x := by
    rw [intervalDomainLift, dif_pos hxIcc]
  -- On the open interior `(0,1) ∈ 𝓝 x.1`, the lift dominates its value at `x.1`.
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨Set.Ioo (0:ℝ) 1, isOpen_Ioo.mem_nhds hint, fun y hy => ?_⟩
  have hyIcc : y ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hy
  rw [hlift_x, intervalDomainLift, dif_pos hyIcc]
  exact hmin ⟨y, hyIcc⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Vanishing spatial derivative at an interior argmin.** -/
theorem interior_argmin_deriv_zero
    {u : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (hmin : ∀ y, u x ≤ u y) (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    (hdiff : DifferentiableAt ℝ (intervalDomainLift u) x.1) :
    HasDerivAt (intervalDomainLift u) 0 x.1 := by
  have hlm := intervalDomainLift_isLocalMin_of_argmin hmin hint
  have hz : deriv (intervalDomainLift u) x.1 = 0 := hlm.deriv_eq_zero
  have := hdiff.hasDerivAt
  rwa [hz] at this
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMMinPersistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The faithful general-`m` chemotaxis divergence at a positive spatial
critical point. -/
theorem chemDivM_at_critical
    {p : CM2Params} {u v : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    {vx vxx : ℝ}
    (hu_pos : 0 < intervalDomainLift u x.1)
    (hux : HasDerivAt (intervalDomainLift u) 0 x.1)
    (hv : HasDerivAt (intervalDomainLift v) vx x.1)
    (hvxx : HasDerivAt (deriv (intervalDomainLift v)) vxx x.1)
    (hvnn : ∀ y, 0 ≤ intervalDomainLift v y) :
    intervalDomainChemotaxisDivM p u v x =
      intervalDomainLift u x.1 ^ p.m *
        (-p.β * (1 + intervalDomainLift v x.1) ^ (-p.β - 1) * vx ^ 2
          + (1 + intervalDomainLift v x.1) ^ (-p.β) * vxx) := by
  set V : ℝ → ℝ := intervalDomainLift v with hV_def
  set U : ℝ → ℝ := intervalDomainLift u with hU_def
  have hpos : ∀ y, (0 : ℝ) < 1 + V y := fun y => by
    have := hvnn y
    rw [hV_def]
    linarith
  have hPeq : (fun y => deriv V y / (1 + V y) ^ p.β) =
      (fun y => deriv V y * (1 + V y) ^ (-p.β)) := by
    funext y
    rw [Real.rpow_neg (le_of_lt (hpos y)), div_eq_mul_inv]
  have hP : HasDerivAt (fun y => deriv V y / (1 + V y) ^ p.β)
      (-p.β * (1 + V x.1) ^ (-p.β - 1) * vx ^ 2
        + (1 + V x.1) ^ (-p.β) * vxx) x.1 := by
    rw [hPeq]
    exact Chemotaxis.MinPersistenceAtoms.flux_integrand_hasDerivAt
      hv hvxx (hpos x.1)
  have hUpow : HasDerivAt (fun y => U y ^ p.m) 0 x.1 := by
    have hchain := hux.rpow_const (p := p.m)
      (Or.inl (ne_of_gt hu_pos))
    convert hchain using 1; ring
  have hFeq :
      (fun y => U y ^ p.m * deriv V y / (1 + V y) ^ p.β) =
        (fun y => U y ^ p.m * (deriv V y / (1 + V y) ^ p.β)) := by
    funext y
    rw [mul_div_assoc]
  have hmul : HasDerivAt
      (fun y => U y ^ p.m * (deriv V y / (1 + V y) ^ p.β))
      (0 * (deriv V x.1 / (1 + V x.1) ^ p.β) +
        U x.1 ^ p.m *
          (-p.β * (1 + V x.1) ^ (-p.β - 1) * vx ^ 2
            + (1 + V x.1) ^ (-p.β) * vxx)) x.1 := by
    have hsimpa := hUpow.mul hP
    exact hsimpa
  rw [intervalDomainChemotaxisDivM, ← hU_def, ← hV_def, hFeq, hmul.deriv]
  ring
end Chemotaxis.Paper2.IntervalDomainMMinPersistence
end
end

section
open Chemotaxis.IntervalDomain Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Nonnegative second derivative at an interior argmin.**  If `x*` is a
spatial argmin of `u` in the open interior and the lift is `C²` there, then
`0 ≤ (lift u)''(x*)`. -/
theorem interior_argmin_deriv2_nonneg
    {u : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (hmin : ∀ y, u x ≤ u y) (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    (hu_c2 : ContDiffOn ℝ 2 (intervalDomainLift u) (Set.Ioo (0 : ℝ) 1)) :
    0 ≤ deriv (deriv (intervalDomainLift u)) x.1 := by
  have hlm := intervalDomainLift_isLocalMin_of_argmin hmin hint
  have hdiff_ev : ∀ᶠ y in nhds x.1, DifferentiableAt ℝ (intervalDomainLift u) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hint] with y hy
    exact (hu_c2.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds hy)
  have hf'' := (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hu_c2 hint).2
  exact deriv2_nonneg_of_isLocalMin hlm hdiff_ev hf''
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2
open Filter Set
open scoped Topology
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
@[simp] lemma bernoulliLogisticDenominator_zero
    (p : CM2Params) (u₀ : ℝ) :
    bernoulliLogisticDenominator p u₀ 0 = u₀ ^ (-p.α) := by
  simp [bernoulliLogisticDenominator, bernoulliLogisticWeight]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
@[simp] lemma bernoulliLogisticSolution_of_nonneg
    (p : CM2Params) (u₀ t : ℝ) (ht : 0 ≤ t) :
    bernoulliLogisticSolution p u₀ t = bernoulliLogisticForward p u₀ t := by
  simp [bernoulliLogisticSolution, ht]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
@[simp] lemma bernoulliLogisticSolution_of_neg
    (p : CM2Params) (u₀ t : ℝ) (ht : t < 0) :
    bernoulliLogisticSolution p u₀ t =
      u₀ * Real.exp ((p.a - p.b * u₀ ^ p.α) * t) := by
  simp [bernoulliLogisticSolution, not_le.mpr ht]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma bernoulliLogisticDenominator_pos_of_nonneg_time
    (p : CM2Params) {u₀ t : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (hu₀ : 0 < u₀) (ht : 0 ≤ t) :
    0 < bernoulliLogisticDenominator p u₀ t := by
  set w := bernoulliLogisticWeight p t
  have hw_pos : 0 < w := by
    simpa [w, bernoulliLogisticWeight, mul_assoc] using
      (Real.exp_pos (-(p.α * p.a) * t))
  have harg_nonpos : -(p.α * p.a) * t ≤ 0 := by
    have hprod : 0 ≤ (p.α * p.a) * t :=
      mul_nonneg (mul_nonneg p.hα.le ha.le) ht
    linarith
  have hw_le_one : w ≤ 1 := by
    simpa [w, bernoulliLogisticWeight] using Real.exp_le_one_iff.mpr harg_nonpos
  have hc_pos : 0 < u₀ ^ (-p.α) := Real.rpow_pos_of_pos hu₀ _
  have hq_pos : 0 < p.b / p.a := div_pos hb ha
  have hden_eq :
      bernoulliLogisticDenominator p u₀ t =
        u₀ ^ (-p.α) * w + (p.b / p.a) * (1 - w) := by
    simp [bernoulliLogisticDenominator, w]
    ring
  rw [hden_eq]
  exact add_pos_of_pos_of_nonneg (mul_pos hc_pos hw_pos)
    (mul_nonneg hq_pos.le (sub_nonneg.mpr hw_le_one))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma bernoulliLogisticSolution_pos
    (p : CM2Params) {u₀ t : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (hu₀ : 0 < u₀) :
    0 < bernoulliLogisticSolution p u₀ t := by
  by_cases ht : 0 ≤ t
  · rw [bernoulliLogisticSolution_of_nonneg p u₀ t ht]
    exact Real.rpow_pos_of_pos
      (bernoulliLogisticDenominator_pos_of_nonneg_time p ha hb hu₀ ht) _
  · have ht_neg : t < 0 := not_le.mp ht
    rw [bernoulliLogisticSolution_of_neg p u₀ t ht_neg]
    exact mul_pos hu₀ (Real.exp_pos _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma bernoulliLogisticWeight_hasDerivAt (p : CM2Params) (t : ℝ) :
    HasDerivAt (fun s : ℝ => bernoulliLogisticWeight p s)
      (-(p.α * p.a) * bernoulliLogisticWeight p t) t := by
  have h :=
    (((hasDerivAt_id t).const_mul (-(p.α * p.a))).exp)
  simpa [bernoulliLogisticWeight, mul_comm, mul_left_comm, mul_assoc] using h
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma bernoulliLogisticDenominator_hasDerivAt
    (p : CM2Params) (u₀ t : ℝ) :
    HasDerivAt (fun s : ℝ => bernoulliLogisticDenominator p u₀ s)
      ((u₀ ^ (-p.α) - p.b / p.a) *
        (-(p.α * p.a) * bernoulliLogisticWeight p t)) t := by
  have hweight := bernoulliLogisticWeight_hasDerivAt p t
  have hmul :=
    hweight.const_mul (u₀ ^ (-p.α) - p.b / p.a)
  simpa [bernoulliLogisticDenominator, mul_comm, mul_left_comm, mul_assoc] using
    hmul.const_add (p.b / p.a)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma bernoulliLogisticForward_hasDerivAt_raw
    (p : CM2Params) {u₀ t : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (hu₀ : 0 < u₀) (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ => bernoulliLogisticForward p u₀ s)
      (((u₀ ^ (-p.α) - p.b / p.a) *
          (-(p.α * p.a) * bernoulliLogisticWeight p t)) *
        (-1 / p.α) *
        (bernoulliLogisticDenominator p u₀ t) ^ (-1 / p.α - 1)) t := by
  have hden_pos :
      0 < bernoulliLogisticDenominator p u₀ t :=
    bernoulliLogisticDenominator_pos_of_nonneg_time p ha hb hu₀ ht
  have hden_ne : bernoulliLogisticDenominator p u₀ t ≠ 0 :=
    ne_of_gt hden_pos
  have hden := bernoulliLogisticDenominator_hasDerivAt p u₀ t
  simpa [bernoulliLogisticForward] using
    (hden.rpow_const (Or.inl hden_ne) (p := -1 / p.α))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma bernoulliLogisticForward_raw_derivative_eq_vectorField
    (p : CM2Params) {u₀ t : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (hu₀ : 0 < u₀) (ht : 0 ≤ t) :
    (((u₀ ^ (-p.α) - p.b / p.a) *
          (-(p.α * p.a) * bernoulliLogisticWeight p t)) *
        (-1 / p.α) *
        (bernoulliLogisticDenominator p u₀ t) ^ (-1 / p.α - 1)) =
      bernoulliLogisticForward p u₀ t *
        (p.a - p.b * (bernoulliLogisticForward p u₀ t) ^ p.α) := by
  set D := bernoulliLogisticDenominator p u₀ t
  have hD_pos : 0 < D := by
    simpa [D] using
      bernoulliLogisticDenominator_pos_of_nonneg_time p ha hb hu₀ ht
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hα_ne : p.α ≠ 0 := ne_of_gt p.hα
  have ha_ne : p.a ≠ 0 := ne_of_gt ha
  have hD_sub :
      D - p.b / p.a =
        (u₀ ^ (-p.α) - p.b / p.a) * bernoulliLogisticWeight p t := by
    simp [D, bernoulliLogisticDenominator]
  have hfactor :
      (u₀ ^ (-p.α) - p.b / p.a) *
          (-(p.α * p.a) * bernoulliLogisticWeight p t) =
        -(p.α * p.a) * (D - p.b / p.a) := by
    rw [hD_sub]
    ring
  have hpow_add :
      D ^ (-1 / p.α - 1) = D ^ (-1 / p.α) * D⁻¹ := by
    rw [show -1 / p.α - 1 = -1 / p.α + (-1 : ℝ) by ring]
    rw [Real.rpow_add hD_pos]
    rw [Real.rpow_neg_one]
  have hpow_alpha :
      (D ^ (-1 / p.α)) ^ p.α = D⁻¹ := by
    rw [← Real.rpow_mul hD_pos.le]
    have hmul : (-1 / p.α) * p.α = -1 := by
      field_simp [hα_ne]
    rw [hmul, Real.rpow_neg_one]
  calc
    (((u₀ ^ (-p.α) - p.b / p.a) *
          (-(p.α * p.a) * bernoulliLogisticWeight p t)) *
        (-1 / p.α) * D ^ (-1 / p.α - 1))
        = (-(p.α * p.a) * (D - p.b / p.a)) *
            (-1 / p.α) * D ^ (-1 / p.α - 1) := by rw [hfactor]
    _ = p.a * (D - p.b / p.a) * (D ^ (-1 / p.α) * D⁻¹) := by
      rw [hpow_add]
      field_simp [hα_ne]
    _ = D ^ (-1 / p.α) * (p.a - p.b * D⁻¹) := by
      field_simp [hD_ne, ha_ne]
    _ = bernoulliLogisticForward p u₀ t *
        (p.a - p.b * (bernoulliLogisticForward p u₀ t) ^ p.α) := by
      rw [show bernoulliLogisticForward p u₀ t = D ^ (-1 / p.α) by
        simp [bernoulliLogisticForward, D]]
      rw [hpow_alpha]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma bernoulliLogisticForward_hasDerivAt
    (p : CM2Params) {u₀ t : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (hu₀ : 0 < u₀) (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ => bernoulliLogisticForward p u₀ s)
      (bernoulliLogisticForward p u₀ t *
        (p.a - p.b * (bernoulliLogisticForward p u₀ t) ^ p.α)) t :=
  (bernoulliLogisticForward_hasDerivAt_raw p ha hb hu₀ ht).congr_deriv
    (bernoulliLogisticForward_raw_derivative_eq_vectorField p ha hb hu₀ ht)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
@[simp] lemma bernoulliLogisticForward_zero
    (p : CM2Params) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    bernoulliLogisticForward p u₀ 0 = u₀ := by
  have hα_ne : p.α ≠ 0 := ne_of_gt p.hα
  rw [bernoulliLogisticForward, bernoulliLogisticDenominator_zero]
  rw [← Real.rpow_mul hu₀.le]
  have hmul : (-p.α) * (-1 / p.α) = 1 := by
    field_simp [hα_ne]
  rw [hmul, Real.rpow_one]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma bernoulliLogisticSolution_hasDerivAt_of_pos_time
    (p : CM2Params) {u₀ t : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (hu₀ : 0 < u₀) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => bernoulliLogisticSolution p u₀ s)
      (bernoulliLogisticSolution p u₀ t *
        (p.a - p.b * (bernoulliLogisticSolution p u₀ t) ^ p.α)) t := by
  have hbranch :
      (fun s : ℝ => bernoulliLogisticSolution p u₀ s) =ᶠ[𝓝 t]
        (fun s : ℝ => bernoulliLogisticForward p u₀ s) := by
    filter_upwards [eventually_ge_nhds ht] with s hs
    exact bernoulliLogisticSolution_of_nonneg p u₀ s hs
  have hsol_t :
      bernoulliLogisticSolution p u₀ t =
        bernoulliLogisticForward p u₀ t :=
    bernoulliLogisticSolution_of_nonneg p u₀ t ht.le
  simpa [hsol_t] using
    (bernoulliLogisticForward_hasDerivAt p ha hb hu₀ ht.le).congr_of_eventuallyEq hbranch
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma bernoulliLogisticSolution_hasDerivAt_of_neg_time
    (p : CM2Params) {u₀ t : ℝ} (ht : t < 0) :
    HasDerivAt (fun s : ℝ => bernoulliLogisticSolution p u₀ s)
      (bernoulliLogisticSolutionDerivative p u₀ t) t := by
  let c : ℝ := p.a - p.b * u₀ ^ p.α
  have hbranch :
      (fun s : ℝ => bernoulliLogisticSolution p u₀ s) =ᶠ[𝓝 t]
        (fun s : ℝ => u₀ * Real.exp (c * s)) := by
    filter_upwards [eventually_lt_nhds ht] with s hs
    simp [bernoulliLogisticSolution_of_neg p u₀ s hs, c]
  have hneg :
      HasDerivAt (fun s : ℝ => u₀ * Real.exp (c * s))
        (u₀ * Real.exp (c * t) * c) t := by
    have h := (((hasDerivAt_id t).const_mul c).exp).const_mul u₀
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  simpa [bernoulliLogisticSolutionDerivative, not_le.mpr ht, c, mul_comm, mul_left_comm,
    mul_assoc] using hneg.congr_of_eventuallyEq hbranch
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma bernoulliLogisticSolution_hasDerivAt_zero
    (p : CM2Params) {u₀ : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (hu₀ : 0 < u₀) :
    HasDerivAt (fun s : ℝ => bernoulliLogisticSolution p u₀ s)
      (bernoulliLogisticSolutionDerivative p u₀ 0) 0 := by
  let d : ℝ := bernoulliLogisticInitialDerivative p u₀
  let c : ℝ := p.a - p.b * u₀ ^ p.α
  have hforward0 : bernoulliLogisticForward p u₀ 0 = u₀ :=
    bernoulliLogisticForward_zero p hu₀
  have hderiv_def : bernoulliLogisticSolutionDerivative p u₀ 0 = d := by
    simp [bernoulliLogisticSolutionDerivative, bernoulliLogisticInitialDerivative,
      hforward0, d]
  have hforward_deriv :
      HasDerivAt (fun s : ℝ => bernoulliLogisticForward p u₀ s) d 0 := by
    simpa [bernoulliLogisticInitialDerivative, hforward0, d] using
      (bernoulliLogisticForward_hasDerivAt p ha hb hu₀ (le_rfl : 0 ≤ (0 : ℝ)))
  have hright :
      HasDerivWithinAt (fun s : ℝ => bernoulliLogisticSolution p u₀ s) d
        (Ici (0 : ℝ)) 0 := by
    refine hforward_deriv.hasDerivWithinAt.congr ?_ ?_
    · intro s hs
      exact bernoulliLogisticSolution_of_nonneg p u₀ s hs
    · exact bernoulliLogisticSolution_of_nonneg p u₀ 0 le_rfl
  have hnegative_deriv :
      HasDerivAt (fun s : ℝ => u₀ * Real.exp (c * s)) d 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul c).exp).const_mul u₀
    simpa [bernoulliLogisticInitialDerivative, c, d, mul_comm, mul_left_comm, mul_assoc] using h
  have hleft :
      HasDerivWithinAt (fun s : ℝ => bernoulliLogisticSolution p u₀ s) d
        (Iic (0 : ℝ)) 0 := by
    refine hnegative_deriv.hasDerivWithinAt.congr ?_ ?_
    · intro s hs
      by_cases hs0 : s = 0
      · subst s
        simp [bernoulliLogisticSolution, hforward0, c]
      · have hsneg : s < 0 := lt_of_le_of_ne hs hs0
        simp [bernoulliLogisticSolution_of_neg p u₀ s hsneg, c]
    · simp [bernoulliLogisticSolution, hforward0, c]
  have hunion : Iic (0 : ℝ) ∪ Ici (0 : ℝ) = univ := by
    ext x
    constructor
    · intro _; trivial
    · intro _
      by_cases hx : x ≤ 0
      · exact Or.inl hx
      · exact Or.inr (le_of_lt (not_le.mp hx))
  have hboth :
      HasDerivWithinAt (fun s : ℝ => bernoulliLogisticSolution p u₀ s) d
        (Iic (0 : ℝ) ∪ Ici (0 : ℝ)) 0 :=
    hleft.union hright
  have hAt :
      HasDerivAt (fun s : ℝ => bernoulliLogisticSolution p u₀ s) d 0 := by
    rw [← hasDerivWithinAt_univ]
    simpa [hunion] using hboth
  simpa [hderiv_def] using hAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma bernoulliLogisticSolution_hasDerivAt
    (p : CM2Params) {u₀ t : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (hu₀ : 0 < u₀) :
    HasDerivAt (fun s : ℝ => bernoulliLogisticSolution p u₀ s)
      (bernoulliLogisticSolutionDerivative p u₀ t) t := by
  by_cases ht_pos : 0 < t
  · have hsol_t :
        bernoulliLogisticSolution p u₀ t =
          bernoulliLogisticForward p u₀ t :=
      bernoulliLogisticSolution_of_nonneg p u₀ t ht_pos.le
    simpa [bernoulliLogisticSolutionDerivative, ht_pos.le, hsol_t] using
      bernoulliLogisticSolution_hasDerivAt_of_pos_time p ha hb hu₀ ht_pos
  · have ht_le : t ≤ 0 := le_of_not_gt ht_pos
    by_cases ht_zero : t = 0
    · subst t
      exact bernoulliLogisticSolution_hasDerivAt_zero p ha hb hu₀
    · have ht_neg : t < 0 := lt_of_le_of_ne ht_le ht_zero
      exact bernoulliLogisticSolution_hasDerivAt_of_neg_time p ht_neg
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma bernoulliLogisticWeight_tendsto_atTop
    (p : CM2Params) (ha : 0 < p.a) :
    Tendsto (fun t : ℝ => bernoulliLogisticWeight p t) atTop (𝓝 0) := by
  have hcoef : -(p.α * p.a) < 0 := by
    linarith [mul_pos p.hα ha]
  have hlin : Tendsto (fun t : ℝ => -(p.α * p.a) * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg hcoef
  change Tendsto (fun t : ℝ => Real.exp (-(p.α * p.a) * t)) atTop (𝓝 0)
  exact Real.tendsto_exp_atBot.comp hlin
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma bernoulliLogisticDenominator_tendsto_atTop
    (p : CM2Params) (u₀ : ℝ) (ha : 0 < p.a) :
    Tendsto (fun t : ℝ => bernoulliLogisticDenominator p u₀ t)
      atTop (𝓝 (p.b / p.a)) := by
  have hweight := bernoulliLogisticWeight_tendsto_atTop p ha
  have hterm :
      Tendsto (fun t : ℝ =>
        (u₀ ^ (-p.α) - p.b / p.a) * bernoulliLogisticWeight p t)
        atTop (𝓝 0) := by
    simpa using hweight.const_mul (u₀ ^ (-p.α) - p.b / p.a)
  simpa [bernoulliLogisticDenominator] using hterm.const_add (p.b / p.a)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma logisticEquilibrium_rpow_inv
    (p : CM2Params) (ha : 0 < p.a) (hb : 0 < p.b) :
    (p.b / p.a) ^ (-1 / p.α) =
      (p.a / p.b) ^ (1 / p.α) := by
  rw [show -1 / p.α = -(1 / p.α) by ring]
  rw [Real.rpow_neg_eq_inv_rpow]
  congr 1
  field_simp [ne_of_gt ha, ne_of_gt hb]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma bernoulliLogisticForward_tendsto_atTop
    (p : CM2Params) (u₀ : ℝ) (ha : 0 < p.a) (hb : 0 < p.b) :
    Tendsto (fun t : ℝ => bernoulliLogisticForward p u₀ t)
      atTop (𝓝 ((p.a / p.b) ^ (1 / p.α))) := by
  have hden := bernoulliLogisticDenominator_tendsto_atTop p u₀ ha
  have hq_ne : p.b / p.a ≠ 0 := ne_of_gt (div_pos hb ha)
  have hrpow :
      Tendsto (fun t : ℝ => (bernoulliLogisticDenominator p u₀ t) ^ (-1 / p.α))
        atTop (𝓝 ((p.b / p.a) ^ (-1 / p.α))) :=
    hden.rpow_const (Or.inl hq_ne)
  simpa [bernoulliLogisticForward, logisticEquilibrium_rpow_inv p ha hb] using hrpow
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem bernoulliLogisticSolution_tendsto_atTop
    (p : CM2Params) {u₀ : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (_hu₀ : 0 < u₀) :
    Tendsto (fun t : ℝ => bernoulliLogisticSolution p u₀ t)
      atTop (𝓝 ((p.a / p.b) ^ (1 / p.α))) := by
  have hbranch :
      (fun t : ℝ => bernoulliLogisticSolution p u₀ t) =ᶠ[atTop]
        (fun t : ℝ => bernoulliLogisticForward p u₀ t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact bernoulliLogisticSolution_of_nonneg p u₀ t ht
  exact (bernoulliLogisticForward_tendsto_atTop p u₀ ha hb).congr' hbranch.symm
end Chemotaxis.Paper2
end
end

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma positiveEquilibrium_fst_pos
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    0 < (positiveEquilibrium p hab).1 := by
  change 0 < (p.a / p.b) ^ (1 / p.α)
  exact Real.rpow_pos_of_pos (div_pos hab.1 hab.2) _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma positiveEquilibrium_snd_pos
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    0 < (positiveEquilibrium p hab).2 := by
  change 0 < p.ν / p.μ * ((p.a / p.b) ^ (1 / p.α)) ^ p.γ
  exact mul_pos (div_pos p.hν p.hμ)
    (Real.rpow_pos_of_pos
      (Real.rpow_pos_of_pos (div_pos hab.1 hab.2) _) _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma positiveEquilibrium_fst_rpow_alpha
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    (positiveEquilibrium p hab).1 ^ p.α = p.a / p.b := by
  change ((p.a / p.b) ^ (1 / p.α)) ^ p.α = p.a / p.b
  rw [← Real.rpow_mul (div_pos hab.1 hab.2).le]
  have hα_ne : p.α ≠ 0 := ne_of_gt p.hα
  field_simp [hα_ne]
  rw [Real.rpow_one]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma positiveEquilibrium_logistic_zero
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    p.a - p.b * (positiveEquilibrium p hab).1 ^ p.α = 0 := by
  rw [positiveEquilibrium_fst_rpow_alpha p hab]
  field_simp [ne_of_gt hab.2]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma positiveEquilibrium_reaction_zero
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    (positiveEquilibrium p hab).1 *
      (p.a - p.b * (positiveEquilibrium p hab).1 ^ p.α) = 0 := by
  rw [positiveEquilibrium_logistic_zero p hab]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma positiveEquilibrium_elliptic_relation
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    p.μ * (positiveEquilibrium p hab).2 =
      p.ν * (positiveEquilibrium p hab).1 ^ p.γ := by
  change p.μ * (p.ν / p.μ * ((p.a / p.b) ^ (1 / p.α)) ^ p.γ) =
    p.ν * ((p.a / p.b) ^ (1 / p.α)) ^ p.γ
  field_simp [ne_of_gt p.hμ]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma PositiveGlobalBoundedSolution.classical
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2GlobalClassicalSolution D p u v :=
  h.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma PositiveGlobalBoundedSolution.bounded
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2Bounded D u :=
  h.2.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma PositiveGlobalBoundedSolution.pos
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v)
    {t : ℝ} {x : D.Point} (ht : 0 < t) (hx : x ∈ D.inside) :
    0 < u t x :=
  h.2.2 t x ht hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma EventuallyLowerBound.delta_pos
    {D : BoundedDomainData} {u : ℝ → D.Point → ℝ} {δ : ℝ}
    (h : EventuallyLowerBound D u δ) :
    0 < δ :=
  h.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma EventuallyLowerBound.eventually
    {D : BoundedDomainData} {u : ℝ → D.Point → ℝ} {δ : ℝ}
    (h : EventuallyLowerBound D u δ) :
    ∀ᶠ t in atTop, δ ≤ D.infValue (u t) :=
  h.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma paperCriticalSensitivitySet_nonempty
    (S : SpectralData) (p : CM2Params) (uStar vStar : ℝ) :
    (paperCriticalSensitivitySet S p uStar vStar).Nonempty := by
  refine ⟨sigmaCriticalChiPaperFormula p uStar vStar (S.eigenvalue 1), ?_⟩
  exact ⟨1, by norm_num, rfl⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma sigma_eq_base_add_chi_coeff
    (p : CM2Params) (uStar vStar lambdaN : ℝ) :
    sigma p uStar vStar lambdaN =
      sigmaBase p lambdaN +
        p.χ₀ * sigmaChemCoefficient p uStar vStar lambdaN := by
  unfold sigma sigmaBase sigmaChemCoefficient
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma sigmaChemCoefficient_pos
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) (hlambda : 0 < lambdaN) :
    0 < sigmaChemCoefficient p uStar vStar lambdaN := by
  unfold sigmaChemCoefficient
  have hden_pos :
      0 < (1 + vStar) ^ p.β * (p.μ + lambdaN) := by
    exact mul_pos
      (Real.rpow_pos_of_pos (by linarith : 0 < 1 + vStar) _)
      (by linarith [p.hμ])
  have hnum_pos :
      0 < p.ν * p.γ * (uStar ^ (p.m + p.γ - 1) * lambdaN) := by
    exact mul_pos (mul_pos p.hν p.hγ)
      (mul_pos (Real.rpow_pos_of_pos huStar _) hlambda)
  exact div_pos hnum_pos hden_pos
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma sigmaCriticalChi_pos
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) (hlambda : 0 < lambdaN) :
    0 < sigmaCriticalChi p uStar vStar lambdaN := by
  unfold sigmaCriticalChi
  have hnum : 0 < lambdaN + p.a * p.α := by
    nlinarith [hlambda, p.ha, p.hα]
  have hden : 0 < sigmaChemCoefficient p uStar vStar lambdaN :=
    sigmaChemCoefficient_pos p huStar hvStar hlambda
  exact div_pos hnum hden
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma sigmaCriticalChi_eq_paperFormula
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) (hlambda : 0 < lambdaN) :
    sigmaCriticalChi p uStar vStar lambdaN =
      sigmaCriticalChiPaperFormula p uStar vStar lambdaN := by
  unfold sigmaCriticalChi sigmaChemCoefficient sigmaCriticalChiPaperFormula
  have hvpos : 0 < 1 + vStar := by linarith
  have hpowv : (1 + vStar) ^ p.β ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hvpos _)
  have hpowu : uStar ^ (p.m + p.γ - 1) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos huStar _)
  have hmulcoeff :
      p.ν * p.γ * uStar ^ (p.m + p.γ - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ne_of_gt p.hν) (ne_of_gt p.hγ)) hpowu
  have hmulden :
      (1 + vStar) ^ p.β * (p.μ + lambdaN) ≠ 0 :=
    mul_ne_zero hpowv (ne_of_gt (by linarith [p.hμ, hlambda]))
  field_simp [hmulcoeff, hmulden, hpowv, hpowu, ne_of_gt hlambda,
    ne_of_gt p.hν, ne_of_gt p.hγ]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma sigmaCriticalChiPaperFormula_pos
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) (hlambda : 0 < lambdaN) :
    0 < sigmaCriticalChiPaperFormula p uStar vStar lambdaN := by
  rw [← sigmaCriticalChi_eq_paperFormula p huStar hvStar hlambda]
  exact sigmaCriticalChi_pos p huStar hvStar hlambda
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma paperCriticalSensitivitySet_bddBelow
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    {uStar vStar : ℝ} (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) :
    BddBelow (paperCriticalSensitivitySet S p uStar vStar) := by
  refine ⟨0, ?_⟩
  rintro χ ⟨n, hn, rfl⟩
  exact (sigmaCriticalChiPaperFormula_pos p huStar hvStar
    (H.eigenvalue_pos_of_ne_zero n hn)).le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma sigma_eq_chi_sub_critical_mul_coeff
    (p : CM2Params) (uStar vStar lambdaN : ℝ)
    (hcoeff :
      sigmaChemCoefficient p uStar vStar lambdaN ≠ 0) :
    sigma p uStar vStar lambdaN =
      (p.χ₀ - sigmaCriticalChi p uStar vStar lambdaN) *
        sigmaChemCoefficient p uStar vStar lambdaN := by
  rw [sigma_eq_base_add_chi_coeff]
  unfold sigmaBase sigmaCriticalChi
  field_simp [hcoeff]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma sigma_neg_of_chi_lt_sigmaCriticalChi
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (hcoeff : 0 < sigmaChemCoefficient p uStar vStar lambdaN)
    (hχ : p.χ₀ < sigmaCriticalChi p uStar vStar lambdaN) :
    sigma p uStar vStar lambdaN < 0 := by
  rw [sigma_eq_chi_sub_critical_mul_coeff p uStar vStar lambdaN
    (ne_of_gt hcoeff)]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hχ) hcoeff
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma BelowAllLinearCriticalThresholds_of_chi_lt_paperCriticalSensitivity
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    {uStar vStar : ℝ}
    (hχ : p.χ₀ < paperCriticalSensitivity S p uStar vStar)
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) :
    BelowAllLinearCriticalThresholds S p uStar vStar := by
  intro n hn
  have hbdd :
      BddBelow (paperCriticalSensitivitySet S p uStar vStar) :=
    paperCriticalSensitivitySet_bddBelow S p H huStar hvStar
  have hmem :
      sigmaCriticalChiPaperFormula p uStar vStar (S.eigenvalue n) ∈
        paperCriticalSensitivitySet S p uStar vStar :=
    ⟨n, hn, rfl⟩
  have hinf_le :
      paperCriticalSensitivity S p uStar vStar ≤
        sigmaCriticalChiPaperFormula p uStar vStar (S.eigenvalue n) := by
    unfold paperCriticalSensitivity
    exact csInf_le hbdd hmem
  have hχ_mode :
      p.χ₀ <
        sigmaCriticalChiPaperFormula p uStar vStar (S.eigenvalue n) :=
    lt_of_lt_of_le hχ hinf_le
  rw [sigmaCriticalChi_eq_paperFormula p huStar hvStar
    (H.eigenvalue_pos_of_ne_zero n hn)]
  exact hχ_mode
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma LinearlyStable_of_chi_lt_sigmaCriticalChi
    (S : SpectralData) (p : CM2Params) {uStar vStar : ℝ}
    (H : HasNeumannSpectrum S)
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar)
    (hχ :
      ∀ n : ℕ, n ≠ 0 →
        p.χ₀ < sigmaCriticalChi p uStar vStar (S.eigenvalue n)) :
    LinearlyStable S p uStar vStar := by
  intro n hn
  have hcoeff :
      0 < sigmaChemCoefficient p uStar vStar (S.eigenvalue n) :=
    sigmaChemCoefficient_pos p huStar hvStar
      (H.eigenvalue_pos_of_ne_zero n hn)
  exact sigma_neg_of_chi_lt_sigmaCriticalChi p hcoeff (hχ n hn)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma positiveEquilibrium_linearlyStable_of_chi_lt_sigmaCriticalChi_neumann
    (S : SpectralData) (p : CM2Params)
    (H : HasNeumannSpectrum S) (ha : 0 < p.a) (hb : 0 < p.b)
    (hχ :
      ∀ n : ℕ, n ≠ 0 →
        p.χ₀ <
          sigmaCriticalChi p
            (positiveEquilibrium p ⟨ha, hb⟩).1
            (positiveEquilibrium p ⟨ha, hb⟩).2
            (S.eigenvalue n)) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    LinearlyStable S p eq.1 eq.2 := by
  dsimp
  exact LinearlyStable_of_chi_lt_sigmaCriticalChi S p H
    (positiveEquilibrium_fst_pos p ⟨ha, hb⟩)
    (positiveEquilibrium_snd_pos p ⟨ha, hb⟩).le
    hχ
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma positiveEquilibrium_linearlyStable_of_belowAll_neumann
    (S : SpectralData) (p : CM2Params)
    (H : HasNeumannSpectrum S) (ha : 0 < p.a) (hb : 0 < p.b)
    (hχ :
      BelowAllLinearCriticalThresholds S p
        (positiveEquilibrium p ⟨ha, hb⟩).1
        (positiveEquilibrium p ⟨ha, hb⟩).2) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    LinearlyStable S p eq.1 eq.2 := by
  exact positiveEquilibrium_linearlyStable_of_chi_lt_sigmaCriticalChi_neumann
    S p H ha hb hχ
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma positiveEquilibrium_belowAllLinearCriticalThresholds_of_chi_lt_paperCriticalSensitivity
    (S : SpectralData) (p : CM2Params)
    (H : HasNeumannSpectrum S) (ha : 0 < p.a) (hb : 0 < p.b)
    (hχ :
      p.χ₀ <
        paperCriticalSensitivity S p
          (positiveEquilibrium p ⟨ha, hb⟩).1
          (positiveEquilibrium p ⟨ha, hb⟩).2) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    BelowAllLinearCriticalThresholds S p eq.1 eq.2 := by
  dsimp
  exact BelowAllLinearCriticalThresholds_of_chi_lt_paperCriticalSensitivity
    S p H hχ
    (positiveEquilibrium_fst_pos p ⟨ha, hb⟩)
    (positiveEquilibrium_snd_pos p ⟨ha, hb⟩).le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma positiveEquilibrium_linearlyStable_of_chi_lt_paperCriticalSensitivity_neumann
    (S : SpectralData) (p : CM2Params)
    (H : HasNeumannSpectrum S) (ha : 0 < p.a) (hb : 0 < p.b)
    (hχ :
      p.χ₀ <
        paperCriticalSensitivity S p
          (positiveEquilibrium p ⟨ha, hb⟩).1
          (positiveEquilibrium p ⟨ha, hb⟩).2) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    LinearlyStable S p eq.1 eq.2 := by
  exact positiveEquilibrium_linearlyStable_of_belowAll_neumann S p H ha hb
    (positiveEquilibrium_belowAllLinearCriticalThresholds_of_chi_lt_paperCriticalSensitivity
      S p H ha hb hχ)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma betaTilde_nonneg (beta : ℝ) :
    0 ≤ betaTilde beta := by
  unfold betaTilde
  exact positivePart_nonneg _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma CAlphaGamma_pos {alpha gamma : ℝ}
    (halpha : 0 < alpha) (_hgamma : 0 < gamma) :
    0 < CAlphaGamma alpha gamma := by
  unfold CAlphaGamma
  by_cases halpha_lt : alpha < 1
  · rw [if_pos halpha_lt]
    exact div_pos
      (sq_pos_of_ne_zero (by linarith : alpha + 1 ≠ 0))
      (by positivity)
  · rw [if_neg halpha_lt]
    by_cases hgamma_le : gamma ≤ 1
    · rw [if_pos hgamma_le]
      norm_num
    · rw [if_neg hgamma_le]
      have hgamma_gt : 1 < gamma := lt_of_not_ge hgamma_le
      exact div_pos
        (sq_pos_of_ne_zero (by linarith : gamma ≠ 0))
        (by linarith)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma vABLowerFormula_pos
    (p : CM2Params) (ha : 0 < p.a) (hb : 0 < p.b)
    (hm : 1 ≤ p.m) :
    0 < vABLowerFormula p := by
  unfold vABLowerFormula
  by_cases hm_eq : p.m = 1
  · rw [if_pos hm_eq]
    exact mul_pos (div_pos p.hν p.hμ)
      (Real.rpow_pos_of_pos (div_pos ha (mul_pos (by norm_num) hb)) _)
  · rw [if_neg hm_eq]
    have hm_gt : 1 < p.m := lt_of_le_of_ne hm (fun h => hm_eq h.symm)
    have hbase : 0 < p.a / (2 * p.b) :=
      div_pos ha (mul_pos (by norm_num) hb)
    have hpow :
        0 <
          (p.a / (2 * p.b)) ^
            max (1 / (p.m - 1)) (1 / p.α) :=
      Real.rpow_pos_of_pos hbase _
    have hmin :
        0 <
          min 1
            ((p.a / (2 * p.b)) ^
              max (1 / (p.m - 1)) (1 / p.α)) :=
      lt_min zero_lt_one hpow
    exact mul_pos (div_pos p.hν p.hμ)
      (Real.rpow_pos_of_pos hmin _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma chiStrong2Formula_le_chiBarFormula
    (p : CM2Params) (uStar : ℝ) :
    chiStrong2Formula p uStar ≤ chiBarFormula p := by
  unfold chiStrong2Formula
  exact min_le_left _ _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma chi_lt_chiBarFormula_of_lt_chiStrong2Formula
    (p : CM2Params) {chi uStar : ℝ}
    (hchi : chi < chiStrong2Formula p uStar) :
    chi < chiBarFormula p :=
  lt_of_lt_of_le hchi (chiStrong2Formula_le_chiBarFormula p uStar)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma theorem_2_1_part2_lowerU_pos
    (p : CM2Params)
    (_ha : 0 < p.a) (hb : 0 < p.b) (_hχ0 : 0 < p.χ₀)
    (_hm : p.m = 1) (hβ : 1 ≤ p.β)
    (hχ : p.χ₀ < p.a / (p.μ * Theta_beta (p.β - 1))) :
    0 <
      ((p.a - p.χ₀ * p.μ * Theta_beta (p.β - 1)) / p.b) ^
        (1 / p.α) := by
  have hTheta : 0 < Theta_beta (p.β - 1) :=
    Theta_beta_pos_of_nonneg (by linarith)
  have hden : 0 < p.μ * Theta_beta (p.β - 1) :=
    mul_pos p.hμ hTheta
  have hχmul : p.χ₀ * (p.μ * Theta_beta (p.β - 1)) < p.a := by
    rw [lt_div_iff₀ hden] at hχ
    simpa [mul_comm, mul_left_comm, mul_assoc] using hχ
  have hbase :
      0 < (p.a - p.χ₀ * p.μ * Theta_beta (p.β - 1)) / p.b := by
    apply div_pos
    · nlinarith
    · exact hb
  exact Real.rpow_pos_of_pos hbase _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
lemma theorem_2_1_part3_lowerU_pos
    (p : CM2Params)
    (ha : 0 < p.a) (hb : 0 < p.b) (hχ0 : 0 < p.χ₀)
    (_hm : 1 < p.m) (hβ : 1 ≤ p.β) :
    0 <
      min 1 (p.a / (p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1))) ^
        max (1 / (p.m - 1)) (1 / p.α) := by
  have hTheta : 0 < Theta_beta (p.β - 1) :=
    Theta_beta_pos_of_nonneg (by linarith)
  have hden : 0 < p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1) := by
    have hterm : 0 < p.χ₀ * p.μ * Theta_beta (p.β - 1) := by
      exact mul_pos (mul_pos hχ0 p.hμ) hTheta
    linarith
  have hratio : 0 < p.a / (p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1)) :=
    div_pos ha hden
  have hbase :
      0 < min 1 (p.a / (p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1))) :=
    lt_min zero_lt_one hratio
  exact Real.rpow_pos_of_pos hbase _
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Set Filter Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Positivity of the spatial minimum at an interior time.** -/
theorem sliceMin_pos_of_solution
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    0 < sInf (intervalDomainLift (u t) '' Set.Icc (0:ℝ) 1) := by
  -- The lifted slice is continuous on `[0,1]`.
  have hslice_cont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0:ℝ) 1) := by
    obtain ⟨_, _, _, _, h7, _, _⟩ := hsol.regularity
    exact (h7 t ⟨ht0, htT⟩).1.1.continuousOn
  -- The image is compact and nonempty; its inf is attained.
  have himg : IsCompact (intervalDomainLift (u t) '' Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice_cont
  have hne : (intervalDomainLift (u t) '' Set.Icc (0:ℝ) 1).Nonempty :=
    ⟨intervalDomainLift (u t) 0,
      Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x0, hx0_mem, hx0_eq⟩ := himg.sInf_mem hne
  rw [← hx0_eq]
  -- The attained value is a positive interior value.
  rw [intervalDomainLift, dif_pos hx0_mem]
  exact hsol.u_pos_prime ht0 htT
end Chemotaxis.MinPersistenceAtoms
end
end

section
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The positive logistic equilibrium is a constant PDE equilibrium. -/
theorem paper3ConstantEquilibrium_positive
    (p : CM2Params) (ha : 0 < p.a) (hb : 0 < p.b) :
    Paper3ConstantEquilibrium p
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2 := by
  exact
    { u_pos := positiveEquilibrium_fst_pos p ⟨ha, hb⟩
      v_nonneg := (positiveEquilibrium_snd_pos p ⟨ha, hb⟩).le
      reaction_eq_zero := positiveEquilibrium_reaction_zero p ⟨ha, hb⟩
      elliptic_relation := positiveEquilibrium_elliptic_relation p ⟨ha, hb⟩ }
end
end Chemotaxis.Paper3
end

section
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms (contDiffOn_two_hasDerivAt_pair)
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem lift_eq_interior_from_ce62e3b82b (f : intervalDomainPoint → ℝ)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLift f y = f ⟨y, Set.Ioo_subset_Icc_self hy⟩ := by
  rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hy)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomain_classical_v_lower_of_u_lower_at_time
    {p : CM2Params} {T t deltaU : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hdelta : 0 < deltaU)
    (hu : ∀ x : intervalDomainPoint, deltaU ≤ u t x) :
    ∀ x : intervalDomainPoint, p.ν / p.μ * deltaU ^ p.γ ≤ v t x := by
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have hclosed := hreg.2.2.2.2.1 t ht
  obtain ⟨_hu_closed, hv_closed⟩ := hclosed
  obtain ⟨hv_c2, _hv_deriv0, _hv_deriv1⟩ := hv_closed
  have hneu := hreg.2.2.2.1 t ht
  obtain ⟨_hneu_u, hneu_v⟩ := hneu
  obtain ⟨hNeu0, hNeu1⟩ := hneu_v
  have hv_cont : ContinuousOn (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) :=
    hv_c2.continuousOn
  have hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (deriv (intervalDomainLift (v t))) y := by
    intro y hy
    exact
      ((contDiffOn_two_hasDerivAt_pair isOpen_Ioo
        (hv_c2.mono Set.Ioo_subset_Icc_self) hy).2).differentiableAt
  have hPDE_v : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (intervalDomainLift (v t))) y
        = p.μ * intervalDomainLift (v t) y
          - p.ν * (intervalDomainLift (u t) y) ^ p.γ := by
    intro y hy
    have hxy : (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint)
        ∈ intervalDomain.inside := hy
    have hpv := hsol.pde_v ht.1 ht.2 hxy
    rw [_root_.Chemotaxis.Paper3.lift_eq_interior_from_ce62e3b82b (v t) hy, _root_.Chemotaxis.Paper3.lift_eq_interior_from_ce62e3b82b (u t) hy]
    have hlap : intervalDomain.laplacian (v t)
        (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint)
        = deriv (deriv (intervalDomainLift (v t))) y := rfl
    rw [hlap] at hpv
    linarith [hpv]
  have hSrc : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      p.ν * deltaU ^ p.γ ≤ p.ν * (intervalDomainLift (u t) y) ^ p.γ := by
    intro y hy
    have hyu : deltaU ≤ intervalDomainLift (u t) y := by
      rw [_root_.Chemotaxis.Paper3.lift_eq_interior_from_ce62e3b82b (u t) hy]
      exact hu ⟨y, Set.Ioo_subset_Icc_self hy⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hdelta.le hyu p.hγ.le) p.hν.le
  have hlower := interval_elliptic_lower_bound_of_source_ge
    (V := intervalDomainLift (v t))
    (Src := fun y => p.ν * (intervalDomainLift (u t) y) ^ p.γ)
    (mu := p.μ) (c0 := p.ν * deltaU ^ p.γ)
    p.hμ hv_cont hd2 hPDE_v hSrc hNeu0 hNeu1
  intro x
  have hx := hlower x.1 x.2
  have hconst :
      (p.ν * deltaU ^ p.γ) / p.μ
        = p.ν / p.μ * deltaU ^ p.γ := by
    ring
  rw [hconst] at hx
  have hsimpa := hx
  simp only [intervalDomainLift, Subtype.coe_prop, ↓reduceDIte, ge_iff_le] at hsimpa ⊢; exact hsimpa
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomain_eventually_v_lower_of_eventually_u_lower
    {p : CM2Params} {deltaU : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hdelta : 0 < deltaU)
    (hu : ∀ᶠ t in atTop, ∀ x : intervalDomainPoint, deltaU ≤ u t x) :
    ∀ᶠ t in atTop,
      ∀ x : intervalDomainPoint, p.ν / p.μ * deltaU ^ p.γ ≤ v t x := by
  filter_upwards [hu, eventually_gt_atTop (0 : ℝ)] with t hUt ht0
  have hclass : IsPaper2ClassicalSolution intervalDomain p (t + 1) u v :=
    hsol.1 (t + 1) (by linarith)
  have ht : t ∈ Set.Ioo (0 : ℝ) (t + 1) := ⟨ht0, by linarith⟩
  exact intervalDomain_classical_v_lower_of_u_lower_at_time
    hclass ht hdelta hUt
end
end Chemotaxis.Paper3
end

section
open Filter Topology
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- On the concrete unit interval, an eventual pointwise lower bound implies
the abstract `EventuallyLowerBound` statement because `infValue` is the
greatest lower bound of the range. -/
theorem intervalDomain_eventuallyLowerBound_of_eventually_pointwise_lower
    {u : ℝ → Chemotaxis.IntervalDomain.intervalDomain.Point → ℝ} {delta : ℝ}
    (hdelta : 0 < delta)
    (hpoint :
      ∀ᶠ t in atTop,
        ∀ x : Chemotaxis.IntervalDomain.intervalDomain.Point, delta ≤ u t x) :
    EventuallyLowerBound Chemotaxis.IntervalDomain.intervalDomain u delta := by
  refine ⟨hdelta, ?_⟩
  filter_upwards [hpoint] with t ht
  change delta ≤ sInf (Set.range (u t))
  refine le_csInf ?_ ?_
  · let x0 : Chemotaxis.IntervalDomain.intervalDomain.Point :=
      ⟨0, by
        exact ⟨le_rfl, by norm_num⟩⟩
    exact ⟨u t x0, ⟨x0, rfl⟩⟩
  · intro y hy
    rcases hy with ⟨x, rfl⟩
    exact ht x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Conversely, on intervalDomain the abstract `EventuallyLowerBound` gives a
pointwise eventual lower bound.  No separate `BddBelow` input is needed here:
for real-valued functions, an unbounded-below range has `sInf = 0`, which is
incompatible with the positive lower-envelope bound carried by
`EventuallyLowerBound`. -/
theorem intervalDomain_eventually_pointwise_lower_of_eventuallyLowerBound
    {u : ℝ → Chemotaxis.IntervalDomain.intervalDomain.Point → ℝ} {delta : ℝ}
    (hlower :
      EventuallyLowerBound Chemotaxis.IntervalDomain.intervalDomain u delta) :
    ∀ᶠ t in atTop,
      ∀ x : Chemotaxis.IntervalDomain.intervalDomain.Point, delta ≤ u t x := by
  filter_upwards [hlower.eventually] with t ht_lower x
  change delta ≤ sInf (Set.range (u t)) at ht_lower
  have ht_bdd : BddBelow (Set.range (u t)) := by
    by_contra hnot
    have hInf : sInf (Set.range (u t)) = 0 :=
      Real.sInf_of_not_bddBelow hnot
    have hdelta_nonpos : delta ≤ 0 := by
      simpa [hInf] using ht_lower
    exact (not_lt_of_ge hdelta_nonpos hlower.delta_pos)
  exact le_trans ht_lower
    (csInf_le ht_bdd ⟨x, rfl⟩)
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Set
open Chemotaxis.IntervalDomain
open scoped Interval
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The entropy-density derivative is nonnegative to the right of `u*`. -/
theorem chemotaxisEntropyIntegrand_nonneg_of_ge
    {m uStar s : ℝ} (hm : (1 / 2 : ℝ) ≤ m)
    (huStar : 0 < uStar) (hs : 0 < s) (huStar_le : uStar ≤ s) :
    0 ≤ chemotaxisEntropyIntegrand m uStar s := by
  have hq : 0 ≤ 2 * m - 1 := by linarith
  have hratio : uStar / s ≤ 1 := by
    rw [div_le_iff₀ hs]
    simpa using huStar_le
  have hratio_nonneg : 0 ≤ uStar / s := div_nonneg huStar.le hs.le
  have hpow : (uStar / s) ^ (2 * m - 1) ≤ (1 : ℝ) := by
    simpa using Real.rpow_le_rpow hratio_nonneg hratio hq
  unfold chemotaxisEntropyIntegrand
  exact sub_nonneg.mpr hpow
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The entropy-density derivative is nonpositive to the left of `u*`. -/
theorem chemotaxisEntropyIntegrand_nonpos_of_le
    {m uStar s : ℝ} (hm : (1 / 2 : ℝ) ≤ m)
    (_huStar : 0 < uStar) (hs : 0 < s) (hs_le : s ≤ uStar) :
    chemotaxisEntropyIntegrand m uStar s ≤ 0 := by
  have hq : 0 ≤ 2 * m - 1 := by linarith
  have hratio : 1 ≤ uStar / s := by
    rw [le_div_iff₀ hs]
    simpa using hs_le
  have hpow : (1 : ℝ) ≤ (uStar / s) ^ (2 * m - 1) := by
    simpa using Real.rpow_le_rpow zero_le_one hratio hq
  unfold chemotaxisEntropyIntegrand
  exact sub_nonpos.mpr hpow
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The scalar entropy density is nonnegative on the positive axis when
`2m-1 ≥ 0`.  This is the one-dimensional Lyapunov positivity statement. -/
theorem chemotaxisEntropyDensity_nonneg
    {m uStar s : ℝ} (hm : (1 / 2 : ℝ) ≤ m)
    (huStar : 0 < uStar) (hs : 0 < s) :
    0 ≤ chemotaxisEntropyDensity m uStar s := by
  by_cases hright : uStar ≤ s
  · unfold chemotaxisEntropyDensity
    exact intervalIntegral.integral_nonneg hright
      (fun tau ht =>
        chemotaxisEntropyIntegrand_nonneg_of_ge hm huStar
          (lt_of_lt_of_le huStar ht.1) ht.1)
  · have hleft : s ≤ uStar := le_of_not_ge hright
    unfold chemotaxisEntropyDensity
    rw [intervalIntegral.integral_symm]
    rw [neg_nonneg]
    rw [← neg_nonneg]
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hleft
      (fun tau ht =>
        neg_nonneg.mpr
          (chemotaxisEntropyIntegrand_nonpos_of_le hm huStar
            (lt_of_lt_of_le hs ht.1) ht.2))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The concrete unit-interval integral only needs nonnegativity on the
interior; endpoint values are ignored by Lebesgue integration. -/
theorem intervalDomain_integral_nonneg_of_inside_nonneg
    (f : intervalDomain.Point → ℝ)
    (hf : ∀ x : intervalDomain.Point, x ∈ intervalDomain.inside → 0 ≤ f x) :
    0 ≤ intervalDomain.integral f := by
  change 0 ≤ intervalDomainIntegral f
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_nonneg_of_ae_restrict
    (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume) (by norm_num) ?_
  rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)]
  exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr <|
    Eventually.of_forall fun x hx => by
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
      unfold intervalDomainLift
      simpa [hxIcc] using hf ⟨x, hxIcc⟩ hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Concrete interval-domain entropy-functional nonnegativity from positivity
only on the interior.  Endpoint values are irrelevant to the interval integral. -/
theorem intervalDomain_chemotaxisEntropyFunctional_nonneg_of_inside_pos
    {m uStar : ℝ} {u : ℝ → intervalDomain.Point → ℝ} {t : ℝ}
    (hm : (1 / 2 : ℝ) ≤ m) (huStar : 0 < uStar)
    (hu_pos : ∀ x, x ∈ intervalDomain.inside → 0 < u t x) :
    0 ≤ chemotaxisEntropyFunctional intervalDomain m uStar u t := by
  exact intervalDomain_integral_nonneg_of_inside_nonneg _
    (fun x hx => chemotaxisEntropyDensity_nonneg hm huStar (hu_pos x hx))
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2 (chiBeta)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The common positive prefactor `A = (1+v*)^β / (νγ u*^{m+γ−1})`. -/
 lemma paperPrefactor_pos
    (p : CM2Params) {uStar vStar : ℝ} (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) :
    0 < (1 + vStar) ^ p.β / (p.ν * p.γ * uStar ^ (p.m + p.γ - 1)) :=
  div_pos
    (Real.rpow_pos_of_pos (by linarith : 0 < 1 + vStar) _)
    (mul_pos (mul_pos p.hν p.hγ) (Real.rpow_pos_of_pos huStar _))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Spectrum-free U-shape floor for the per-mode threshold.**  For every
`λ > 0`, `h(λ) = (λ+aα)(μ+λ)/λ ≥ 4√(aαμ)`.  The minimum of `h` is
`(√(aα)+√μ)²`, attained at `λ = √(aαμ)`; AM–GM then gives `≥ 4√(aαμ)`.
This is the spectrum-independent estimate behind Paper3 Lemma A.7/A.8. -/
theorem sigmaCriticalChiPaperFormula_ge_four_sqrt
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) (hlam : 0 < lambdaN) :
    ((1 + vStar) ^ p.β / (p.ν * p.γ * uStar ^ (p.m + p.γ - 1))) *
        (4 * Real.sqrt (p.a * p.α * p.μ)) ≤
      sigmaCriticalChiPaperFormula p uStar vStar lambdaN := by
  unfold sigmaCriticalChiPaperFormula
  have hA_pos := paperPrefactor_pos p huStar hvStar
  refine mul_le_mul_of_nonneg_left ?_ hA_pos.le
  -- `4√(aαμ) ≤ (λ+aα)(μ+λ)/λ`.
  rw [le_div_iff₀ hlam]
  -- `4√(aαμ)·λ ≤ (λ+aα)(μ+λ) = λ² + (aα+μ)λ + aαμ`.
  have haα_nonneg : 0 ≤ p.a * p.α := mul_nonneg p.ha p.hα.le
  set s := Real.sqrt (p.a * p.α * p.μ) with hs_def
  have hs : s ^ 2 = p.a * p.α * p.μ :=
    Real.sq_sqrt (mul_nonneg haα_nonneg p.hμ.le)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  -- AM–GM `aα + μ ≥ 2√(aαμ) = 2s`, from `√(aα·μ)=√(aα)·√μ` and `(√(aα)-√μ)²≥0`.
  have hsplit : s = Real.sqrt (p.a * p.α) * Real.sqrt p.μ := by
    rw [hs_def, Real.sqrt_mul haα_nonneg]
  have haα_sq : Real.sqrt (p.a * p.α) ^ 2 = p.a * p.α := Real.sq_sqrt haα_nonneg
  have hμ_sq : Real.sqrt p.μ ^ 2 = p.μ := Real.sq_sqrt p.hμ.le
  have hAMGM : 2 * s ≤ p.a * p.α + p.μ := by
    rw [hsplit]
    nlinarith [sq_nonneg (Real.sqrt (p.a * p.α) - Real.sqrt p.μ), haα_sq, hμ_sq]
  -- `λ²+aαμ ≥ 2sλ` (from `(λ-s)²≥0`) and `(aα+μ)λ ≥ 2sλ` (AM–GM); sum gives it.
  nlinarith [sq_nonneg (lambdaN - s), hs, hs_nonneg, hlam, haα_nonneg, p.hμ,
    mul_le_mul_of_nonneg_right hAMGM hlam.le]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **`χ* ≥ A · 4√(aαμ)`** — the spectrum-free lower bound for the critical
sensitivity.  Holds for any Neumann spectrum (no first-mode/regime hypothesis),
since `4√(aαμ)` lower-bounds every per-mode value. -/
theorem paperCriticalSensitivity_ge_four_sqrt
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    {uStar vStar : ℝ} (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) :
    ((1 + vStar) ^ p.β / (p.ν * p.γ * uStar ^ (p.m + p.γ - 1))) *
        (4 * Real.sqrt (p.a * p.α * p.μ)) ≤
      paperCriticalSensitivity S p uStar vStar := by
  unfold paperCriticalSensitivity
  refine le_csInf (paperCriticalSensitivitySet_nonempty S p uStar vStar) ?_
  rintro χ ⟨n, hn, rfl⟩
  exact sigmaCriticalChiPaperFormula_ge_four_sqrt p huStar hvStar
    (H.eigenvalue_pos_of_ne_zero n hn)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Second spectrum-free floor `h(λ) ≥ aα`.**  Since `(λ + aα) ≥ aα` and
`(μ + λ)/λ ≥ 1`, every per-mode value is `≥ A·aα`.  This is the floor `(A.11)`
the paper uses for the third/fourth strong thresholds. -/
theorem sigmaCriticalChiPaperFormula_ge_aalpha
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) (hlam : 0 < lambdaN) :
    ((1 + vStar) ^ p.β / (p.ν * p.γ * uStar ^ (p.m + p.γ - 1))) * (p.a * p.α) ≤
      sigmaCriticalChiPaperFormula p uStar vStar lambdaN := by
  unfold sigmaCriticalChiPaperFormula
  have hA_pos := paperPrefactor_pos p huStar hvStar
  refine mul_le_mul_of_nonneg_left ?_ hA_pos.le
  rw [le_div_iff₀ hlam]
  nlinarith [mul_nonneg p.ha p.hα.le, p.hμ, hlam,
    mul_nonneg (mul_nonneg p.ha p.hα.le) p.hμ.le]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **`χ* ≥ A·aα`.** -/
theorem paperCriticalSensitivity_ge_scaled_a_mul_alpha
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    {uStar vStar : ℝ} (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) :
    ((1 + vStar) ^ p.β / (p.ν * p.γ * uStar ^ (p.m + p.γ - 1))) * (p.a * p.α) ≤
      paperCriticalSensitivity S p uStar vStar := by
  unfold paperCriticalSensitivity
  refine le_csInf (paperCriticalSensitivitySet_nonempty S p uStar vStar) ?_
  rintro χ ⟨n, hn, rfl⟩
  exact sigmaCriticalChiPaperFormula_ge_aalpha p huStar hvStar
    (H.eigenvalue_pos_of_ne_zero n hn)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Lemma A.7(3).**  `χ**,3 ≤ Φ' = A·aα` under `γ ≥ 1` and `α + 1 ≥ m + γ`.
Here `χ**,3 = a/(ν u*^{m+γ−1}(2 + βv*M0²)) ≤ a/(2ν u*^{m+γ−1})`, and
`A·aα = aα(1+v*)^β/(νγ u*^{m+γ−1})`; the comparison reduces to
`1/(2+βv*M0²) ≤ 1/2 ≤ 1 ≤ (α/γ)(1+v*)^β` (using `α ≥ γ` from `α+1 ≥ m+γ`,
`m ≥ 1`). -/
theorem chiStrong3Formula_le_aalpha
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) (hm : 1 ≤ p.m) (M0 : ℝ)
    (hαmγ : p.m + p.γ ≤ p.α + 1) :
    chiStrong3Formula p M0 (positiveEquilibrium p hab).1 (positiveEquilibrium p hab).2 ≤
      ((1 + (positiveEquilibrium p hab).2) ^ p.β /
          (p.ν * p.γ * (positiveEquilibrium p hab).1 ^ (p.m + p.γ - 1))) *
        (p.a * p.α) := by
  set uStar := (positiveEquilibrium p hab).1 with hu
  set vStar := (positiveEquilibrium p hab).2 with hv
  have huStar : 0 < uStar := positiveEquilibrium_fst_pos p hab
  have hvStar : 0 < vStar := positiveEquilibrium_snd_pos p hab
  have huden_pos : 0 < uStar ^ (p.m + p.γ - 1) := Real.rpow_pos_of_pos huStar _
  have hαγ : p.γ ≤ p.α := by linarith
  -- `2 + βv*M0² ≥ 2 > 0`.
  have hden2 : 2 ≤ 2 + p.β * vStar * M0 ^ 2 :=
    by nlinarith [p.hβ, hvStar.le, sq_nonneg M0, mul_nonneg p.hβ hvStar.le]
  have hden2_pos : 0 < 2 + p.β * vStar * M0 ^ 2 := by linarith
  -- `(1+v*)^β ≥ 1`.
  have hβpow : (1 : ℝ) ≤ (1 + vStar) ^ p.β :=
    Real.one_le_rpow (by linarith) p.hβ
  unfold chiStrong3Formula
  -- factor out the common positive `a/(ν u*^{m+γ−1})`; compare scalar factors.
  have hfactor : ((1 + vStar) ^ p.β / (p.ν * p.γ * uStar ^ (p.m + p.γ - 1))) *
        (p.a * p.α)
      = (p.a / (p.ν * uStar ^ (p.m + p.γ - 1))) *
          (p.α * (1 + vStar) ^ p.β / p.γ) := by
    field_simp
  rw [hfactor]
  refine mul_le_mul_of_nonneg_left ?_
    (div_nonneg hab.1.le (mul_pos p.hν huden_pos).le)
  -- `1/(2+βv*M0²) ≤ 1/2 ≤ 1 ≤ α(1+v*)^β/γ`.
  rw [le_div_iff₀ p.hγ, div_mul_eq_mul_div, div_le_iff₀ hden2_pos]
  nlinarith [hβpow, hden2, hαγ, p.hγ, mul_le_mul hαγ hβpow (by linarith) p.hα.le,
    mul_nonneg p.hγ.le (by linarith : (0:ℝ) ≤ 2 + p.β * vStar * M0 ^ 2 - 2)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **`vABLowerFormula p ≤ v*`** at the positive equilibrium, unconditionally.
Both use base `≤` a power of `a/b`: for `m=1`, `(a/(2b))^{γ/α} ≤ (a/b)^{γ/α}` since
`a/(2b) ≤ a/b`; for `m≠1`, `min(1,(a/(2b))^E)^γ ≤ ((a/b)^{1/α})^γ` by splitting on
whether `(a/b)^{1/α} ≥ 1` (then `min ≤ 1`) or `< 1` (then `a/(2b) < 1`, and
`(a/(2b))^E ≤ (a/(2b))^{1/α} ≤ (a/b)^{1/α}` from `E ≥ 1/α` and base monotonicity). -/
theorem vABLowerFormula_le_positiveEquilibrium_snd
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) (hm : 1 ≤ p.m) :
    vABLowerFormula p ≤ (positiveEquilibrium p hab).2 := by
  have _ := hm
  have hνμ : 0 < p.ν / p.μ := div_pos p.hν p.hμ
  have hab2 : 0 < p.a / (2 * p.b) := div_pos hab.1 (by linarith [hab.2])
  have habp : 0 < p.a / p.b := div_pos hab.1 hab.2
  have hle : p.a / (2 * p.b) ≤ p.a / p.b := by
    apply div_le_div_of_nonneg_left hab.1.le hab.2
    linarith [hab.2]
  -- v* = (ν/μ)·((a/b)^{1/α})^γ, with base `t := (a/b)^{1/α} > 0`.
  change vABLowerFormula p ≤ p.ν / p.μ * ((p.a / p.b) ^ (1 / p.α)) ^ p.γ
  set t := (p.a / p.b) ^ (1 / p.α) with ht_def
  have ht_pos : 0 < t := Real.rpow_pos_of_pos habp _
  unfold vABLowerFormula
  by_cases hm_eq : p.m = 1
  · rw [if_pos hm_eq]
    refine mul_le_mul_of_nonneg_left ?_ hνμ.le
    -- `(a/(2b))^{γ/α} ≤ ((a/b)^{1/α})^γ = (a/b)^{γ/α}`.
    have hrw : (t ^ p.γ) = (p.a / p.b) ^ (p.γ / p.α) := by
      rw [ht_def, ← Real.rpow_mul habp.le]
      congr 1; ring
    rw [hrw]
    exact Real.rpow_le_rpow hab2.le hle (div_nonneg p.hγ.le p.hα.le)
  · rw [if_neg hm_eq]
    refine mul_le_mul_of_nonneg_left ?_ hνμ.le
    set E := max (1 / (p.m - 1)) (1 / p.α) with hE
    have hα_inv_le_E : 1 / p.α ≤ E := le_max_right _ _
    -- `min(1,(a/(2b))^E) ≤ t`, then raise both sides to the power `γ`.
    have hmin_le_t : min 1 ((p.a / (2 * p.b)) ^ E) ≤ t := by
      by_cases ht1 : 1 ≤ t
      · exact (min_le_left _ _).trans ht1
      · have ht1' : t < 1 := lt_of_not_ge ht1
        refine (min_le_right _ _).trans ?_
        -- `t < 1` ⇒ `a/b < 1`.
        have hab_lt_one : p.a / p.b < 1 := by
          by_contra h
          have h : (1 : ℝ) ≤ p.a / p.b := not_lt.mp h
          have : (1 : ℝ) ≤ t :=
            ht_def ▸ Real.one_le_rpow h (div_nonneg zero_le_one p.hα.le)
          linarith
        have hab2_lt_one : p.a / (2 * p.b) < 1 := lt_of_le_of_lt hle hab_lt_one
        -- `(a/(2b))^E ≤ (a/(2b))^{1/α} ≤ (a/b)^{1/α} = t`.
        calc (p.a / (2 * p.b)) ^ E
            ≤ (p.a / (2 * p.b)) ^ (1 / p.α) :=
              Real.rpow_le_rpow_of_exponent_ge hab2 hab2_lt_one.le hα_inv_le_E
          _ ≤ (p.a / p.b) ^ (1 / p.α) :=
              Real.rpow_le_rpow hab2.le hle (div_nonneg zero_le_one p.hα.le)
          _ = t := ht_def.symm
    exact Real.rpow_le_rpow (le_min zero_le_one (Real.rpow_pos_of_pos hab2 _).le)
      hmin_le_t p.hγ.le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Lemma A.7(4).**  `χ**,4 ≤ Φ' = A·aα` under `m ≥ 1` and `α + 1 ≥ m + γ`.
S4's second `min`-argument is `(1+vAB)^β · chiStrong3Formula p M0 u* v*` (note
`ν/μ·u*^γ = v*` at the positive equilibrium); using `(1+vAB)^β ≤ (1+v*)^β`,
`1/(2+βv*M0²) ≤ 1/2`, and `γ ≤ 2α`, the argument is `≤ A·aα`. -/
theorem chiStrong4Formula_le_scaled_a_mul_alpha
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) (hm : 1 ≤ p.m) (M0 : ℝ)
    (hαmγ : p.m + p.γ ≤ p.α + 1) :
    chiStrong4Formula p M0 (positiveEquilibrium p hab).1 ≤
      ((1 + (positiveEquilibrium p hab).2) ^ p.β /
          (p.ν * p.γ * (positiveEquilibrium p hab).1 ^ (p.m + p.γ - 1))) *
        (p.a * p.α) := by
  set uStar := (positiveEquilibrium p hab).1 with hu
  set vStar := (positiveEquilibrium p hab).2 with hv
  have huStar : 0 < uStar := positiveEquilibrium_fst_pos p hab
  have hvStar : 0 < vStar := positiveEquilibrium_snd_pos p hab
  have huden_pos : 0 < uStar ^ (p.m + p.γ - 1) := Real.rpow_pos_of_pos huStar _
  have hαγ : p.γ ≤ p.α := by linarith
  -- `ν/μ·u*^γ = v*`.
  have hw_eq : p.ν / p.μ * uStar ^ p.γ = vStar := by
    rw [hv, hu]
    rfl
  unfold chiStrong4Formula
  rw [hw_eq]
  refine (min_le_right _ _).trans ?_
  -- bound `(1+vAB)^β ≤ (1+v*)^β`.
  have hvAB_pos : 0 < vABLowerFormula p := vABLowerFormula_pos p hab.1 hab.2 hm
  have hvAB_le : vABLowerFormula p ≤ vStar :=
    vABLowerFormula_le_positiveEquilibrium_snd p hab hm
  have hcoeff_le : (1 + vABLowerFormula p) ^ p.β ≤ (1 + vStar) ^ p.β :=
    Real.rpow_le_rpow (by linarith) (by linarith) p.hβ
  have hcoeff_nonneg : 0 ≤ (1 + vABLowerFormula p) ^ p.β :=
    Real.rpow_nonneg (by linarith) _
  have hβpow1 : (1 : ℝ) ≤ (1 + vStar) ^ p.β :=
    Real.one_le_rpow (by linarith) p.hβ
  have hden2 : 2 ≤ 2 + p.β * vStar * M0 ^ 2 := by
    nlinarith [p.hβ, hvStar.le, sq_nonneg M0, mul_nonneg p.hβ hvStar.le]
  have hden2_pos : 0 < 2 + p.β * vStar * M0 ^ 2 := by linarith
  unfold chiStrong3Formula
  -- factor common `a/(ν u*^{m+γ−1})`; compare scalar factors.
  have hfactor : ((1 + vStar) ^ p.β / (p.ν * p.γ * uStar ^ (p.m + p.γ - 1))) *
        (p.a * p.α)
      = (p.a / (p.ν * uStar ^ (p.m + p.γ - 1))) *
          (p.α * (1 + vStar) ^ p.β / p.γ) := by
    field_simp
  rw [hfactor]
  rw [show (1 + vABLowerFormula p) ^ p.β *
        (p.a / (p.ν * uStar ^ (p.m + p.γ - 1)) * (1 / (2 + p.β * vStar * M0 ^ 2)))
      = (p.a / (p.ν * uStar ^ (p.m + p.γ - 1))) *
          ((1 + vABLowerFormula p) ^ p.β / (2 + p.β * vStar * M0 ^ 2)) by ring]
  refine mul_le_mul_of_nonneg_left ?_
    (div_nonneg hab.1.le (mul_pos p.hν huden_pos).le)
  -- `(1+vAB)^β/(2+βv*M0²) ≤ (1+v*)^β/2 ≤ α(1+v*)^β/γ`.
  rw [div_le_div_iff₀ hden2_pos p.hγ]
  -- `(1+vAB)^β·γ ≤ α(1+v*)^β·(2+βv*M0²)`.
  have h1 : (1 + vABLowerFormula p) ^ p.β * p.γ ≤ (1 + vStar) ^ p.β * p.γ :=
    mul_le_mul_of_nonneg_right hcoeff_le p.hγ.le
  nlinarith [h1, hcoeff_nonneg, hβpow1, hαγ, hden2, p.hγ, p.hα,
    mul_nonneg (by linarith [hβpow1] : (0:ℝ) ≤ (1 + vStar) ^ p.β) p.hα.le,
    mul_nonneg (by linarith [hβpow1] : (0:ℝ) ≤ (1 + vStar) ^ p.β)
      (by linarith : (0:ℝ) ≤ 2 + p.β * vStar * M0 ^ 2 - 2)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Lemma A.7(1), spectral form.**  `chiStrong1Formula ≤ χ*`, for any Neumann
spectrum, under `α+1 ≥ 2γ` and `m ≥ 1`.  Combines `chiStrong1Formula_le_four_sqrt`
with the spectrum-free floor `paperCriticalSensitivity_ge_four_sqrt`. -/
theorem chiStrong1Formula_le_paperCriticalSensitivity
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    (hab : 0 < p.a ∧ 0 < p.b) (hm : 1 ≤ p.m) (hαγ : 2 * p.γ ≤ p.α + 1) :
    chiStrong1Formula p (positiveEquilibrium p hab).1 (positiveEquilibrium p hab).2 ≤
      paperCriticalSensitivity S p
        (positiveEquilibrium p hab).1 (positiveEquilibrium p hab).2 :=
  (chiStrong1Formula_le_four_sqrt p hab hm hαγ).trans
    (paperCriticalSensitivity_ge_four_sqrt S p H
      (positiveEquilibrium_fst_pos p hab) (positiveEquilibrium_snd_pos p hab).le)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Lemma A.7(3), spectral form.**  `chiStrong3Formula ≤ χ*`, for any Neumann
spectrum, under `m ≥ 1` and `α+1 ≥ m+γ`.  Combines `chiStrong3Formula_le_aalpha` with
the spectrum-free floor `paperCriticalSensitivity_ge_scaled_a_mul_alpha`. -/
theorem chiStrong3Formula_le_paperCriticalSensitivity
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    (hab : 0 < p.a ∧ 0 < p.b) (hm : 1 ≤ p.m) (M0 : ℝ)
    (hαmγ : p.m + p.γ ≤ p.α + 1) :
    chiStrong3Formula p M0 (positiveEquilibrium p hab).1
        (positiveEquilibrium p hab).2 ≤
      paperCriticalSensitivity S p
        (positiveEquilibrium p hab).1 (positiveEquilibrium p hab).2 :=
  (chiStrong3Formula_le_aalpha p hab hm M0 hαmγ).trans
    (paperCriticalSensitivity_ge_scaled_a_mul_alpha S p H
      (positiveEquilibrium_fst_pos p hab) (positiveEquilibrium_snd_pos p hab).le)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Lemma A.7(2), spectral form.**  `chiStrong2Formula ≤ χ*`, for any Neumann
spectrum, under `α+1 ≥ 2γ` and `m ≥ 1`.  Combines `chiStrong2Formula_le_four_sqrt`
(`min_le_right` route) with the spectrum-free floor `paperCriticalSensitivity_ge_four_sqrt`. -/
theorem chiStrong2Formula_le_paperCriticalSensitivity
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    (hab : 0 < p.a ∧ 0 < p.b) (hm : 1 ≤ p.m) (hαγ : 2 * p.γ ≤ p.α + 1) :
    chiStrong2Formula p (positiveEquilibrium p hab).1 ≤
      paperCriticalSensitivity S p
        (positiveEquilibrium p hab).1 (positiveEquilibrium p hab).2 :=
  (chiStrong2Formula_le_four_sqrt p hab hm hαγ).trans
    (paperCriticalSensitivity_ge_four_sqrt S p H
      (positiveEquilibrium_fst_pos p hab) (positiveEquilibrium_snd_pos p hab).le)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Lemma A.7(4), spectral form.**  `chiStrong4Formula ≤ χ*`, for any Neumann
spectrum, under `m ≥ 1` and `α+1 ≥ m+γ`.  Combines `chiStrong4Formula_le_scaled_a_mul_alpha` with
the spectrum-free floor `paperCriticalSensitivity_ge_scaled_a_mul_alpha`. -/
theorem chiStrong4Formula_le_paperCriticalSensitivity
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    (hab : 0 < p.a ∧ 0 < p.b) (hm : 1 ≤ p.m) (M0 : ℝ)
    (hαmγ : p.m + p.γ ≤ p.α + 1) :
    chiStrong4Formula p M0 (positiveEquilibrium p hab).1 ≤
      paperCriticalSensitivity S p
        (positiveEquilibrium p hab).1 (positiveEquilibrium p hab).2 :=
  (chiStrong4Formula_le_scaled_a_mul_alpha p hab hm M0 hαmγ).trans
    (paperCriticalSensitivity_ge_scaled_a_mul_alpha S p H
      (positiveEquilibrium_fst_pos p hab) (positiveEquilibrium_snd_pos p hab).le)
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
@[simp] theorem intervalDomainMSectorialStabilityNorms_c1Distance
    (f g : intervalDomainM.Point → ℝ) :
    intervalDomainMSectorialStabilityNorms.c1Distance f g =
      intervalDomainSectorialC1Distance f g := rfl
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalResolverGradientTransfer
open scoped Topology BigOperators
namespace Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Single-slice pointwise lift bound by the sup-norm.**  For a classical solution
`u` at an interior time `τ`, `|lift (u τ) y| ≤ supNorm (u τ)` for every `y ∈ [0,1]`:
the lift is continuous on the compact `[0,1]`, so its range of absolute values is
`BddAbove` and the `sSup` defining `supNorm` is a genuine upper bound. -/
theorem abs_lift_le_supNorm
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |intervalDomainLift (u τ) y| ≤ intervalDomainSupNorm (u τ) := by
  classical
  have hcont : ContinuousOn (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) :=
    solution_lift_continuousOn_Icc hsol hτ
  have hbdd : BddAbove
      (Set.range (fun x : intervalDomainPoint => |u τ x|)) := by
    have hcompact : IsCompact (Set.Icc (0:ℝ) 1) := isCompact_Icc
    obtain ⟨B, hB⟩ := (hcompact.image_of_continuousOn (hcont.abs)).bddAbove
    refine ⟨B, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hBx := hB ⟨x.1, x.2, rfl⟩
    have hlift : intervalDomainLift (u τ) x.1 = u τ x :=
      intervalDomainLift_coe_apply (u τ) x
    simpa only [hlift] using hBx
  have hle : |u τ ⟨y, hy⟩| ≤ intervalDomainSupNorm (u τ) :=
    le_csSup hbdd ⟨⟨y, hy⟩, rfl⟩
  have hlift : intervalDomainLift (u τ) y = u τ ⟨y, hy⟩ := by
    simp [intervalDomainLift, hy]
  rw [hlift]; exact hle
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.MinPersistenceAtoms
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Current proved critical-point formula for the formal interval-domain
chemotaxis divergence.  The factor is linear in `u(x*)`; it is not the
`u(x*) ^ p.m` factor needed for the requested superlinear `z ^ p.m`
spatial-minimum Dini inequality. -/
theorem intervalDomain_chemDiv_critical_linear_factor
    {p : CM2Params} {u v : intervalDomain.Point → ℝ}
    {x : intervalDomain.Point} {vx vxx : ℝ}
    (hux : HasDerivAt (intervalDomainLift u) 0 x.1)
    (hv : HasDerivAt (intervalDomainLift v) vx x.1)
    (hvxx : HasDerivAt (deriv (intervalDomainLift v)) vxx x.1)
    (hvnn : ∀ y, 0 ≤ intervalDomainLift v y) :
    intervalDomainChemotaxisDiv p u v x =
      intervalDomainLift u x.1 *
        (-p.β * (1 + intervalDomainLift v x.1) ^ (-p.β - 1) * vx ^ 2
          + (1 + intervalDomainLift v x.1) ^ (-p.β) * vxx) :=
  chemDiv_at_critical hux hv hvxx hvnn
end
end Chemotaxis.Paper3
end

section
open Filter Topology Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem liminf_ge_of_eventuallyLowerBound
    {D : BoundedDomainData} {u : ℝ → D.Point → ℝ} {δ : ℝ}
    (hcobdd : IsCoboundedUnder GE.ge atTop (fun t => D.infValue (u t)))
    (h : EventuallyLowerBound D u δ) :
    δ ≤ Filter.liminf (fun t => D.infValue (u t)) atTop :=
  Filter.le_liminf_of_le (hf := hcobdd) (h := h.2)
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem theta_linear_bound {p : CM2Params} {V : ℝ}
    (hβ : 1 ≤ p.β) (hV : 0 ≤ V) :
    V / (1 + V) ^ p.β ≤ Theta_beta (p.β - 1) := by
  have hb_nonneg : 0 ≤ p.β - 1 := by linarith
  rcases lt_or_eq_of_le hb_nonneg with hbpos | hbzero
  · by_cases hV0 : V = 0
    · subst hV0
      simp [Theta_beta_nonneg hb_nonneg]
    · have hVpos : 0 < V := lt_of_le_of_ne hV (Ne.symm hV0)
      have h := Lemma_2_5_normalized_Theta_bound
        (beta := p.β - 1) hbpos (v := V) hVpos
      simpa [show 1 + (p.β - 1) = p.β by ring] using h
  · have hpβ : p.β = 1 := by linarith
    rw [hpβ, show (1 : ℝ) - 1 = 0 by ring, Theta_beta_zero]
    have hpos : 0 < 1 + V := by linarith
    rw [Real.rpow_one, div_le_iff₀ hpos]
    linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomain_actual_linear_minPoint_estimate
    {p : CM2Params} {u v : intervalDomain.Point → ℝ}
    {x : intervalDomain.Point} {vx vxx uxx uT : ℝ}
    (hχ0 : 0 ≤ p.χ₀) (hβ : 1 ≤ p.β)
    (hux : HasDerivAt (intervalDomainLift u) 0 x.1)
    (hv : HasDerivAt (intervalDomainLift v) vx x.1)
    (hvxx : HasDerivAt (deriv (intervalDomainLift v)) vxx x.1)
    (hvnn : ∀ y, 0 ≤ intervalDomainLift v y)
    (hu_nonneg : 0 ≤ intervalDomainLift u x.1) (huxx : 0 ≤ uxx)
    (hpdev : vxx =
      p.μ * intervalDomainLift v x.1 -
        p.ν * (intervalDomainLift u x.1) ^ p.γ)
    (hpdeu : uT =
      uxx - p.χ₀ * intervalDomainChemotaxisDiv p u v x +
        intervalDomainLift u x.1 *
          (p.a - p.b * (intervalDomainLift u x.1) ^ p.α)) :
    actualLinearLogisticRhs p (intervalDomainLift u x.1) ≤ uT := by
  set U := intervalDomainLift u x.1
  set V := intervalDomainLift v x.1
  have htheta := theta_linear_bound (p := p) hβ (by exact hvnn x.1)
  have hcd := intervalDomain_chemDiv_critical_linear_factor
    (p := p) hux hv hvxx hvnn
  have hUγ_nonneg : 0 ≤ U ^ p.γ := Real.rpow_nonneg hu_nonneg _
  have hden_nonneg : 0 ≤ (1 + V) ^ (-p.β) :=
    Real.rpow_nonneg (by linarith [hvnn x.1] : 0 ≤ 1 + V) _
  have hterm_nonpos :
      -p.β * (1 + V) ^ (-p.β - 1) * vx ^ 2 ≤ 0 := by
    have hb : 0 ≤ p.β := le_trans (by norm_num) hβ
    have hp : 0 ≤ (1 + V) ^ (-p.β - 1) :=
      Real.rpow_nonneg (by linarith [hvnn x.1] : 0 ≤ 1 + V) _
    nlinarith [mul_nonneg hb hp, sq_nonneg vx]
  have hsecond :
      (1 + V) ^ (-p.β) * vxx ≤ p.μ * Theta_beta (p.β - 1) := by
    rw [hpdev]
    have hdrop :
        (1 + V) ^ (-p.β) * (p.μ * V - p.ν * U ^ p.γ) ≤
          (1 + V) ^ (-p.β) * (p.μ * V) := by
      have hsub : p.μ * V - p.ν * U ^ p.γ ≤ p.μ * V := by
        have : 0 ≤ p.ν * U ^ p.γ := mul_nonneg p.hν.le hUγ_nonneg
        linarith
      exact mul_le_mul_of_nonneg_left hsub hden_nonneg
    have hpow_eq : (1 + V) ^ (-p.β) * (p.μ * V) =
        p.μ * (V / (1 + V) ^ p.β) := by
      rw [Real.rpow_neg (le_of_lt (by linarith [hvnn x.1] : 0 < 1 + V))]
      ring
    calc (1 + V) ^ (-p.β) * (p.μ * V - p.ν * U ^ p.γ)
        ≤ (1 + V) ^ (-p.β) * (p.μ * V) := hdrop
      _ = p.μ * (V / (1 + V) ^ p.β) := hpow_eq
      _ ≤ p.μ * Theta_beta (p.β - 1) :=
        mul_le_mul_of_nonneg_left htheta p.hμ.le
  have hG : -p.β * (1 + V) ^ (-p.β - 1) * vx ^ 2 +
      (1 + V) ^ (-p.β) * vxx ≤ p.μ * Theta_beta (p.β - 1) := by
    linarith
  have hcd_le : intervalDomainChemotaxisDiv p u v x ≤
      U * (p.μ * Theta_beta (p.β - 1)) := by
    rw [hcd]
    exact mul_le_mul_of_nonneg_left hG hu_nonneg
  have hchem : -p.χ₀ * intervalDomainChemotaxisDiv p u v x ≥
      -p.χ₀ * (U * (p.μ * Theta_beta (p.β - 1))) :=
    mul_le_mul_of_nonpos_left hcd_le (by linarith : -p.χ₀ ≤ 0)
  have hpow : U * (p.b * U ^ p.α) = p.b * U ^ (1 + p.α) := by
    rw [Real.rpow_add_of_nonneg hu_nonneg (by norm_num : 0 ≤ (1 : ℝ)) p.hα.le]
    rw [Real.rpow_one]
    ring
  rw [hpdeu]
  simp only [actualLinearLogisticRhs, actualLinearChemLoss]
  nlinarith [huxx, hchem, hpow]
end
end Chemotaxis.Paper3
end

section
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem intervalDomain_range_eq_lift_image
    (f : intervalDomain.Point → ℝ) :
    Set.range f = intervalDomainLift f '' Set.Icc (0 : ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, x.2, intervalDomainLift_coe_apply f x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, (intervalDomainLift_apply_of_mem f hx).symm⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The `sInf (range (u t))` spatial minimum used by the P3 Dini frontier is
the compact-slice infimum over `[0,1]`. -/
theorem intervalDomainSpatialMin_eq_lift_sInf
    (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) :
    intervalDomainSpatialMin u t =
      sInf (intervalDomainLift (u t) '' Set.Icc (0 : ℝ) 1) := by
  unfold intervalDomainSpatialMin
  rw [intervalDomain_range_eq_lift_image]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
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
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem lift_eq_interior_from_6a3c6036ac (f : intervalDomain.Point → ℝ)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLift f y = f ⟨y, Set.Ioo_subset_Icc_self hy⟩ :=
  intervalDomainLift_apply_of_mem _ (Set.Ioo_subset_Icc_self hy)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Interior spatial argmin slope bound for the actual-linear Paper3 branch. -/
theorem intervalDomain_actualLinear_interior_min_point_of_solution
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ} {x : intervalDomain.Point}
    (hχ0 : 0 ≤ p.χ₀) (hβ : 1 ≤ p.β)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    (hmin : ∀ y, u t x ≤ u t y) :
    actualLinearLogisticRhs p (u t x) ≤
      intervalDomain.timeDeriv u t x := by
  have htmem : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  obtain ⟨hC2, _, _, _, _, _, _⟩ := hsol.regularity
  have hu_c2 : ContDiffOn ℝ 2 (intervalDomainLift (u t))
      (Set.Ioo (0 : ℝ) 1) := (hC2 t htmem).1
  have hv_c2 : ContDiffOn ℝ 2 (intervalDomainLift (v t))
      (Set.Ioo (0 : ℝ) 1) := (hC2 t htmem).2
  have hv_nn : ∀ y, 0 ≤ intervalDomainLift (v t) y := by
    intro y
    unfold intervalDomainLift
    split_ifs with hy
    · exact hsol.v_nonneg ht0 htT
    · exact le_rfl
  have hux := interior_argmin_deriv_zero hmin hint
    ((contDiffOn_two_hasDerivAt_pair isOpen_Ioo hu_c2 hint).1.differentiableAt)
  have hvpair := contDiffOn_two_hasDerivAt_pair isOpen_Ioo hv_c2 hint
  have huxx := interior_argmin_deriv2_nonneg hmin hint hu_c2
  have hux_lift : intervalDomainLift (u t) x.1 = u t x := by
    rw [_root_.Chemotaxis.Paper3.lift_eq_interior_from_6a3c6036ac (u t) hint]
    exact congrArg (u t) (Subtype.ext rfl)
  have hu_nonneg : 0 ≤ intervalDomainLift (u t) x.1 := by
    rw [hux_lift]
    exact (hsol.u_pos_prime ht0 htT (x := x)).le
  have hpdev : deriv (deriv (intervalDomainLift (v t))) x.1 =
      p.μ * intervalDomainLift (v t) x.1 -
        p.ν * (intervalDomainLift (u t) x.1) ^ p.γ := by
    have hpv := hsol.pde_v ht0 htT
      (x := x) (by (have hsimpa := hint;
                    simp only [Set.mem_Ioo, intervalDomain, unitInterval.coe_pos,
                               unitInterval.coe_lt_one] at hsimpa ⊢; exact hsimpa))
    have hlap : intervalDomain.laplacian (v t) x =
        deriv (deriv (intervalDomainLift (v t))) x.1 := rfl
    have hv_lift : intervalDomainLift (v t) x.1 = v t x := by
      rw [_root_.Chemotaxis.Paper3.lift_eq_interior_from_6a3c6036ac (v t) hint]
      exact congrArg (v t) (Subtype.ext rfl)
    rw [hlap, ← hux_lift, ← hv_lift] at hpv
    linarith [hpv]
  have hpdeu : intervalDomain.timeDeriv u t x =
      deriv (deriv (intervalDomainLift (u t))) x.1
        - p.χ₀ * intervalDomainChemotaxisDiv p (u t) (v t) x
        + intervalDomainLift (u t) x.1 *
          (p.a - p.b * (intervalDomainLift (u t) x.1) ^ p.α) := by
    rw [hux_lift]
    exact hsol.pde_u ht0 htT (by (have hsimpa := hint;
                                  simp only [Set.mem_Ioo, intervalDomain, unitInterval.coe_pos,
                                             unitInterval.coe_lt_one] at hsimpa ⊢; exact hsimpa))
  have hmain := intervalDomain_actual_linear_minPoint_estimate
    (p := p) (u := u t) (v := v t) (x := x)
    (vx := deriv (intervalDomainLift (v t)) x.1)
    (vxx := deriv (deriv (intervalDomainLift (v t))) x.1)
    (uxx := deriv (deriv (intervalDomainLift (u t))) x.1)
    (uT := intervalDomain.timeDeriv u t x)
    hχ0 hβ hux hvpair.1 hvpair.2 hv_nn hu_nonneg huxx hpdev hpdeu
  rwa [hux_lift] at hmain
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem theta_linear_bound_public {p : CM2Params} {V : ℝ}
    (hβ : 1 ≤ p.β) (hV : 0 ≤ V) :
    V / (1 + V) ^ p.β ≤ Theta_beta (p.β - 1) := by
  have hb_nonneg : 0 ≤ p.β - 1 := by linarith
  rcases lt_or_eq_of_le hb_nonneg with hbpos | hbzero
  · by_cases hV0 : V = 0
    · subst hV0
      simp [Theta_beta_nonneg hb_nonneg]
    · have hVpos : 0 < V := lt_of_le_of_ne hV (Ne.symm hV0)
      have h := Lemma_2_5_normalized_Theta_bound
        (beta := p.β - 1) hbpos (v := V) hVpos
      simpa [show 1 + (p.β - 1) = p.β by ring] using h
  · have hpβ : p.β = 1 := by linarith
    rw [hpβ, show (1 : ℝ) - 1 = 0 by ring, Theta_beta_zero]
    have hpos : 0 < 1 + V := by linarith
    rw [Real.rpow_one, div_le_iff₀ hpos]
    linarith
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem ActualLinearSpatialMinimumDini.of_Danskin
    {p : CM2Params} {u : ℝ → intervalDomain.Point → ℝ}
    {f ft : ℝ → ℝ → ℝ}
    (H : CompactMinFamily (Set.Icc (0 : ℝ) 1) f (intervalDomainSpatialMin u))
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      UniformRightDerivLowerOnCompact (Set.Icc (0 : ℝ) 1) f ft t)
    (htime : ∀ t ∈ Set.Ioi (0 : ℝ),
      UniformTimeContinuityOnCompact (Set.Icc (0 : ℝ) 1) f t)
    (hnear : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ eps > 0, ∃ rho > 0,
      ∀ x, x ∈ Set.Icc (0 : ℝ) 1 →
        f t x ≤ intervalDomainSpatialMin u t + rho →
          actualLinearLogisticRhs p (intervalDomainSpatialMin u t) - eps ≤ ft t x)
    (hcobdd : ∀ t ∈ Set.Ioi (0 : ℝ),
      IsCoboundedUnder GE.ge (𝓝[>] (0 : ℝ))
        (fun h : ℝ =>
          (intervalDomainSpatialMin u (t + h) - intervalDomainSpatialMin u t) / h))
    (hbdd : ∀ t ∈ Set.Ioi (0 : ℝ),
      IsBoundedUnder GE.ge (𝓝[>] (0 : ℝ))
        (fun h : ℝ =>
          (intervalDomainSpatialMin u (t + h) - intervalDomainSpatialMin u t) / h)) :
    ActualLinearSpatialMinimumDini p u := by
  intro t ht
  exact lowerRightDini_min_ge_of_near_argmin_ft_lower H
    (hderiv t ht) (htime t ht) (hnear t ht) (hcobdd t ht) (hbdd t ht)
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The positive global bounded interval solution package supplies continuity
of the spatial minimum trajectory on every compact positive time window. -/
theorem intervalDomainSpatialMin_continuousOn_of_positiveGlobalBoundedSolution
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {T0 T : ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hT0 : 0 < T0) (hT0T : T0 ≤ T) :
    ContinuousOn (intervalDomainSpatialMin u) (Set.Icc T0 T) := by
  have hTbig : 0 < T + 1 := by linarith
  have hclass := hsol.classical.classical (T := T + 1) hTbig
  have hsub : Set.Icc T0 T ⊆ Set.Ioo (0 : ℝ) (T + 1) := by
    intro s hs
    exact ⟨lt_of_lt_of_le hT0 hs.1, by linarith [hs.2]⟩
  have hsubprod : Set.Icc T0 T ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      Set.Ioo (0 : ℝ) (T + 1) ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.prod_mono hsub (le_refl _)
  obtain ⟨_, _, _, _, _, _, h9⟩ := hclass.regularity
  set F : ℝ → ℝ → ℝ := fun t y => intervalDomainLift (u t) y
  have hF : ContinuousOn (Function.uncurry F)
      (Set.Icc T0 T ×ˢ Set.Icc (0 : ℝ) 1) := by
    simpa [F] using h9.1.mono hsubprod
  have hm : ContinuousOn
      (fun t => sInf (F t '' Set.Icc (0 : ℝ) 1)) (Set.Icc T0 T) :=
    Chemotaxis.MinPersistenceAtoms.sliceMin_continuousOn hF
  refine hm.congr ?_
  intro t _ht
  simpa [F] using intervalDomainSpatialMin_eq_lift_sInf u t
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The spatial minimum is strictly positive at every positive time. -/
theorem intervalDomainSpatialMin_pos_of_positiveGlobalBoundedSolution
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {T0 : ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hT0 : 0 < T0) :
    0 < intervalDomainSpatialMin u T0 := by
  have hTbig : 0 < T0 + 1 := by linarith
  have hclass := hsol.classical.classical (T := T0 + 1) hTbig
  have hpos :=
    Chemotaxis.MinPersistenceAtoms.sliceMin_pos_of_solution
      hclass hT0 (by linarith : T0 < T0 + 1)
  rw [intervalDomainSpatialMin_eq_lift_sInf]
  exact hpos
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.MinPersistenceAtoms
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomain_lift_slice_continuousOn_of_positive
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {s : ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v) (hs : 0 < s) :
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomain_actualLinear_compactMinFamily
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v) :
    CompactMinFamily (Set.Icc (0 : ℝ) 1)
      (intervalDomainActualLinearDanskinF u) (intervalDomainSpatialMin u) := by
  constructor
  · intro s x hx
    by_cases hs : 0 < s
    · have hcont :=
        intervalDomain_lift_slice_continuousOn_of_positive (p := p) (v := v) hsol hs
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
        intervalDomain_lift_slice_continuousOn_of_positive (p := p) (v := v) hsol hs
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

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem add_right_nhdsGT (t : ℝ) :
    Tendsto (fun h : ℝ => t + h) (𝓝[>] (0 : ℝ)) (𝓝[>] t) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have ht : Tendsto (fun _ : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 t) :=
      tendsto_const_nhds
    have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht.add h0
  · filter_upwards [self_mem_nhdsWithin] with h hh
    simpa using hh
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Convert a lower bound on the compact-minimum lower-right Dini derivative
into the right-neighbourhood slope form used by the scalar comparison API. -/
theorem rightLowerDiniGE_of_compactMinLowerRightDini
    {z f : ℝ → ℝ} {I : Set ℝ}
    (hD : ∀ t ∈ I, f (z t) ≤ compactMinLowerRightDini z t)
    (hbdd : ∀ t ∈ I,
      IsBoundedUnder GE.ge (𝓝[>] (0 : ℝ))
        (fun h : ℝ => (z (t + h) - z t) / h)) :
    RightLowerDiniGE z f I := by
  intro t ht r hr
  have hlt : -r < compactMinLowerRightDini z t := by
    have : -r < f (z t) := by linarith
    exact lt_of_lt_of_le this (hD t ht)
  have hev :
      ∀ᶠ h in 𝓝[>] (0 : ℝ),
        -r < (z (t + h) - z t) / h :=
    eventually_lt_of_lt_liminf hlt (hbdd t ht)
  have hfreq :
      ∃ᶠ h in 𝓝[>] (0 : ℝ),
        (t + h - t)⁻¹ * (z t - z (t + h)) < r := by
    have hpos_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h :=
      self_mem_nhdsWithin
    exact (hev.and hpos_ev).frequently.mono (fun h hh => by
      have hpos : 0 < h := hh.2
      have hq : -((z (t + h) - z t) / h) < r := by linarith
      have hden : t + h - t = h := by ring
      rw [hden, inv_mul_eq_div]
      convert hq using 1
      · field_simp [ne_of_gt hpos]
        ring)
  exact (add_right_nhdsGT t).frequently hfreq
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The actual linear interval min-point Dini estimate in the slope-interface
form expected by the scalar logistic comparison layer. -/
theorem ActualLinearSpatialMinimumDini.to_RightLowerDiniGE
    {p : CM2Params} {u : ℝ → intervalDomain.Point → ℝ}
    (hD : ActualLinearSpatialMinimumDini p u)
    (hbdd : ∀ t ∈ Set.Ioi (0 : ℝ),
      IsBoundedUnder GE.ge (𝓝[>] (0 : ℝ))
        (fun h : ℝ =>
          (intervalDomainSpatialMin u (t + h) -
              intervalDomainSpatialMin u t) / h)) :
    RightLowerDiniGE (intervalDomainSpatialMin u)
      (actualLinearLogisticRhs p) (Set.Ioi (0 : ℝ)) :=
  rightLowerDiniGE_of_compactMinLowerRightDini hD hbdd
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Interior critical-point estimate for the paper-faithful `u^m` flux. -/
theorem intervalDomain_generalM_minPoint_estimate
    {p : CM2Params} {u v : intervalDomain.Point → ℝ}
    {x : intervalDomain.Point} {vx vxx uxx uT : ℝ}
    (hχ0 : 0 ≤ p.χ₀) (hβ : 1 ≤ p.β)
    (hux : HasDerivAt (intervalDomainLift u) 0 x.1)
    (hv : HasDerivAt (intervalDomainLift v) vx x.1)
    (hvxx : HasDerivAt (deriv (intervalDomainLift v)) vxx x.1)
    (hvnn : ∀ y, 0 ≤ intervalDomainLift v y)
    (hu_pos : 0 < intervalDomainLift u x.1) (huxx : 0 ≤ uxx)
    (hpdev : vxx =
      p.μ * intervalDomainLift v x.1 -
        p.ν * (intervalDomainLift u x.1) ^ p.γ)
    (hpdeu : uT =
      uxx - p.χ₀ * intervalDomainChemotaxisDivM p u v x +
        intervalDomainLift u x.1 *
          (p.a - p.b * (intervalDomainLift u x.1) ^ p.α)) :
    generalMLogisticRhs p (intervalDomainLift u x.1) ≤ uT := by
  set U : ℝ := intervalDomainLift u x.1
  set V : ℝ := intervalDomainLift v x.1
  have htheta := theta_linear_bound_public (p := p) hβ (hvnn x.1)
  have hcd := chemDivM_at_critical (p := p) hu_pos hux hv hvxx hvnn
  have hUγ_nonneg : 0 ≤ U ^ p.γ := Real.rpow_nonneg hu_pos.le _
  have hden_nonneg : 0 ≤ (1 + V) ^ (-p.β) :=
    Real.rpow_nonneg (by linarith [hvnn x.1] : 0 ≤ 1 + V) _
  have hterm_nonpos :
      -p.β * (1 + V) ^ (-p.β - 1) * vx ^ 2 ≤ 0 := by
    have hb : 0 ≤ p.β := zero_le_one.trans hβ
    have hp : 0 ≤ (1 + V) ^ (-p.β - 1) :=
      Real.rpow_nonneg (by linarith [hvnn x.1] : 0 ≤ 1 + V) _
    nlinarith [mul_nonneg hb hp, sq_nonneg vx]
  have hsecond :
      (1 + V) ^ (-p.β) * vxx ≤
        p.μ * Theta_beta (p.β - 1) := by
    rw [hpdev]
    have hdrop :
        (1 + V) ^ (-p.β) * (p.μ * V - p.ν * U ^ p.γ) ≤
          (1 + V) ^ (-p.β) * (p.μ * V) := by
      have hsub : p.μ * V - p.ν * U ^ p.γ ≤ p.μ * V := by
        have hnonneg : 0 ≤ p.ν * U ^ p.γ :=
          mul_nonneg p.hν.le hUγ_nonneg
        linarith
      exact mul_le_mul_of_nonneg_left hsub hden_nonneg
    have hpow_eq :
        (1 + V) ^ (-p.β) * (p.μ * V) =
          p.μ * (V / (1 + V) ^ p.β) := by
      rw [Real.rpow_neg
        (le_of_lt (by linarith [hvnn x.1] : 0 < 1 + V))]
      ring
    exact hdrop.trans (by
      rw [hpow_eq]
      exact mul_le_mul_of_nonneg_left htheta p.hμ.le)
  have hG :
      -p.β * (1 + V) ^ (-p.β - 1) * vx ^ 2 +
          (1 + V) ^ (-p.β) * vxx ≤
        p.μ * Theta_beta (p.β - 1) := by
    linarith
  have hUm_nonneg : 0 ≤ U ^ p.m := Real.rpow_nonneg hu_pos.le _
  have hcd_le :
      intervalDomainChemotaxisDivM p u v x ≤
        U ^ p.m * (p.μ * Theta_beta (p.β - 1)) := by
    rw [hcd]
    exact mul_le_mul_of_nonneg_left hG hUm_nonneg
  have hchem :
      -p.χ₀ * intervalDomainChemotaxisDivM p u v x ≥
        -p.χ₀ *
          (U ^ p.m * (p.μ * Theta_beta (p.β - 1))) :=
    mul_le_mul_of_nonpos_left hcd_le (by linarith : -p.χ₀ ≤ 0)
  have hpow : U * (p.b * U ^ p.α) = p.b * U ^ (1 + p.α) := by
    rw [Real.rpow_add_of_nonneg hu_pos.le
      (by norm_num : 0 ≤ (1 : ℝ)) p.hα.le]
    rw [Real.rpow_one]
    ring
  rw [hpdeu]
  simp only [generalMLogisticRhs, generalMChemLoss]
  nlinarith [huxx, hchem, hpow]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem lift_eq_interior_from_ccb44912cd (f : intervalDomain.Point → ℝ)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLift f y = f ⟨y, Set.Ioo_subset_Icc_self hy⟩ :=
  intervalDomainLift_apply_of_mem _ (Set.Ioo_subset_Icc_self hy)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Interior spatial-argmin slope bound for a faithful general-`m` classical
solution. -/
theorem intervalDomain_generalM_interior_min_point_of_solution
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ} {x : intervalDomain.Point}
    (hχ0 : 0 ≤ p.χ₀) (hβ : 1 ≤ p.β)
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution
      intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    (hmin : ∀ y, u t x ≤ u t y) :
    generalMLogisticRhs p (u t x) ≤
      intervalDomainM.timeDeriv u t x := by
  open Chemotaxis.MinPersistenceAtoms in
  have htmem : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  obtain ⟨hC2, _, _, _, _, _, _⟩ := hsol.regularity
  have hu_c2 : ContDiffOn ℝ 2 (intervalDomainLift (u t))
      (Set.Ioo (0 : ℝ) 1) := (hC2 t htmem).1
  have hv_c2 : ContDiffOn ℝ 2 (intervalDomainLift (v t))
      (Set.Ioo (0 : ℝ) 1) := (hC2 t htmem).2
  have hv_nn : ∀ y, 0 ≤ intervalDomainLift (v t) y := by
    intro y
    unfold intervalDomainLift
    split_ifs
    · exact hsol.v_nonneg ht0 htT
    · exact le_rfl
  have hux := interior_argmin_deriv_zero hmin hint
    ((contDiffOn_two_hasDerivAt_pair
      isOpen_Ioo hu_c2 hint).1.differentiableAt)
  have hvpair := contDiffOn_two_hasDerivAt_pair isOpen_Ioo hv_c2 hint
  have huxx := interior_argmin_deriv2_nonneg hmin hint hu_c2
  have hux_lift : intervalDomainLift (u t) x.1 = u t x := by
    rw [_root_.Chemotaxis.Paper3.lift_eq_interior_from_ccb44912cd (u t) hint]
    exact congrArg (u t) (Subtype.ext rfl)
  have hu_pos : 0 < intervalDomainLift (u t) x.1 := by
    rw [hux_lift]
    exact hsol.u_pos_prime ht0 htT
  have hpdev : deriv (deriv (intervalDomainLift (v t))) x.1 =
      p.μ * intervalDomainLift (v t) x.1 -
        p.ν * (intervalDomainLift (u t) x.1) ^ p.γ := by
    have hpv := Chemotaxis.Paper2.IsPaper2ClassicalSolution.pde_v
      (D := intervalDomainM) hsol ht0 htT
      (x := x) (by (have hsimpa := hint;
                    simp only [Set.mem_Ioo, intervalDomainM, unitInterval.coe_pos,
                               unitInterval.coe_lt_one] at hsimpa ⊢; exact hsimpa))
    have hlap : intervalDomainM.laplacian (v t) x =
        deriv (deriv (intervalDomainLift (v t))) x.1 := rfl
    have hv_lift : intervalDomainLift (v t) x.1 = v t x := by
      rw [_root_.Chemotaxis.Paper3.lift_eq_interior_from_ccb44912cd (v t) hint]
      exact congrArg (v t) (Subtype.ext rfl)
    rw [hlap, ← hux_lift, ← hv_lift] at hpv
    linarith [hpv]
  have hpdeu : intervalDomainM.timeDeriv u t x =
      deriv (deriv (intervalDomainLift (u t))) x.1 -
        p.χ₀ * intervalDomainChemotaxisDivM p (u t) (v t) x +
          intervalDomainLift (u t) x.1 *
            (p.a - p.b * (intervalDomainLift (u t) x.1) ^ p.α) := by
    rw [hux_lift]
    exact Chemotaxis.Paper2.IsPaper2ClassicalSolution.pde_u
      (D := intervalDomainM) hsol ht0 htT
        (by (have hsimpa := hint;
             simp only [Set.mem_Ioo, intervalDomainM, unitInterval.coe_pos,
                        unitInterval.coe_lt_one] at hsimpa ⊢; exact hsimpa))
  have hmain := intervalDomain_generalM_minPoint_estimate
    (p := p) (u := u t) (v := v t) (x := x)
    (vx := deriv (intervalDomainLift (v t)) x.1)
    (vxx := deriv (deriv (intervalDomainLift (v t))) x.1)
    (uxx := deriv (deriv (intervalDomainLift (u t))) x.1)
    (uT := intervalDomainM.timeDeriv u t x)
    hχ0 hβ hux hvpair.1 hvpair.2 hv_nn hu_pos huxx hpdev hpdeu
  rwa [hux_lift] at hmain
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomain_liminf_v_ge_of_eventually_u_lower
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {δ : ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hδ : 0 < δ)
    (hcv : IsCoboundedUnder GE.ge atTop
      (fun t => intervalDomain.infValue (v t)))
    (hu : ∀ᶠ t in atTop, ∀ x : intervalDomain.Point, δ ≤ u t x) :
    p.ν / p.μ * δ ^ p.γ ≤
      Filter.liminf (fun t => intervalDomain.infValue (v t)) atTop := by
  have hv :
      ∀ᶠ t in atTop,
        ∀ x : intervalDomain.Point, p.ν / p.μ * δ ^ p.γ ≤ v t x :=
    intervalDomain_eventually_v_lower_of_eventually_u_lower hsol hδ hu
  have hVpos : 0 < p.ν / p.μ * δ ^ p.γ :=
    mul_pos (div_pos p.hν p.hμ) (Real.rpow_pos_of_pos hδ _)
  exact liminf_ge_of_eventuallyLowerBound hcv
    (intervalDomain_eventuallyLowerBound_of_eventually_pointwise_lower hVpos hv)
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomain_actualLinear_min_point_slope_bound
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    {x : intervalDomainPoint}
    (hχ0 : 0 ≤ p.χ₀) (hβ : 1 ≤ p.β)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hmin : ∀ y, u t x ≤ u t y) :
    actualLinearLogisticRhs p (intervalDomainLift (u t) x.1) ≤
      intervalDomain.timeDeriv u t x := by
  rcases lt_or_eq_of_le x.2.1 with h0 | h0
  · rcases lt_or_eq_of_le x.2.2 with h1 | h1
    · have hx_lift : intervalDomainLift (u t) x.1 = u t x := by
        unfold intervalDomainLift
        split_ifs with hx
        · exact congrArg (u t) (Subtype.ext rfl)
        · exact False.elim (hx x.2)
      rw [hx_lift]
      exact intervalDomain_actualLinear_interior_min_point_of_solution
        hχ0 hβ hsol ht0 htT ⟨h0, h1⟩ hmin
    · have hx11 : x.1 = 1 := h1
      have hminlift : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
          intervalDomainLift (u t) 1 ≤ intervalDomainLift (u t) y := by
        intro y hy
        have hlift1 : intervalDomainLift (u t) 1 = u t x := by
          rw [intervalDomainLift,
            dif_pos (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_refl _⟩)]
          exact congrArg (u t) (Subtype.ext hx11.symm)
        have hlifty : intervalDomainLift (u t) y =
            u t ⟨y, Set.Ioo_subset_Icc_self hy⟩ := by
          rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hy)]
        rw [hlift1, hlifty]
        exact hmin ⟨y, Set.Ioo_subset_Icc_self hy⟩
      have hb := intervalDomain_actualLinear_boundary_min_point_right
        hχ0 hβ hsol ht0 htT hminlift
      have htd : intervalDomain.timeDeriv u t x =
          deriv (fun r => intervalDomainLift (u r) 1) t := by
        change deriv (fun s => u s x) t =
          deriv (fun r => intervalDomainLift (u r) 1) t
        congr 1; funext r
        rw [intervalDomainLift,
          dif_pos (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_refl _⟩)]
        exact (congrArg (u r) (Subtype.ext hx11.symm)).symm
      rw [hx11, htd]
      exact hb
  · have hx10 : x.1 = 0 := h0.symm
    have hminlift : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        intervalDomainLift (u t) 0 ≤ intervalDomainLift (u t) y := by
      intro y hy
      have hlift0 : intervalDomainLift (u t) 0 = u t x := by
        rw [intervalDomainLift,
          dif_pos (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_refl _, zero_le_one⟩)]
        exact congrArg (u t) (Subtype.ext hx10.symm)
      have hlifty : intervalDomainLift (u t) y =
          u t ⟨y, Set.Ioo_subset_Icc_self hy⟩ := by
        rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hy)]
      rw [hlift0, hlifty]
      exact hmin ⟨y, Set.Ioo_subset_Icc_self hy⟩
    have hb := intervalDomain_actualLinear_boundary_min_point_left
      hχ0 hβ hsol ht0 htT hminlift
    have htd : intervalDomain.timeDeriv u t x =
        deriv (fun r => intervalDomainLift (u r) 0) t := by
      change deriv (fun s => u s x) t =
        deriv (fun r => intervalDomainLift (u r) 0) t
      congr 1; funext r
      rw [intervalDomainLift,
        dif_pos (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_refl _, zero_le_one⟩)]
      exact (congrArg (u r) (Subtype.ext hx10.symm)).symm
    rw [hx10, htd]
    exact hb
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomain_actualLinear_uniformTimeContinuity
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v) :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      UniformTimeContinuityOnCompact (Set.Icc (0 : ℝ) 1)
        (intervalDomainActualLinearDanskinF u) t := by
  intro t ht eps heps
  have htpos : 0 < t := ht
  have hTpos : 0 < t + 1 := by linarith
  have hclass := hsol.classical.classical (T := t + 1) hTpos
  obtain ⟨_, _, _, _, _, _, hField⟩ := hclass.regularity
  set F : ℝ → ℝ → ℝ := fun s x => intervalDomainLift (u s) x
  have hslab : Set.Icc t (t + 1 / 2) ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      Set.Ioo (0 : ℝ) (t + 1) ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨s, x⟩ hsx
    exact ⟨⟨lt_of_lt_of_le htpos hsx.1.1, by linarith [hsx.1.2]⟩, hsx.2⟩
  have hF : ContinuousOn (Function.uncurry F)
      (Set.Icc t (t + 1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
    hField.1.mono hslab
  have huc :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc eps heps with ⟨δ, hδ, hmod⟩
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), ?_⟩
  intro h hh0 hhη x hx
  have hhδ : h < δ := lt_of_lt_of_le hhη (min_le_left _ _)
  have hhhalf : h < 1 / 2 := lt_of_lt_of_le hhη (min_le_right _ _)
  have hp1 : (t + h, x) ∈
      Set.Icc t (t + 1 / 2) ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨⟨by linarith, by linarith⟩, hx⟩
  have hp0 : (t, x) ∈
      Set.Icc t (t + 1 / 2) ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨⟨le_rfl, by linarith⟩, hx⟩
  have hdist : dist (t + h, x) (t, x) < δ := by
    rw [Prod.dist_eq]
    simp only [dist_self]
    rw [max_eq_left dist_nonneg]
    simpa [Real.dist_eq, abs_of_pos hh0] using hhδ
  have hlt := hmod (t + h, x) hp1 (t, x) hp0 hdist
  have hpos_th : 0 < t + h := add_pos htpos hh0
  have hle : |F (t + h) x - F t x| ≤ eps := by
    simpa [Function.uncurry, Real.dist_eq] using le_of_lt hlt
  simpa [F, intervalDomainActualLinearDanskinF, htpos, hpos_th] using hle
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Faithful general-`m` minimum-slope bound at every point of the closed
unit interval. -/
theorem intervalDomain_generalM_min_point_slope_bound
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    {x : intervalDomainPoint}
    (hχ0 : 0 ≤ p.χ₀) (hβ : 1 ≤ p.β)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hmin : ∀ y, u t x ≤ u t y) :
    generalMLogisticRhs p (intervalDomainLift (u t) x.1) ≤
      intervalDomainM.timeDeriv u t x := by
  rcases lt_or_eq_of_le x.2.1 with h0 | h0
  · rcases lt_or_eq_of_le x.2.2 with h1 | h1
    · have hx_lift : intervalDomainLift (u t) x.1 = u t x := by
        unfold intervalDomainLift
        split_ifs with hx
        · exact congrArg (u t) (Subtype.ext rfl)
        · exact False.elim (hx x.2)
      rw [hx_lift]
      exact intervalDomain_generalM_interior_min_point_of_solution
        hχ0 hβ hsol ht0 htT ⟨h0, h1⟩ hmin
    · have hx11 : x.1 = 1 := h1
      have hminlift : ∀ y ∈ Ioo (0 : ℝ) 1,
          intervalDomainLift (u t) 1 ≤ intervalDomainLift (u t) y := by
        intro y hy
        have hlift1 : intervalDomainLift (u t) 1 = u t x := by
          rw [intervalDomainLift,
            dif_pos (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from
              ⟨zero_le_one, le_refl _⟩)]
          exact congrArg (u t) (Subtype.ext hx11.symm)
        have hlifty : intervalDomainLift (u t) y =
            u t ⟨y, Ioo_subset_Icc_self hy⟩ := by
          rw [intervalDomainLift, dif_pos (Ioo_subset_Icc_self hy)]
        rw [hlift1, hlifty]
        exact hmin ⟨y, Ioo_subset_Icc_self hy⟩
      have hb := intervalDomain_generalM_boundary_min_point_right
        hχ0 hβ hsol ht0 htT hminlift
      have htd : intervalDomainM.timeDeriv u t x =
          deriv (fun r => intervalDomainLift (u r) 1) t := by
        change deriv (fun s => u s x) t =
          deriv (fun r => intervalDomainLift (u r) 1) t
        congr 1
        funext r
        rw [intervalDomainLift,
          dif_pos (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from
            ⟨zero_le_one, le_refl _⟩)]
        exact (congrArg (u r) (Subtype.ext hx11.symm)).symm
      rw [hx11, htd]
      exact hb
  · have hx10 : x.1 = 0 := h0.symm
    have hminlift : ∀ y ∈ Ioo (0 : ℝ) 1,
        intervalDomainLift (u t) 0 ≤ intervalDomainLift (u t) y := by
      intro y hy
      have hlift0 : intervalDomainLift (u t) 0 = u t x := by
        rw [intervalDomainLift,
          dif_pos (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from
            ⟨le_refl _, zero_le_one⟩)]
        exact congrArg (u t) (Subtype.ext hx10.symm)
      have hlifty : intervalDomainLift (u t) y =
          u t ⟨y, Ioo_subset_Icc_self hy⟩ := by
        rw [intervalDomainLift, dif_pos (Ioo_subset_Icc_self hy)]
      rw [hlift0, hlifty]
      exact hmin ⟨y, Ioo_subset_Icc_self hy⟩
    have hb := intervalDomain_generalM_boundary_min_point_left
      hχ0 hβ hsol ht0 htT hminlift
    have htd : intervalDomainM.timeDeriv u t x =
        deriv (fun r => intervalDomainLift (u r) 0) t := by
      change deriv (fun s => u s x) t =
        deriv (fun r => intervalDomainLift (u r) 0) t
      congr 1
      funext r
      rw [intervalDomainLift,
        dif_pos (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from
          ⟨le_refl _, zero_le_one⟩)]
      exact (congrArg (u r) (Subtype.ext hx10.symm)).symm
    rw [hx10, htd]
    exact hb
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Strict-subthreshold liminf transfer for the interval `v` component.

If `δ < liminf inf_x u`, then the existing elliptic/parabolic comparison gives
`liminf inf_x v ≥ (ν/μ) δ^γ`.  The exact-threshold statement requires a
separate limiting step as `δ ↑ θ`. -/
theorem intervalDomain_liminf_v_ge_of_strict_u_liminf_lower
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {θ δ : ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hδ : 0 < δ)
    (hu_bdd : IsBoundedUnder GE.ge atTop
      (fun t => intervalDomain.infValue (u t)))
    (hv_cobdd : IsCoboundedUnder GE.ge atTop
      (fun t => intervalDomain.infValue (v t)))
    (hθ : θ ≤ liminfInfValue intervalDomain u)
    (hδθ : δ < θ) :
    p.ν / p.μ * δ ^ p.γ ≤ liminfInfValue intervalDomain v := by
  have hδ_liminf : δ < liminfInfValue intervalDomain u :=
    lt_of_lt_of_le hδθ hθ
  have hu_inf :
      ∀ᶠ t in atTop, δ < intervalDomain.infValue (u t) :=
    eventually_lt_of_lt_liminf hδ_liminf hu_bdd
  have hu_point :
      ∀ᶠ t in atTop, ∀ x : intervalDomain.Point, δ ≤ u t x := by
    exact intervalDomain_eventually_pointwise_lower_of_eventuallyLowerBound
      ⟨hδ, hu_inf.mono (fun _ ht => le_of_lt ht)⟩
  simpa [liminfInfValue] using
    intervalDomain_liminf_v_ge_of_eventually_u_lower
      hsol hδ hv_cobdd hu_point
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Exact-threshold liminf transfer for the interval `v` component. -/
theorem intervalDomain_liminf_v_ge_of_u_liminf_lower
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {θ : ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hθpos : 0 < θ)
    (hu_bdd : IsBoundedUnder GE.ge atTop
      (fun t => intervalDomain.infValue (u t)))
    (hv_cobdd : IsCoboundedUnder GE.ge atTop
      (fun t => intervalDomain.infValue (v t)))
    (hθ : θ ≤ liminfInfValue intervalDomain u) :
    p.ν / p.μ * θ ^ p.γ ≤ liminfInfValue intervalDomain v := by
  let φ : ℝ → ℝ := fun y => p.ν / p.μ * y ^ p.γ
  have hcont : ContinuousAt φ θ := by
    dsimp [φ]
    exact (continuousAt_id.rpow_const (Or.inl (ne_of_gt hθpos))).const_mul _
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  have hnear_event :
      ∀ᶠ y in 𝓝 θ, |φ y - φ θ| < ε :=
    hcont.eventually (Metric.ball_mem_nhds (φ θ) hε)
  rw [Metric.eventually_nhds_iff] at hnear_event
  rcases hnear_event with ⟨η, hηpos, hη⟩
  set d : ℝ := min (θ / 2) (η / 2) with hd_def
  have hdpos : 0 < d := by
    simp [hd_def, hθpos, hηpos]
  set δ : ℝ := θ - d with hδ_def
  have hδpos : 0 < δ := by
    have hd_le : d ≤ θ / 2 := by simp [hd_def]
    linarith
  have hδθ : δ < θ := by
    simp [hδ_def, hdpos]
  have hdist : dist δ θ < η := by
    rw [Real.dist_eq]
    have hd_le : d ≤ η / 2 := by simp [hd_def]
    have habs : |δ - θ| = d := by
      rw [hδ_def]
      simp [abs_of_nonneg hdpos.le]
    rw [habs]
    linarith
  have hclose : |φ δ - φ θ| < ε := hη (y := δ) hdist
  have hstrict :=
    intervalDomain_liminf_v_ge_of_strict_u_liminf_lower
      (p := p) (u := u) (v := v) (θ := θ) (δ := δ)
      hsol hδpos hu_bdd hv_cobdd hθ hδθ
  have hφ_le : φ θ ≤ φ δ + ε := by
    have := (abs_lt.mp hclose).1
    linarith
  dsimp [φ] at hstrict hφ_le ⊢
  linarith
end
end Chemotaxis.Paper3
end

section
open Filter Topology
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Strict logistic subsolutions stay below a scalar trajectory whose right
lower Dini derivative dominates the larger logistic vector field. -/
theorem strict_logistic_subsolution_le_of_RightLowerDiniGE
    {q qη : CM2Params} {z : ℝ → ℝ} {η y0 T0 T : ℝ}
    (hqηa : 0 < qη.a) (hqηb : 0 < qη.b)
    (hη : 0 < η) (hqηa_eq : qη.a = q.a - η)
    (hqηb_eq : qη.b = q.b) (hqηα_eq : qη.α = q.α)
    (hcont : ContinuousOn z (Set.Icc T0 T))
    (hD : RightLowerDiniGE z
      (fun y => q.a * y - q.b * y ^ (1 + q.α)) (Set.Ioi 0))
    (hT0 : 0 < T0) (hy0 : 0 < y0) (hinit : y0 ≤ z T0) :
    ∀ t ∈ Set.Icc T0 T,
      bernoulliLogisticSolution qη y0 (t - T0) ≤ z t := by
  let Y : ℝ → ℝ := fun t =>
    bernoulliLogisticSolution qη y0 (t - T0)
  let F : ℝ → ℝ := fun y => q.a * y - q.b * y ^ (1 + q.α)
  have hYpos : ∀ t, 0 < Y t := by
    intro t
    exact bernoulliLogisticSolution_pos qη hqηa hqηb hy0
  have hYderiv : ∀ x,
      HasDerivAt (fun t => -Y t)
        (-(bernoulliLogisticSolutionDerivative qη y0 (x - T0))) x := by
    intro x
    have hbase :=
      bernoulliLogisticSolution_hasDerivAt qη hqηa hqηb hy0
        (t := x - T0)
    have hshift : HasDerivAt (fun t : ℝ => t - T0) 1 x :=
      (hasDerivAt_id x).sub_const T0
    have hsimpa := (hbase.comp x hshift).neg
    simp only [mul_one, Y] at hsimpa ⊢; exact hsimpa
  have hfa : -z T0 ≤ -Y T0 := by
    have hY0 : Y T0 = y0 := by
      have hzero : T0 - T0 = 0 := by ring
      change bernoulliLogisticSolution qη y0 (T0 - T0) = y0
      rw [hzero, bernoulliLogisticSolution_of_nonneg qη y0 0 le_rfl]
      exact bernoulliLogisticForward_zero qη hy0
    linarith
  have hf' :
      ∀ x ∈ Set.Ico T0 T, ∀ r, -F (z x) < r →
        ∃ᶠ s in 𝓝[>] x, slope (fun t => -z t) x s < r := by
    intro x hx r hr
    have hxpos : x ∈ Set.Ioi (0 : ℝ) :=
      lt_of_lt_of_le hT0 hx.1
    have hd := hD x hxpos r (by simpa [F] using hr)
    exact hd.mono (fun s hs => by
      simpa [slope_def_field, div_eq_inv_mul, sub_eq_add_neg,
        add_comm, add_left_comm, add_assoc, mul_comm] using hs)
  have hbound :
      ∀ x ∈ Set.Ico T0 T, (fun t => -z t) x = -Y x →
        -F (z x) <
          -(bernoulliLogisticSolutionDerivative qη y0 (x - T0)) := by
    intro x hx heq
    have hxnonneg : 0 ≤ x - T0 := by linarith [hx.1]
    have hderiv_eq :
        bernoulliLogisticSolutionDerivative qη y0 (x - T0) =
          Y x * (qη.a - qη.b * (Y x) ^ qη.α) := by
      simp [Y, bernoulliLogisticSolutionDerivative, hxnonneg,
        bernoulliLogisticSolution_of_nonneg]
    have hzy : z x = Y x := by linarith
    have hpow : Y x * (q.b * (Y x) ^ q.α) =
        q.b * (Y x) ^ (1 + q.α) := by
      rw [Real.rpow_add (hYpos x) 1 q.α, Real.rpow_one]
      ring
    simp only [F]
    rw [hzy, hderiv_eq, hqηa_eq, hqηb_eq, hqηα_eq, ← hpow]
    have hstrict : 0 < η * Y x := mul_pos hη (hYpos x)
    nlinarith
  have hcmp := image_le_of_liminf_slope_right_lt_deriv_boundary
    (f := fun t => -z t) (f' := fun t => -F (z t))
    (a := T0) (b := T) hcont.neg hf' hfa hYderiv hbound
  intro t ht
  have := hcmp ht
  linarith
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomain_actualLinear_nearArgmin_ft_lower
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hχ0 : 0 ≤ p.χ₀) (hβ : 1 ≤ p.β)
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v) :
    ∀ t ∈ Set.Ioi (0 : ℝ), ∀ eps > 0, ∃ rho > 0,
      ∀ x, x ∈ Set.Icc (0 : ℝ) 1 →
        intervalDomainActualLinearDanskinF u t x ≤
          intervalDomainSpatialMin u t + rho →
          actualLinearLogisticRhs p (intervalDomainSpatialMin u t) - eps ≤
            intervalDomainActualLinearDanskinFt u t x := by
  intro t ht
  have htpos : 0 < t := ht
  have hTpos : 0 < t + 1 := by linarith
  have hclass := hsol.classical.classical (T := t + 1) hTpos
  obtain ⟨_, _, _, _, _, hJDt, _⟩ := hclass.regularity
  set F0 : ℝ → ℝ := fun x => intervalDomainActualLinearDanskinF u t x
  set dF0 : ℝ → ℝ := fun x => intervalDomainActualLinearDanskinFt u t x
  have H := intervalDomain_actualLinear_compactMinFamily (p := p) (v := v) hsol
  have hF0 : ContinuousOn F0 (Set.Icc (0 : ℝ) 1) := by
    have hbase :=
      intervalDomain_lift_slice_continuousOn_of_positive (p := p) (v := v)
        hsol htpos
    simpa [F0, intervalDomainActualLinearDanskinF, htpos] using hbase
  have hdFbase : ContinuousOn
      (fun x => deriv (fun r => intervalDomainLift (u r) x) t)
      (Set.Icc (0 : ℝ) 1) := by
    have hmap : Set.MapsTo (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1)
        (Set.Ioo (0 : ℝ) (t + 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
      fun x hx => ⟨⟨htpos, by linarith⟩, hx⟩
    exact hJDt.1.comp (Continuous.continuousOn (by fun_prop)) hmap
  have hdF0 : ContinuousOn dF0 (Set.Icc (0 : ℝ) 1) := by
    simpa [dF0, intervalDomainActualLinearDanskinFt, htpos] using hdFbase
  refine compact_near_argmin_lower_of_exact isCompact_Icc
    (fun x hx => H.z_le t x hx) hF0 hdF0 ?_
  intro x hx hFx
  let xp : intervalDomain.Point := ⟨x, hx⟩
  have hFx_lift : intervalDomainLift (u t) x = intervalDomainSpatialMin u t := by
    simpa [F0, intervalDomainActualLinearDanskinF, htpos] using hFx
  have hmin : ∀ y : intervalDomain.Point, u t xp ≤ u t y := by
    intro y
    have hzy := H.z_le t y.1 y.2
    have hzyu : intervalDomainSpatialMin u t ≤ u t y := by
      have hsimpa := hzy
      simp only [intervalDomainActualLinearDanskinF, htpos, ↓reduceIte, intervalDomainLift,
                 Set.mem_Icc, y.2.1, y.2.2, and_self, ↓reduceDIte, ge_iff_le] at hsimpa ⊢;
                 exact hsimpa
    have hliftx : intervalDomainLift (u t) x = u t xp :=
      intervalDomainLift_apply_of_mem (u t) hx
    have hux : u t xp = intervalDomainSpatialMin u t := by
      rw [← hliftx]
      exact hFx_lift
    rw [hux]
    exact hzyu
  have hbd := intervalDomain_actualLinear_min_point_slope_bound
    hχ0 hβ hclass htpos (by linarith : t < t + 1) (x := xp) hmin
  have hfun : (fun r => intervalDomainLift (u r) x) =
      fun r => u r xp := by
    funext r
    exact intervalDomainLift_apply_of_mem (u r) hx
  have hleft : actualLinearLogisticRhs p (intervalDomainSpatialMin u t) =
      actualLinearLogisticRhs p (intervalDomainLift (u t) x) := by
    rw [hFx_lift]
  have hsimpa := hbd
  simp only [hleft, intervalDomainActualLinearDanskinFt, htpos, ↓reduceIte, hfun,
             ge_iff_le] at hsimpa ⊢; exact hsimpa
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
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

section
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- A positive global bounded interval solution has an eventually lower-bounded
spatial infimum trajectory.  This is the concrete interval bridge needed by
liminf APIs that require `IsBoundedUnder GE.ge`. -/
theorem intervalDomain_infValue_isBoundedUnder_of_positiveGlobalBoundedSolution
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v) :
    IsBoundedUnder GE.ge atTop
      (fun t => intervalDomain.infValue (u t)) := by
  rcases hsol.bounded with ⟨M, hM⟩
  have hfloor :
      ∀ᶠ t in atTop, -M ≤ intervalDomain.infValue (u t) := by
    filter_upwards [hM, eventually_ge_atTop (1 : ℝ)] with t hMt ht1
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht1
    have hTpos : 0 < t + 1 := by linarith
    have hclass := hsol.classical.classical (T := t + 1) hTpos
    have htmem : t ∈ Set.Ioo (0 : ℝ) (t + 1) := by
      exact ⟨htpos, by linarith⟩
    change -M ≤ sInf (Set.range (u t))
    refine le_csInf ?_ ?_
    · exact ⟨u t ⟨0, by exact ⟨le_rfl, by norm_num⟩⟩,
        ⟨⟨0, by exact ⟨le_rfl, by norm_num⟩⟩, rfl⟩⟩
    · rintro y ⟨x, rfl⟩
      have habs : |u t x| ≤ M := by
        have hlift : intervalDomainLift (u t) x.1 = u t x :=
          intervalDomainLift_coe_apply (u t) x
        have h := (abs_lift_le_supNorm hclass htmem x.2).trans hMt
        simpa [hlift] using h
      exact (abs_le.mp habs).1
  exact isBoundedUnder_of_eventually_ge hfloor
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Exact-threshold `v` liminf transfer with the `u` lower-boundedness
side-condition supplied by the positive bounded interval solution itself. -/
theorem intervalDomain_liminf_v_ge_of_u_liminf_lower_prime
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {θ : ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hθpos : 0 < θ)
    (hv_cobdd : IsCoboundedUnder GE.ge atTop
      (fun t => intervalDomain.infValue (v t)))
    (hθ : θ ≤ liminfInfValue intervalDomain u) :
    p.ν / p.μ * θ ^ p.γ ≤ liminfInfValue intervalDomain v :=
  intervalDomain_liminf_v_ge_of_u_liminf_lower
    hsol hθpos
    (intervalDomain_infValue_isBoundedUnder_of_positiveGlobalBoundedSolution
      hsol)
    hv_cobdd hθ
end
end Chemotaxis.Paper3
end

section
open Filter Topology
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- If an eventually lower comparison function tends to `L`, then `liminf z`
is at least `L`, provided `z` is frequently upper-bounded. -/
theorem le_liminf_of_eventually_tendsto_lower
    {Y z : ℝ → ℝ} {L : ℝ}
    (hY : Tendsto Y atTop (𝓝 L))
    (hle : ∀ᶠ t in atTop, Y t ≤ z t)
    (hcobdd : IsCoboundedUnder GE.ge atTop z) :
    L ≤ Filter.liminf z atTop := by
  have hlow_ev : ∀ᶠ t in atTop, L - 1 ≤ z t := by
    have hYlow : ∀ᶠ t in atTop, L - 1 < Y t :=
      hY (Ioi_mem_nhds (by linarith : L - 1 < L))
    filter_upwards [hYlow, hle] with t hyt htz
    exact le_trans (le_of_lt hyt) htz
  have hbdd : IsBoundedUnder GE.ge atTop z :=
    isBoundedUnder_of_eventually_ge hlow_ev
  rw [Filter.le_liminf_iff' hcobdd hbdd]
  intro y hy
  have hYgt : ∀ᶠ t in atTop, y < Y t :=
    hY (Ioi_mem_nhds hy)
  filter_upwards [hYgt, hle] with t hyt htz
  exact le_trans (le_of_lt hyt) htz
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Liminf lower bound at the strict logistic threshold `qη.a/qη.b`. -/
theorem strict_logistic_liminf_ge_of_RightLowerDiniGE
    {q qη : CM2Params} {z : ℝ → ℝ} {η T0 : ℝ}
    (hqηa : 0 < qη.a) (hqηb : 0 < qη.b)
    (hη : 0 < η) (hqηa_eq : qη.a = q.a - η)
    (hqηb_eq : qη.b = q.b) (hqηα_eq : qη.α = q.α)
    (hcont : ∀ T, T0 ≤ T → ContinuousOn z (Set.Icc T0 T))
    (hD : RightLowerDiniGE z
      (fun y => q.a * y - q.b * y ^ (1 + q.α)) (Set.Ioi 0))
    (hT0 : 0 < T0) (hz0 : 0 < z T0)
    (hcobdd : IsCoboundedUnder GE.ge atTop z) :
    (qη.a / qη.b) ^ (1 / qη.α) ≤ Filter.liminf z atTop := by
  let Y : ℝ → ℝ := fun t =>
    bernoulliLogisticSolution qη (z T0) (t - T0)
  have hle : ∀ᶠ t in atTop, Y t ≤ z t := by
    filter_upwards [eventually_ge_atTop T0] with t ht
    exact strict_logistic_subsolution_le_of_RightLowerDiniGE
      hqηa hqηb hη hqηa_eq hqηb_eq hqηα_eq
      (hcont t ht) hD hT0 hz0 (le_refl _) t
      (Set.right_mem_Icc.mpr ht)
  have hshift : Tendsto (fun t : ℝ => t - T0) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-T0) tendsto_id
  have hY :
      Tendsto Y atTop (𝓝 ((qη.a / qη.b) ^ (1 / qη.α))) :=
    (bernoulliLogisticSolution_tendsto_atTop qη hqηa hqηb hz0).comp
      hshift
  exact le_liminf_of_eventually_tendsto_lower hY hle hcobdd
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Near every faithful general-`m` spatial argmin, the time slope is bounded
below by the scalar minimum vector field, up to an arbitrary error. -/
theorem intervalDomainM_generalM_nearArgmin_ft_lower
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hχ0 : 0 ≤ p.χ₀) (hβ : 1 ≤ p.β)
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    ∀ t ∈ Set.Ioi (0 : ℝ), ∀ eps > 0, ∃ rho > 0,
      ∀ x, x ∈ Set.Icc (0 : ℝ) 1 →
        intervalDomainActualLinearDanskinF u t x ≤
          intervalDomainSpatialMin u t + rho →
          generalMLogisticRhs p (intervalDomainSpatialMin u t) - eps ≤
            intervalDomainActualLinearDanskinFt u t x := by
  intro t ht
  have htpos : 0 < t := ht
  have hTpos : 0 < t + 1 := by linarith
  have hclass := hsol.classical.classical (T := t + 1) hTpos
  obtain ⟨_, _, _, _, _, hJDt, _⟩ := hclass.regularity
  set F0 : ℝ → ℝ := fun x => intervalDomainActualLinearDanskinF u t x
  set dF0 : ℝ → ℝ := fun x => intervalDomainActualLinearDanskinFt u t x
  have H := intervalDomainM_generalM_compactMinFamily (p := p) (v := v) hsol
  have hF0 : ContinuousOn F0 (Set.Icc (0 : ℝ) 1) := by
    have hbase :=
      intervalDomainM_lift_slice_continuousOn_of_positive (p := p) (v := v)
        hsol htpos
    simpa [F0, intervalDomainActualLinearDanskinF, htpos] using hbase
  have hdFbase : ContinuousOn
      (fun x => deriv (fun r => intervalDomainLift (u r) x) t)
      (Set.Icc (0 : ℝ) 1) := by
    have hmap : Set.MapsTo (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1)
        (Set.Ioo (0 : ℝ) (t + 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
      fun x hx => ⟨⟨htpos, by linarith⟩, hx⟩
    exact hJDt.1.comp (Continuous.continuousOn (by fun_prop)) hmap
  have hdF0 : ContinuousOn dF0 (Set.Icc (0 : ℝ) 1) := by
    simpa [dF0, intervalDomainActualLinearDanskinFt, htpos] using hdFbase
  refine compact_near_argmin_lower_of_exact isCompact_Icc
    (fun x hx => H.z_le t x hx) hF0 hdF0 ?_
  intro x hx hFx
  let xp : intervalDomain.Point := ⟨x, hx⟩
  have hFx_lift : intervalDomainLift (u t) x = intervalDomainSpatialMin u t := by
    simpa [F0, intervalDomainActualLinearDanskinF, htpos] using hFx
  have hmin : ∀ y : intervalDomain.Point, u t xp ≤ u t y := by
    intro y
    have hzy := H.z_le t y.1 y.2
    have hzyu : intervalDomainSpatialMin u t ≤ u t y := by
      have hsimpa := hzy
      simp only [intervalDomainActualLinearDanskinF, htpos, ↓reduceIte, intervalDomainLift,
                 Set.mem_Icc, y.2.1, y.2.2, and_self, ↓reduceDIte, ge_iff_le] at hsimpa ⊢;
                 exact hsimpa
    have hliftx : intervalDomainLift (u t) x = u t xp :=
      intervalDomainLift_apply_of_mem (u t) hx
    have hux : u t xp = intervalDomainSpatialMin u t := by
      rw [← hliftx]
      exact hFx_lift
    rw [hux]
    exact hzyu
  have hbd := intervalDomain_generalM_min_point_slope_bound
    hχ0 hβ hclass htpos (by linarith : t < t + 1) (x := xp) hmin
  have hfun : (fun r => intervalDomainLift (u r) x) =
      fun r => u r xp := by
    funext r
    exact intervalDomainLift_apply_of_mem (u r) hx
  have hleft : generalMLogisticRhs p (intervalDomainSpatialMin u t) =
      generalMLogisticRhs p (intervalDomainLift (u t) x) := by
    rw [hFx_lift]
  have hsimpa := hbd
  simp only [hleft, intervalDomainActualLinearDanskinFt, htpos, ↓reduceIte, hfun,
             ge_iff_le] at hsimpa ⊢; exact hsimpa
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomainM_generalM_uniformTimeContinuity
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      UniformTimeContinuityOnCompact (Set.Icc (0 : ℝ) 1)
        (intervalDomainActualLinearDanskinF u) t := by
  intro t ht eps heps
  have htpos : 0 < t := ht
  have hTpos : 0 < t + 1 := by linarith
  have hclass := hsol.classical.classical (T := t + 1) hTpos
  obtain ⟨_, _, _, _, _, _, hField⟩ := hclass.regularity
  set F : ℝ → ℝ → ℝ := fun s x => intervalDomainLift (u s) x
  have hslab : Set.Icc t (t + 1 / 2) ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      Set.Ioo (0 : ℝ) (t + 1) ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨s, x⟩ hsx
    exact ⟨⟨lt_of_lt_of_le htpos hsx.1.1, by linarith [hsx.1.2]⟩, hsx.2⟩
  have hF : ContinuousOn (Function.uncurry F)
      (Set.Icc t (t + 1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
    hField.1.mono hslab
  have huc :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc eps heps with ⟨δ, hδ, hmod⟩
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), ?_⟩
  intro h hh0 hhη x hx
  have hhδ : h < δ := lt_of_lt_of_le hhη (min_le_left _ _)
  have hhhalf : h < 1 / 2 := lt_of_lt_of_le hhη (min_le_right _ _)
  have hp1 : (t + h, x) ∈
      Set.Icc t (t + 1 / 2) ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨⟨by linarith, by linarith⟩, hx⟩
  have hp0 : (t, x) ∈
      Set.Icc t (t + 1 / 2) ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨⟨le_rfl, by linarith⟩, hx⟩
  have hdist : dist (t + h, x) (t, x) < δ := by
    rw [Prod.dist_eq]
    simp only [dist_self]
    rw [max_eq_left dist_nonneg]
    simpa [Real.dist_eq, abs_of_pos hh0] using hhδ
  have hlt := hmod (t + h, x) hp1 (t, x) hp0 hdist
  have hpos_th : 0 < t + h := add_pos htpos hh0
  have hle : |F (t + h) x - F t x| ≤ eps := by
    simpa [Function.uncurry, Real.dist_eq] using le_of_lt hlt
  simpa [F, intervalDomainActualLinearDanskinF, htpos, hpos_th] using hle
end
end Chemotaxis.Paper3
end

section
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- A positive global bounded interval solution has an eventually upper-bounded
spatial infimum trajectory. -/
theorem intervalDomain_infValue_isCoboundedUnder_of_positiveGlobalBoundedSolution
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v) :
    IsCoboundedUnder GE.ge atTop
      (fun t => intervalDomain.infValue (u t)) := by
  rcases hsol.bounded with ⟨M, hM⟩
  have hceil :
      ∀ᶠ t in atTop, intervalDomain.infValue (u t) ≤ M := by
    filter_upwards [hM, eventually_ge_atTop (1 : ℝ)] with t hMt ht1
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht1
    have hTpos : 0 < t + 1 := by linarith
    have hclass := hsol.classical.classical (T := t + 1) hTpos
    have htmem : t ∈ Set.Ioo (0 : ℝ) (t + 1) := by
      exact ⟨htpos, by linarith⟩
    let x0 : intervalDomain.Point := ⟨0, by exact ⟨le_rfl, by norm_num⟩⟩
    have hbound : ∀ x : intervalDomain.Point, |u t x| ≤ M := by
      intro x
      have hlift : intervalDomainLift (u t) x.1 = u t x :=
        intervalDomainLift_coe_apply (u t) x
      have h := (abs_lift_le_supNorm hclass htmem x.2).trans hMt
      simpa [hlift] using h
    change sInf (Set.range (u t)) ≤ M
    have hbdd : BddBelow (Set.range (u t)) := by
      refine ⟨-M, ?_⟩
      rintro y ⟨x, rfl⟩
      exact (abs_le.mp (hbound x)).1
    exact (csInf_le hbdd ⟨x0, rfl⟩).trans (abs_le.mp (hbound x0)).2
  exact isCoboundedUnder_ge_of_eventually_le atTop hceil
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomain_actualLinearSpatialMinimumDini_of_positiveGlobalBoundedSolution
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hχ0 : 0 ≤ p.χ₀) (hβ : 1 ≤ p.β)
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v) :
    ActualLinearSpatialMinimumDini p u :=
  ActualLinearSpatialMinimumDini.of_Danskin
    (intervalDomain_actualLinear_compactMinFamily (p := p) (v := v) hsol)
    (intervalDomain_actualLinear_uniformRightDerivLower hsol)
    (intervalDomain_actualLinear_uniformTimeContinuity hsol)
    (intervalDomain_actualLinear_nearArgmin_ft_lower hχ0 hβ hsol)
    (intervalDomainSpatialMin_slope_isCoboundedUnder_of_positiveGlobalBoundedSolution
      hsol)
    (intervalDomainSpatialMin_slope_isBoundedUnder_of_positiveGlobalBoundedSolution
      hsol)
end
end Chemotaxis.Paper3
end

section
open Filter Topology
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Exact scalar logistic liminf threshold, obtained as the limit of strict
logistic subsolution thresholds. -/
theorem logistic_liminf_ge_of_RightLowerDiniGE
    {q : CM2Params} {z : ℝ → ℝ} {T0 : ℝ}
    (hqa : 0 < q.a) (hqb : 0 < q.b)
    (hcont : ∀ T, T0 ≤ T → ContinuousOn z (Set.Icc T0 T))
    (hD : RightLowerDiniGE z
      (fun y => q.a * y - q.b * y ^ (1 + q.α)) (Set.Ioi 0))
    (hT0 : 0 < T0) (hz0 : 0 < z T0)
    (hcobdd : IsCoboundedUnder GE.ge atTop z) :
    (q.a / q.b) ^ (1 / q.α) ≤ Filter.liminf z atTop := by
  let φ : ℝ → ℝ := fun a => (a / q.b) ^ (1 / q.α)
  have hbase : 0 < q.a / q.b := div_pos hqa hqb
  have hφcont : ContinuousAt φ q.a := by
    dsimp [φ]
    exact (continuousAt_id.div_const q.b).rpow_const (Or.inl (ne_of_gt hbase))
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  have hnear_event :
      ∀ᶠ y in 𝓝 q.a, |φ y - φ q.a| < ε :=
    hφcont.eventually (Metric.ball_mem_nhds (φ q.a) hε)
  rw [Metric.eventually_nhds_iff] at hnear_event
  rcases hnear_event with ⟨η0, hη0pos, hη0⟩
  set η : ℝ := min (q.a / 2) (η0 / 2) with hη_def
  have hηpos : 0 < η := by
    simp [hη_def, hqa, hη0pos]
  have hηlt : η < q.a := by
    have hle : η ≤ q.a / 2 := by simp [hη_def]
    linarith
  have hqaηpos : 0 < q.a - η := sub_pos.mpr hηlt
  let qη : CM2Params :=
    { N := q.N
      hN := q.hN
      α := q.α
      γ := q.γ
      m := q.m
      μ := q.μ
      ν := q.ν
      χ₀ := q.χ₀
      a := q.a - η
      b := q.b
      β := q.β
      hα := q.hα
      hγ := q.hγ
      hm := q.hm
      hμ := q.hμ
      hν := q.hν
      ha := hqaηpos.le
      hb := q.hb
      hβ := q.hβ }
  have hdist : dist (q.a - η) q.a < η0 := by
    rw [Real.dist_eq]
    have hle : η ≤ η0 / 2 := by simp [hη_def]
    have habs : |q.a - η - q.a| = η := by
      simp [abs_of_nonneg hηpos.le]
    rw [habs]
    linarith
  have hclose : |φ (q.a - η) - φ q.a| < ε := hη0 hdist
  have hφ_le : φ q.a ≤ φ (q.a - η) + ε := by
    have := (abs_lt.mp hclose).1
    linarith
  have hstrict :
      φ (q.a - η) ≤ Filter.liminf z atTop := by
    have h := strict_logistic_liminf_ge_of_RightLowerDiniGE
      (q := q) (qη := qη) (η := η) (T0 := T0)
      hqaηpos hqb hηpos rfl rfl rfl hcont hD hT0 hz0 hcobdd
    simpa [φ, qη] using h
  have hsum : φ (q.a - η) + ε ≤ Filter.liminf z atTop + ε := by
    simpa [add_comm] using add_le_add_right hstrict ε
  exact le_trans hφ_le hsum
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem GeneralMSpatialMinimumDini.of_Danskin
    {p : CM2Params} {u : ℝ → intervalDomain.Point → ℝ}
    {f ft : ℝ → ℝ → ℝ}
    (H : CompactMinFamily (Set.Icc (0 : ℝ) 1) f
      (intervalDomainSpatialMin u))
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      UniformRightDerivLowerOnCompact (Set.Icc (0 : ℝ) 1) f ft t)
    (htime : ∀ t ∈ Set.Ioi (0 : ℝ),
      UniformTimeContinuityOnCompact (Set.Icc (0 : ℝ) 1) f t)
    (hnear : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ eps > 0, ∃ rho > 0,
      ∀ x, x ∈ Set.Icc (0 : ℝ) 1 →
        f t x ≤ intervalDomainSpatialMin u t + rho →
          generalMLogisticRhs p (intervalDomainSpatialMin u t) - eps ≤ ft t x)
    (hcobdd : ∀ t ∈ Set.Ioi (0 : ℝ),
      IsCoboundedUnder GE.ge (𝓝[>] (0 : ℝ))
        (fun h : ℝ =>
          (intervalDomainSpatialMin u (t + h) -
              intervalDomainSpatialMin u t) / h))
    (hbdd : ∀ t ∈ Set.Ioi (0 : ℝ),
      IsBoundedUnder GE.ge (𝓝[>] (0 : ℝ))
        (fun h : ℝ =>
          (intervalDomainSpatialMin u (t + h) -
              intervalDomainSpatialMin u t) / h)) :
    GeneralMSpatialMinimumDini p u := by
  intro t ht
  exact lowerRightDini_min_ge_of_near_argmin_ft_lower H
    (hderiv t ht) (htime t ht) (hnear t ht) (hcobdd t ht) (hbdd t ht)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomainM_generalMSpatialMinimumDini
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hχ0 : 0 ≤ p.χ₀) (hβ : 1 ≤ p.β)
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    GeneralMSpatialMinimumDini p u :=
  GeneralMSpatialMinimumDini.of_Danskin
    (intervalDomainM_generalM_compactMinFamily (p := p) (v := v) hsol)
    (intervalDomainM_generalM_uniformRightDerivLower hsol)
    (intervalDomainM_generalM_uniformTimeContinuity hsol)
    (intervalDomainM_generalM_nearArgmin_ft_lower hχ0 hβ hsol)
    (intervalDomainM_spatialMin_slope_isCoboundedUnder hsol)
    (intervalDomainM_spatialMin_slope_isBoundedUnder hsol)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem GeneralMSpatialMinimumDini.to_RightLowerDiniGE
    {p : CM2Params} {u : ℝ → intervalDomain.Point → ℝ}
    (hD : GeneralMSpatialMinimumDini p u)
    (hbdd : ∀ t ∈ Set.Ioi (0 : ℝ),
      IsBoundedUnder GE.ge (𝓝[>] (0 : ℝ))
        (fun h : ℝ =>
          (intervalDomainSpatialMin u (t + h) -
              intervalDomainSpatialMin u t) / h)) :
    RightLowerDiniGE (intervalDomainSpatialMin u)
      (generalMLogisticRhs p) (Set.Ioi (0 : ℝ)) :=
  rightLowerDiniGE_of_compactMinLowerRightDini hD hbdd
end
end Chemotaxis.Paper3
end

section
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Positivity of the actual linear logistic growth coefficient in the
Theorem 2.1(2) small-sensitivity regime. -/
theorem actualLinearGrowthCoeff_pos
    {p : CM2Params} (hβ : 1 ≤ p.β)
    (hχ : p.χ₀ < p.a / (p.μ * Theta_beta (p.β - 1))) :
    0 < p.a - actualLinearChemLoss p := by
  have hTheta : 0 < Theta_beta (p.β - 1) :=
    Theta_beta_pos_of_nonneg (by linarith)
  have hden : 0 < p.μ * Theta_beta (p.β - 1) :=
    mul_pos p.hμ hTheta
  have hχmul : p.χ₀ * (p.μ * Theta_beta (p.β - 1)) < p.a := by
    rw [lt_div_iff₀ hden] at hχ
    simpa [mul_comm, mul_left_comm, mul_assoc] using hχ
  simp only [actualLinearChemLoss]
  nlinarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Interval Part2 liminf conclusion from the genuine actual-linear Dini
minimum inequality, scalar logistic comparison, and v-transfer. -/
theorem intervalDomain_part2_liminfUV_of_actualLinearDini
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {T0 : ℝ}
    (ha : 0 < p.a) (hb : 0 < p.b) (hχ0 : 0 < p.χ₀)
    (hm : p.m = 1) (hβ : 1 ≤ p.β)
    (hχ : p.χ₀ < p.a / (p.μ * Theta_beta (p.β - 1)))
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hD : ActualLinearSpatialMinimumDini p u)
    (hslope : ∀ t ∈ Set.Ioi (0 : ℝ),
      IsBoundedUnder GE.ge (𝓝[>] (0 : ℝ))
        (fun h : ℝ =>
          (intervalDomainSpatialMin u (t + h) -
              intervalDomainSpatialMin u t) / h))
    (hT0 : 0 < T0)
    (hv_cobdd : IsCoboundedUnder GE.ge atTop
      (fun t => intervalDomain.infValue (v t))) :
    theorem21Part2LowerU p ≤ liminfInfValue intervalDomain u ∧
      p.ν / p.μ * theorem21Part2LowerU p ^ p.γ ≤
        liminfInfValue intervalDomain v := by
  have hqa : 0 < p.a - actualLinearChemLoss p :=
    actualLinearGrowthCoeff_pos hβ hχ
  let q : CM2Params :=
    { N := p.N, hN := p.hN, α := p.α, γ := p.γ, m := p.m,
      μ := p.μ, ν := p.ν, χ₀ := p.χ₀,
      a := p.a - actualLinearChemLoss p, b := p.b, β := p.β,
      hα := p.hα, hγ := p.hγ, hm := p.hm,
      hμ := p.hμ, hν := p.hν, ha := hqa.le, hb := p.hb,
      hβ := p.hβ }
  have hDq : RightLowerDiniGE (intervalDomainSpatialMin u)
      (fun y => q.a * y - q.b * y ^ (1 + q.α)) (Set.Ioi 0) := by
    have hsimpa := hD.to_RightLowerDiniGE hslope
    simp only [actualLinearChemLoss, q] at hsimpa ⊢; exact hsimpa
  have huq :
      (q.a / q.b) ^ (1 / q.α) ≤
        Filter.liminf (intervalDomainSpatialMin u) atTop :=
    logistic_liminf_ge_of_RightLowerDiniGE
      (q := q) hqa hb
      (fun T hT0T =>
        intervalDomainSpatialMin_continuousOn_of_positiveGlobalBoundedSolution
          hsol hT0 hT0T)
      hDq hT0
      (intervalDomainSpatialMin_pos_of_positiveGlobalBoundedSolution hsol hT0)
      (intervalDomain_infValue_isCoboundedUnder_of_positiveGlobalBoundedSolution
        hsol)
  have hθpos : 0 < theorem21Part2LowerU p := by
    simpa [theorem21Part2LowerU] using
      theorem_2_1_part2_lowerU_pos p ha hb hχ0 hm hβ hχ
  have hu : theorem21Part2LowerU p ≤ liminfInfValue intervalDomain u := by
    have hsimpa := huq
    simp only [actualLinearChemLoss, one_div, theorem21Part2LowerU, liminfInfValue, intervalDomain,
               ge_iff_le, q] at hsimpa ⊢; exact hsimpa
  exact ⟨hu,
    intervalDomain_liminf_v_ge_of_u_liminf_lower_prime
      hsol hθpos hv_cobdd hu⟩
end
end Chemotaxis.Paper3
end

section
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomainM_abs_lift_le_supNorm
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |intervalDomainLift (u t) y| ≤ intervalDomainSupNorm (u t) := by
  classical
  have hcont : ContinuousOn (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
  have hbdd : BddAbove
      (Set.range (fun x : intervalDomainPoint => |u t x|)) := by
    obtain ⟨B, hB⟩ :=
      (isCompact_Icc.image_of_continuousOn hcont.abs).bddAbove
    refine ⟨B, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hBx := hB ⟨x.1, x.2, rfl⟩
    have hlift : intervalDomainLift (u t) x.1 = u t x :=
      intervalDomainLift_coe_apply (u t) x
    simpa only [hlift] using hBx
  have hle : |u t ⟨y, hy⟩| ≤ intervalDomainSupNorm (u t) :=
    le_csSup hbdd ⟨⟨y, hy⟩, rfl⟩
  simpa [intervalDomainLift, hy] using hle
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomainM_spatialMin_continuousOn
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {T0 T : ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v)
    (hT0 : 0 < T0) (hT0T : T0 ≤ T) :
    ContinuousOn (intervalDomainSpatialMin u) (Set.Icc T0 T) := by
  have hTbig : 0 < T + 1 := by linarith
  have hclass := hsol.classical.classical (T := T + 1) hTbig
  have hsub : Set.Icc T0 T ⊆ Set.Ioo (0 : ℝ) (T + 1) := by
    intro s hs
    exact ⟨lt_of_lt_of_le hT0 hs.1, by linarith [hs.2]⟩
  have hsubprod : Set.Icc T0 T ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      Set.Ioo (0 : ℝ) (T + 1) ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.prod_mono hsub (le_refl _)
  obtain ⟨_, _, _, _, _, _, hField⟩ := hclass.regularity
  set F : ℝ → ℝ → ℝ := fun t y => intervalDomainLift (u t) y
  have hF : ContinuousOn (Function.uncurry F)
      (Set.Icc T0 T ×ˢ Set.Icc (0 : ℝ) 1) := by
    simpa [F] using hField.1.mono hsubprod
  have hm : ContinuousOn
      (fun t => sInf (F t '' Set.Icc (0 : ℝ) 1)) (Set.Icc T0 T) :=
    sliceMin_continuousOn hF
  refine hm.congr ?_
  intro t _ht
  simpa [F] using intervalDomainSpatialMin_eq_lift_sInf u t
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomainM_spatialMin_pos
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {T0 : ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v)
    (hT0 : 0 < T0) :
    0 < intervalDomainSpatialMin u T0 := by
  have hTbig : 0 < T0 + 1 := by linarith
  have hclass := hsol.classical.classical (T := T0 + 1) hTbig
  have hslice_cont : ContinuousOn (intervalDomainLift (u T0))
      (Set.Icc (0 : ℝ) 1) :=
    (hclass.regularity.2.2.2.2.1 T0 ⟨hT0, by linarith⟩).1.1.continuousOn
  have himg : IsCompact
      (intervalDomainLift (u T0) '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice_cont
  have hne : (intervalDomainLift (u T0) '' Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨intervalDomainLift (u T0) 0,
      Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x0, hx0_mem, hx0_eq⟩ := himg.sInf_mem hne
  rw [intervalDomainSpatialMin_eq_lift_sInf, ← hx0_eq]
  exact (hclass.u_pos_prime hT0 (by linarith)).trans_eq
    (intervalDomainLift_apply_of_mem (u T0) hx0_mem).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomainM_infValue_isBoundedUnder
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    IsBoundedUnder GE.ge atTop
      (fun t => intervalDomainM.infValue (u t)) := by
  rcases hsol.bounded with ⟨M, hM⟩
  have hfloor : ∀ᶠ t in atTop, -M ≤ intervalDomainM.infValue (u t) := by
    filter_upwards [hM, eventually_ge_atTop (1 : ℝ)] with t hMt ht1
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht1
    have hclass := hsol.classical.classical (T := t + 1) (by linarith)
    have htmem : t ∈ Set.Ioo (0 : ℝ) (t + 1) := ⟨htpos, by linarith⟩
    change -M ≤ sInf (Set.range (u t))
    refine le_csInf ?_ ?_
    · exact ⟨u t ⟨0, ⟨le_rfl, zero_le_one⟩⟩,
        ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩⟩
    · rintro y ⟨x, rfl⟩
      have habs : |u t x| ≤ M := by
        have hlift : intervalDomainLift (u t) x.1 = u t x :=
          intervalDomainLift_coe_apply (u t) x
        have h := (intervalDomainM_abs_lift_le_supNorm hclass htmem x.2).trans hMt
        simpa [hlift] using h
      exact (abs_le.mp habs).1
  exact isBoundedUnder_of_eventually_ge hfloor
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomainM_infValue_isCoboundedUnder
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    IsCoboundedUnder GE.ge atTop
      (fun t => intervalDomainM.infValue (u t)) := by
  rcases hsol.bounded with ⟨M, hM⟩
  have hceil : ∀ᶠ t in atTop, intervalDomainM.infValue (u t) ≤ M := by
    filter_upwards [hM, eventually_ge_atTop (1 : ℝ)] with t hMt ht1
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht1
    have hclass := hsol.classical.classical (T := t + 1) (by linarith)
    have htmem : t ∈ Set.Ioo (0 : ℝ) (t + 1) := ⟨htpos, by linarith⟩
    let x0 : intervalDomain.Point := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have hbound : ∀ x : intervalDomain.Point, |u t x| ≤ M := by
      intro x
      have hlift : intervalDomainLift (u t) x.1 = u t x :=
        intervalDomainLift_coe_apply (u t) x
      have h := (intervalDomainM_abs_lift_le_supNorm hclass htmem x.2).trans hMt
      simpa [hlift] using h
    change sInf (Set.range (u t)) ≤ M
    have hbdd : BddBelow (Set.range (u t)) := by
      refine ⟨-M, ?_⟩
      rintro y ⟨x, rfl⟩
      exact (abs_le.mp (hbound x)).1
    exact (csInf_le hbdd ⟨x0, rfl⟩).trans (abs_le.mp (hbound x0)).2
  exact isCoboundedUnder_ge_of_eventually_le atTop hceil
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Part2 liminf persistence after discharging the generic slope-boundedness
and `v`-coboundedness side inputs from a positive global bounded solution.

The only remaining analytic input is the actual-linear spatial-minimum Dini
inequality itself. -/
theorem intervalDomain_part2_liminfUV_of_actualLinearDini_hypotheses
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {T0 : ℝ}
    (ha : 0 < p.a) (hb : 0 < p.b) (hχ0 : 0 < p.χ₀)
    (hm : p.m = 1) (hβ : 1 ≤ p.β)
    (hχ : p.χ₀ < p.a / (p.μ * Theta_beta (p.β - 1)))
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hD : ActualLinearSpatialMinimumDini p u)
    (hT0 : 0 < T0) :
    theorem21Part2LowerU p ≤ liminfInfValue intervalDomain u ∧
      p.ν / p.μ * theorem21Part2LowerU p ^ p.γ ≤
        liminfInfValue intervalDomain v :=
  intervalDomain_part2_liminfUV_of_actualLinearDini
    ha hb hχ0 hm hβ hχ hsol hD
    (intervalDomainSpatialMin_slope_isBoundedUnder_of_positiveGlobalBoundedSolution
      hsol)
    hT0
    (intervalDomain_infValue_v_isCoboundedUnder_of_positiveGlobalBoundedSolution
      hsol)
end
end Chemotaxis.Paper3
end

section
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem lift_eq_interior_M (f : intervalDomainPoint → ℝ)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLift f y = f ⟨y, Set.Ioo_subset_Icc_self hy⟩ :=
  intervalDomainLift_apply_of_mem _ (Set.Ioo_subset_Icc_self hy)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The elliptic `v` equation is unchanged by the faithful `u^m` flux, so a
pointwise lower bound for `u` gives the same pointwise lower bound for `v`. -/
theorem intervalDomainM_classical_v_lower_of_u_lower_at_time
    {p : CM2Params} {T t deltaU : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) (hdelta : 0 < deltaU)
    (hu : ∀ x : intervalDomainPoint, deltaU ≤ u t x) :
    ∀ x : intervalDomainPoint, p.ν / p.μ * deltaU ^ p.γ ≤ v t x := by
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have hclosed := hreg.2.2.2.2.1 t ht
  obtain ⟨_, hv_closed⟩ := hclosed
  obtain ⟨hv_c2, _, _⟩ := hv_closed
  have hneu := hreg.2.2.2.1 t ht
  obtain ⟨_, hneu_v⟩ := hneu
  obtain ⟨hNeu0, hNeu1⟩ := hneu_v
  have hv_cont : ContinuousOn (intervalDomainLift (v t))
      (Set.Icc (0 : ℝ) 1) := hv_c2.continuousOn
  have hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (deriv (intervalDomainLift (v t))) y := by
    intro y hy
    exact ((contDiffOn_two_hasDerivAt_pair isOpen_Ioo
      (hv_c2.mono Set.Ioo_subset_Icc_self) hy).2).differentiableAt
  have hPDE_v : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (intervalDomainLift (v t))) y =
        p.μ * intervalDomainLift (v t) y -
          p.ν * (intervalDomainLift (u t) y) ^ p.γ := by
    intro y hy
    have hxy : (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint)
        ∈ intervalDomainM.inside := hy
    have hpv := hsol.pde_v ht.1 ht.2 hxy
    rw [lift_eq_interior_M (v t) hy, lift_eq_interior_M (u t) hy]
    have hlap : intervalDomainM.laplacian (v t)
        (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) =
        deriv (deriv (intervalDomainLift (v t))) y := rfl
    rw [hlap] at hpv
    linarith [hpv]
  have hSrc : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      p.ν * deltaU ^ p.γ ≤ p.ν * (intervalDomainLift (u t) y) ^ p.γ := by
    intro y hy
    have hyu : deltaU ≤ intervalDomainLift (u t) y := by
      rw [lift_eq_interior_M (u t) hy]
      exact hu ⟨y, Set.Ioo_subset_Icc_self hy⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hdelta.le hyu p.hγ.le) p.hν.le
  have hlower := interval_elliptic_lower_bound_of_source_ge
    (V := intervalDomainLift (v t))
    (Src := fun y => p.ν * (intervalDomainLift (u t) y) ^ p.γ)
    (mu := p.μ) (c0 := p.ν * deltaU ^ p.γ)
    p.hμ hv_cont hd2 hPDE_v hSrc hNeu0 hNeu1
  intro x
  have hx := hlower x.1 x.2
  have hconst : (p.ν * deltaU ^ p.γ) / p.μ =
      p.ν / p.μ * deltaU ^ p.γ := by ring
  rw [hconst] at hx
  simpa [intervalDomainLift, x.2] using hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomainM_eventually_v_lower_of_eventually_u_lower
    {p : CM2Params} {deltaU : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v)
    (hdelta : 0 < deltaU)
    (hu : ∀ᶠ t in atTop, ∀ x : intervalDomainPoint, deltaU ≤ u t x) :
    ∀ᶠ t in atTop,
      ∀ x : intervalDomainPoint, p.ν / p.μ * deltaU ^ p.γ ≤ v t x := by
  filter_upwards [hu, eventually_gt_atTop (0 : ℝ)] with t hUt ht0
  have hclass : IsPaper2ClassicalSolution intervalDomainM p (t + 1) u v :=
    hsol.1 (t + 1) (by linarith)
  exact intervalDomainM_classical_v_lower_of_u_lower_at_time hclass
    ⟨ht0, by linarith⟩ hdelta hUt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomainM_liminf_v_ge_of_strict_u_liminf_lower
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {θ δ : ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v)
    (hδ : 0 < δ)
    (hu_bdd : IsBoundedUnder GE.ge atTop
      (fun t => intervalDomainM.infValue (u t)))
    (hv_cobdd : IsCoboundedUnder GE.ge atTop
      (fun t => intervalDomainM.infValue (v t)))
    (hθ : θ ≤ liminfInfValue intervalDomainM u) (hδθ : δ < θ) :
    p.ν / p.μ * δ ^ p.γ ≤ liminfInfValue intervalDomainM v := by
  have hδ_liminf : δ < liminfInfValue intervalDomainM u :=
    lt_of_lt_of_le hδθ hθ
  have hu_inf : ∀ᶠ t in atTop, δ < intervalDomainM.infValue (u t) :=
    eventually_lt_of_lt_liminf hδ_liminf hu_bdd
  have hlowerM : EventuallyLowerBound intervalDomainM u δ :=
    ⟨hδ, hu_inf.mono (fun _ ht => le_of_lt ht)⟩
  have hlowerI : EventuallyLowerBound intervalDomain u δ := by
    simpa [EventuallyLowerBound, intervalDomain, intervalDomainM] using hlowerM
  have hu_point : ∀ᶠ t in atTop,
      ∀ x : intervalDomain.Point, δ ≤ u t x :=
    intervalDomain_eventually_pointwise_lower_of_eventuallyLowerBound hlowerI
  have hv_point : ∀ᶠ t in atTop,
      ∀ x : intervalDomain.Point, p.ν / p.μ * δ ^ p.γ ≤ v t x :=
    intervalDomainM_eventually_v_lower_of_eventually_u_lower hsol hδ hu_point
  have hVpos : 0 < p.ν / p.μ * δ ^ p.γ :=
    mul_pos (div_pos p.hν p.hμ) (Real.rpow_pos_of_pos hδ _)
  have hvLowerI : EventuallyLowerBound intervalDomain v
      (p.ν / p.μ * δ ^ p.γ) :=
    intervalDomain_eventuallyLowerBound_of_eventually_pointwise_lower
      hVpos hv_point
  have hvLowerM : EventuallyLowerBound intervalDomainM v
      (p.ν / p.μ * δ ^ p.γ) := by
    simpa [EventuallyLowerBound, intervalDomain, intervalDomainM] using
      hvLowerI
  exact liminf_ge_of_eventuallyLowerBound hv_cobdd hvLowerM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomainM_liminf_v_ge_of_u_liminf_lower
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {θ : ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v)
    (hθpos : 0 < θ)
    (hθ : θ ≤ liminfInfValue intervalDomainM u) :
    p.ν / p.μ * θ ^ p.γ ≤ liminfInfValue intervalDomainM v := by
  let φ : ℝ → ℝ := fun y => p.ν / p.μ * y ^ p.γ
  have hcont : ContinuousAt φ θ := by
    dsimp [φ]
    exact (continuousAt_id.rpow_const (Or.inl (ne_of_gt hθpos))).const_mul _
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  have hnear_event : ∀ᶠ y in 𝓝 θ, |φ y - φ θ| < ε :=
    hcont.eventually (Metric.ball_mem_nhds (φ θ) hε)
  rw [Metric.eventually_nhds_iff] at hnear_event
  rcases hnear_event with ⟨η, hηpos, hη⟩
  set d : ℝ := min (θ / 2) (η / 2) with hd_def
  have hdpos : 0 < d := by simp [hd_def, hθpos, hηpos]
  set δ : ℝ := θ - d with hδ_def
  have hδpos : 0 < δ := by
    have hd_le : d ≤ θ / 2 := by simp [hd_def]
    linarith
  have hδθ : δ < θ := by simp [hδ_def, hdpos]
  have hdist : dist δ θ < η := by
    rw [Real.dist_eq]
    have hd_le : d ≤ η / 2 := by simp [hd_def]
    have habs : |δ - θ| = d := by
      rw [hδ_def]
      simp [abs_of_nonneg hdpos.le]
    rw [habs]
    linarith
  have hclose : |φ δ - φ θ| < ε := hη (y := δ) hdist
  have hstrict := intervalDomainM_liminf_v_ge_of_strict_u_liminf_lower
    (p := p) (u := u) (v := v) (θ := θ) (δ := δ)
    hsol hδpos (intervalDomainM_infValue_isBoundedUnder hsol)
      (intervalDomainM_infValue_v_isCoboundedUnder hsol) hθ hδθ
  have hφ_le : φ θ ≤ φ δ + ε := by
    have := (abs_lt.mp hclose).1
    linarith
  dsimp [φ] at hstrict hφ_le ⊢
  linarith
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem intervalDomain_part2_liminfUV
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {T0 : ℝ}
    (ha : 0 < p.a) (hb : 0 < p.b) (hχ0 : 0 < p.χ₀)
    (hm : p.m = 1) (hβ : 1 ≤ p.β)
    (hχ : p.χ₀ < p.a / (p.μ * Theta_beta (p.β - 1)))
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hT0 : 0 < T0) :
    theorem21Part2LowerU p ≤ liminfInfValue intervalDomain u ∧
      p.ν / p.μ * theorem21Part2LowerU p ^ p.γ ≤
        liminfInfValue intervalDomain v := by
  have hD : ActualLinearSpatialMinimumDini p u :=
    intervalDomain_actualLinearSpatialMinimumDini_of_positiveGlobalBoundedSolution
      (le_of_lt hχ0) hβ hsol
  exact intervalDomain_part2_liminfUV_of_actualLinearDini_hypotheses
    ha hb hχ0 hm hβ hχ hsol hD hT0
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Paper 3 Theorem 2.1(3), faithfully using the `u^m` interval flux. -/
theorem intervalDomainM_part3_liminfUV
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ} {T0 : ℝ}
    (ha : 0 < p.a) (hb : 0 < p.b) (hχ0 : 0 < p.χ₀)
    (hm : 1 < p.m) (hβ : 1 ≤ p.β)
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v)
    (hT0 : 0 < T0) :
    theorem21Part3LowerU p ≤ liminfInfValue intervalDomainM u ∧
      p.ν / p.μ * theorem21Part3LowerU p ^ p.γ ≤
        liminfInfValue intervalDomainM v := by
  have hDini : GeneralMSpatialMinimumDini p u :=
    intervalDomainM_generalMSpatialMinimumDini hχ0.le hβ hsol
  have hD : RightLowerDiniGE (intervalDomainSpatialMin u)
      (generalMLogisticRhs p) (Set.Ioi (0 : ℝ)) :=
    hDini.to_RightLowerDiniGE
      (intervalDomainM_spatialMin_slope_isBoundedUnder hsol)
  have huSpatial : theorem21Part3LowerU p ≤
      Filter.liminf (intervalDomainSpatialMin u) atTop :=
    generalM_liminf_ge_of_RightLowerDiniGE
      ha hb hχ0 hm hβ
      (fun T hT0T => intervalDomainM_spatialMin_continuousOn hsol hT0 hT0T)
      hD hT0 (intervalDomainM_spatialMin_pos hsol hT0)
      (by
        have hsimpa := intervalDomainM_infValue_isCoboundedUnder hsol
        simp only [intervalDomainM] at hsimpa ⊢; exact hsimpa)
  have hu : theorem21Part3LowerU p ≤ liminfInfValue intervalDomainM u := by
    have hsimpa := huSpatial
    simp only [liminfInfValue, intervalDomainM, ge_iff_le] at hsimpa ⊢; exact hsimpa
  have hlowerPos : 0 < theorem21Part3LowerU p := by
    simpa [theorem21Part3LowerU] using
      theorem_2_1_part3_lowerU_pos p ha hb hχ0 hm hβ
  exact ⟨hu,
    intervalDomainM_liminf_v_ge_of_u_liminf_lower hsol hlowerPos hu⟩
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [local instance] Chemotaxis.Paper3.intervalDomainNegativeMassConvergenceMetricSpace
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise absolute control bounds the concrete interval supremum norm. -/
theorem intervalDomain_supNorm_le_of_pointwise_abs_le
    {f : intervalDomainPoint → ℝ} {K : ℝ}
    (h : ∀ x, |f x| ≤ K) :
    intervalDomain.supNorm f ≤ K := by
  unfold intervalDomain intervalDomainSupNorm
  let x₀ : intervalDomainPoint := ⟨0, ⟨by norm_num, by norm_num⟩⟩
  have hne : (Set.range fun x : intervalDomainPoint => |f x|).Nonempty :=
    ⟨|f x₀|, Set.mem_range_self x₀⟩
  exact csSup_le hne (by
    rintro _ ⟨x, rfl⟩
    exact h x)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A pointwise bounded interval supremum norm is nonnegative. -/
theorem intervalDomain_supNorm_nonneg_of_pointwise_abs_bounded
    {f : intervalDomainPoint → ℝ} {K : ℝ}
    (h : ∀ x, |f x| ≤ K) :
    0 ≤ intervalDomain.supNorm f := by
  unfold intervalDomain intervalDomainSupNorm
  have hbdd : BddAbove (Set.range fun x : intervalDomainPoint => |f x|) :=
    ⟨K, by rintro _ ⟨x, rfl⟩; exact h x⟩
  let x₀ : intervalDomainPoint := ⟨0, ⟨by norm_num, by norm_num⟩⟩
  exact (abs_nonneg (f x₀)).trans (le_csSup hbdd (Set.mem_range_self x₀))
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- **χ₀ ≤ 0 global attraction on the faithful `u^m` equation.**  The positive
logistic equilibrium attracts every bounded global orbit. -/
theorem intervalDomainM_chiNonpos_globallyAsymptoticallyStableNonminimal
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b) :
    GloballyAsymptoticallyStableNonminimal intervalDomainM p
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2 := by
  intro u v huv
  exact intervalDomainM_chiNonpos_uniform_u_converges p hχ ha hb huv
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The equilibrium lies between the two clamped envelopes. -/
theorem intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
    (uStar : ℝ) (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) :
    intervalDomain_clampedLower uStar u t ≤ uStar ∧
      uStar ≤ intervalDomain_clampedUpper uStar u t := by
  exact ⟨min_le_left _ _, le_max_left _ _⟩
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- General-`m` slice-minimum positivity (the `sliceMin_pos_of_solution`
analogue for the faithful equation; regularity-only). -/
theorem intervalDomainM_sliceMin_pos_of_solution
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    0 < sInf (intervalDomainLift (u t) '' Set.Icc (0:ℝ) 1) := by
  have hslice_cont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0:ℝ) 1) := by
    obtain ⟨_, _, _, _, h7, _, _⟩ := hsol.regularity
    exact (h7 t ⟨ht0, htT⟩).1.1.continuousOn
  have himg : IsCompact (intervalDomainLift (u t) '' Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice_cont
  have hne : (intervalDomainLift (u t) '' Set.Icc (0:ℝ) 1).Nonempty :=
    ⟨intervalDomainLift (u t) 0,
      Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x0, hx0_mem, hx0_eq⟩ := himg.sInf_mem hne
  rw [← hx0_eq, intervalDomainLift, dif_pos hx0_mem]
  exact hsol.u_pos_prime ht0 htT
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The clamped lower envelope stays strictly positive on every classical
positive-time slice. -/
theorem intervalDomainM_clampedLower_pos
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    0 < intervalDomain_clampedLower uStar u t := by
  rw [intervalDomain_clampedLower]
  exact lt_min huStar (intervalDomainM_sliceMin_pos_of_solution hsol ht.1 ht.2)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Every equilibrium/spatial choice lies between the clamped envelopes. -/
theorem intervalDomainM_equilibriumChoiceValue_mem_clamped
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    ∀ q : intervalRectangleEnvelopeChoice,
      intervalDomain_clampedLower uStar u t ≤
          intervalDomain_equilibriumChoiceValue uStar u t q ∧
        intervalDomain_equilibriumChoiceValue uStar u t q ≤
          intervalDomain_clampedUpper uStar u t := by
  obtain ⟨_, _, _, _, hclosed, _, _⟩ := hsol.regularity
  have hslice : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
    (hclosed t ht).1.1.continuousOn
  have himg : IsCompact
      (intervalDomainLift (u t) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice
  rintro (z | x)
  · exact intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
      uStar u t
  · have hmem : intervalDomainLift (u t) x.1 ∈
        intervalDomainLift (u t) '' Icc (0 : ℝ) 1 :=
      Set.mem_image_of_mem _ x.2
    have hlift : intervalDomainLift (u t) x.1 = u t x :=
      intervalDomainLift_coe_apply (u t) x
    constructor
    · exact (min_le_right uStar _).trans
        (by simpa [hlift] using csInf_le himg.bddBelow hmem)
    · have hle : u t x ≤
          sSup (intervalDomainLift (u t) '' Icc (0 : ℝ) 1) := by
        simpa [hlift] using le_csSup himg.bddAbove hmem
      exact hle.trans (le_max_right uStar _)
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology Interval
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The paper's first strict sensitivity threshold makes the exact general-`m`
entropy coefficient positive. -/
theorem strongMEntropyCoefficient_pos_of_chi_lt
    (p : CM2Params) {uStar vStar : ℝ}
    (hm : 1 ≤ p.m) (hb : 0 < p.b)
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar)
    (hχpos : 0 < p.χ₀)
    (hχ : p.χ₀ < chiStrong1Formula p uStar vStar) :
    0 < strongMEntropyCoefficient p uStar vStar := by
  let factor : ℝ := 1 + betaTilde p.β * vStar
  let upow : ℝ := uStar ^ (2 * p.γ - p.α + 2 * p.m - 2)
  let source : ℝ :=
    (2 * p.m - 1) * p.ν ^ 2 * CAlphaGamma p.α p.γ * upow
  let scale : ℝ := 16 * factor * p.μ
  let R : ℝ := p.b * (scale / source)
  have hfactor : 0 < factor := by
    dsimp [factor]
    have hmul := mul_nonneg (betaTilde_nonneg p.β) hvStar
    linarith
  have hupow : 0 < upow := by
    exact Real.rpow_pos_of_pos huStar _
  have h2m : (0 : ℝ) < 2 * p.m - 1 := by linarith
  have hsource : 0 < source := by
    exact mul_pos (mul_pos (mul_pos h2m (sq_pos_of_pos p.hν))
      (CAlphaGamma_pos p.hα p.hγ)) hupow
  have hscale : 0 < scale := by
    exact mul_pos (mul_pos (by norm_num) hfactor) p.hμ
  have hR : 0 < R := mul_pos hb (div_pos hscale hsource)
  have hformula : chiStrong1Formula p uStar vStar = Real.sqrt R := by
    unfold chiStrong1Formula
    dsimp [R, scale, source, upow, factor]
  rw [hformula] at hχ
  have hsqrtSq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR.le
  have hχsq : p.χ₀ ^ 2 < R := by
    nlinarith [Real.sqrt_nonneg R]
  have hχsource : p.χ₀ ^ 2 * source < p.b * scale := by
    apply (lt_div_iff₀ hsource).mp
    refine lt_of_lt_of_eq hχsq ?_
    change p.b * (scale / source) = p.b * scale / source
    ring
  have hquot : p.χ₀ ^ 2 * source / scale < p.b :=
    (div_lt_iff₀ hscale).2 (by simpa [mul_comm] using hχsource)
  unfold strongMEntropyCoefficient
  dsimp [source, scale, factor, upow] at hquot ⊢
  have hdenEq :
      16 * (1 + betaTilde p.β * vStar) * p.μ =
        16 * p.μ * (1 + betaTilde p.β * vStar) := by ring
  rw [hdenEq] at hquot
  apply sub_pos.mpr
  convert hquot using 1
  ring
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A nonnegative differentiable energy satisfying `E' ≤ -c D`, with `c > 0`,
has a dissipation-small slice after every positive starting time. -/
theorem exists_late_dissipation_lt_of_nonnegative_energy
    {E D slope : ℝ → ℝ} {c T q : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hq : 0 < q)
    (hE : ∀ t, 0 < t → 0 ≤ E t)
    (hderiv : ∀ t, 0 < t → HasDerivAt E (slope t) t)
    (hdiss : ∀ t, 0 < t → slope t ≤ -c * D t) :
    ∃ t, T ≤ t ∧ D t < q := by
  by_contra hsmall
  push Not at hsmall
  have hcq : 0 < c * q := mul_pos hc hq
  let L : ℝ := E T / (c * q) + 1
  let b : ℝ := T + L
  let F : ℝ → ℝ := fun t => E t + c * q * t
  have hET : 0 ≤ E T := hE T hT
  have hL : 0 < L := by
    dsimp [L]
    have : 0 ≤ E T / (c * q) := div_nonneg hET hcq.le
    linarith
  have hTb : T ≤ b := by dsimp [b]; linarith
  have hb : 0 < b := lt_of_lt_of_le hT hTb
  have hFderiv : ∀ t, 0 < t →
      HasDerivAt F (slope t + c * q) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ => c * q * s) (c * q) t := by
      simpa using (hasDerivAt_id t).const_mul (c * q)
    exact (hderiv t ht).add hlin
  have hFcont : ContinuousOn F (Set.Icc T b) := by
    intro t ht
    exact (hFderiv t (lt_of_lt_of_le hT ht.1)).continuousAt.continuousWithinAt
  have hFdiff : DifferentiableOn ℝ F (Set.Ioo T b) := by
    intro t ht
    exact (hFderiv t (lt_trans hT ht.1)).differentiableAt.differentiableWithinAt
  have hFderiv_nonpos : ∀ t ∈ interior (Set.Icc T b), deriv F t ≤ 0 := by
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 < t := lt_trans hT ht.1
    rw [(hFderiv t ht0).deriv]
    have hD : q ≤ D t := hsmall t (le_of_lt ht.1)
    have hcD : c * q ≤ c * D t := mul_le_mul_of_nonneg_left hD hc.le
    linarith [hdiss t ht0]
  have hanti : AntitoneOn F (Set.Icc T b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hFcont
    · rw [interior_Icc]
      exact hFdiff
    · exact hFderiv_nonpos
  have hFb : F b ≤ F T :=
    hanti (Set.left_mem_Icc.mpr hTb) (Set.right_mem_Icc.mpr hTb) hTb
  have hcancel : c * q * (E T / (c * q)) = E T := by
    field_simp [hcq.ne']
  have hEb : E b ≤ -(c * q) := by
    dsimp [F, b, L] at hFb
    nlinarith [hcancel]
  have : E b < 0 := lt_of_le_of_lt hEb (neg_neg_of_pos hcq)
  exact (not_lt_of_ge (hE b hb)) this
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Topology Set MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The general-`m` entropy functional of every positive bounded global orbit
of the faithful equation has the proved classical derivative at every positive
time. -/
theorem intervalDomainM_strongMEntropy_hasDerivAt
    (p : CM2Params) {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    ∀ t, 0 < t →
      HasDerivAt
        (fun s => chemotaxisEntropyFunctional intervalDomain p.m uStar u s)
        (intervalDomain.integral (fun x =>
          chemotaxisEntropyIntegrand p.m uStar (u t x) *
            intervalDomain.timeDeriv u t x)) t := by
  intro t ht
  have hT : 0 < t + 1 := by linarith
  exact intervalDomainM_entropy_hasDerivAt
    (huv.classical (t + 1) hT) heq.u_pos ⟨ht, by linarith⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The exact general-`m` entropy derivative controls theta dissipation with
the concrete coefficient along every positive bounded global orbit. -/
theorem intervalDomainM_strongMEntropy_dissipative
    (p : CM2Params) (hm : 1 ≤ p.m)
    {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hrel : 2 * p.γ ≤ p.α + 1)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    ∀ t, 0 < t →
      intervalDomain.integral (fun x =>
          chemotaxisEntropyIntegrand p.m uStar (u t x) *
            intervalDomain.timeDeriv u t x) ≤
        -strongMEntropyCoefficient p uStar vStar *
          chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by
  intro t ht
  have hT : 0 < t + 1 := by linarith
  exact intervalDomainM_entropySlope_le_strongMCoefficient
    hm (huv.classical (t + 1) hT) ht (by linarith) heq hrel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- In the first strict general-`m` formula branch, theta dissipation is
arbitrarily small at arbitrarily late times along every positive bounded
global orbit of the faithful equation. -/
theorem intervalDomainM_strongM_exists_late_thetaDissipation_lt
    (p : CM2Params) (hm : 1 ≤ p.m)
    {uStar vStar : ℝ}
    (hb : 0 < p.b)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hrel : 2 * p.γ ≤ p.α + 1)
    (hχpos : 0 < p.χ₀)
    (hχ : p.χ₀ < chiStrong1Formula p uStar vStar)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    {T q : ℝ} (hT : 0 < T) (hq : 0 < q) :
    ∃ t, T ≤ t ∧
      chemotaxisThetaDissipation intervalDomain uStar p.α (u t) < q := by
  have hc : 0 < strongMEntropyCoefficient p uStar vStar :=
    strongMEntropyCoefficient_pos_of_chi_lt
      p hm hb heq.u_pos heq.v_nonneg hχpos hχ
  exact exists_late_dissipation_lt_of_nonnegative_energy
    (E := fun t => chemotaxisEntropyFunctional intervalDomain p.m uStar u t)
    (D := fun t => chemotaxisThetaDissipation intervalDomain uStar p.α (u t))
    (slope := fun t => intervalDomain.integral (fun x =>
      chemotaxisEntropyIntegrand p.m uStar (u t x) *
        intervalDomain.timeDeriv u t x))
    hc hT hq
    (fun t ht =>
      intervalDomain_chemotaxisEntropyFunctional_nonneg_of_inside_pos
        (by linarith : (1 / 2 : ℝ) ≤ p.m) heq.u_pos
        (fun x hx => huv.pos (t := t) (x := x) ht hx))
    (intervalDomainM_strongMEntropy_hasDerivAt p heq huv)
    (intervalDomainM_strongMEntropy_dissipative p hm heq hrel huv)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Every positive bounded global orbit of the faithful general-`m` equation
in the first strict formula branch enters every sup neighborhood of the
positive equilibrium at an arbitrarily late classical slice. -/
theorem intervalDomainM_strongM_exists_late_supClose
    (p : CM2Params) (hm : 1 ≤ p.m)
    {uStar vStar : ℝ}
    (hb : 0 < p.b)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hrel : 2 * p.γ ≤ p.α + 1)
    (hχpos : 0 < p.χ₀)
    (hχ : p.χ₀ < chiStrong1Formula p uStar vStar)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    (T : ℝ) {eps : ℝ} (heps : 0 < eps) :
    ∃ t, T ≤ t ∧ SupCloseToConstant intervalDomainM (u t) uStar eps :=
  intervalDomainM_exists_late_supClose_of_thetaDissipation
    p heq.u_pos huv
    (fun _T' _q hT' hq =>
      intervalDomainM_strongM_exists_late_thetaDissipation_lt
        p hm hb heq hrel hχpos hχ huv hT' hq)
    T heps
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Each of the four explicit strong-logistic formula branches lies below the
actual discrete critical spectrum on the unit interval.  Unlike the older
four-way-maximum wrapper, this proof case-splits on the branch and therefore
does not impose both unrelated exponent conditions at once. -/
theorem
    NonminimalGlobalStabilityFormulaCondition.linearlyStable_unitInterval
    (p : CM2Params) (ha : 0 < p.a) (hb : 0 < p.b) {M0 : ℝ}
    (h : NonminimalGlobalStabilityFormulaCondition p
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2 M0) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    LinearlyStable unitIntervalNeumannSpectrum p eq.1 eq.2 := by
  have hab : 0 < p.a ∧ 0 < p.b := ⟨ha, hb⟩
  rcases h with h1 | h2 | h3 | h4
  · exact
      positiveEquilibrium_linearlyStable_of_chi_lt_paperCriticalSensitivity_neumann
        unitIntervalNeumannSpectrum p
        unitIntervalNeumannSpectrum_hasNeumannSpectrum ha hb
        (lt_of_lt_of_le h1.2.2.2
          (chiStrong1Formula_le_paperCriticalSensitivity
            unitIntervalNeumannSpectrum p
            unitIntervalNeumannSpectrum_hasNeumannSpectrum
            hab h1.1 h1.2.1))
  · exact
      positiveEquilibrium_linearlyStable_of_chi_lt_paperCriticalSensitivity_neumann
        unitIntervalNeumannSpectrum p
        unitIntervalNeumannSpectrum_hasNeumannSpectrum ha hb
        (lt_of_lt_of_le h2.2.2.2.2
          (chiStrong2Formula_le_paperCriticalSensitivity
            unitIntervalNeumannSpectrum p
            unitIntervalNeumannSpectrum_hasNeumannSpectrum
            hab h2.1 h2.2.2.1))
  · have hαmγ : p.m + p.γ ≤ p.α + 1 := by
      have hif : 0 ≤ (if p.β = 0 then 0 else p.γ) := by
        by_cases hβ : p.β = 0
        · simp [hβ]
        · simp [hβ, p.hγ.le]
      exact le_trans (le_add_of_nonneg_right hif) h3.2.2.1
    exact
      positiveEquilibrium_linearlyStable_of_chi_lt_paperCriticalSensitivity_neumann
        unitIntervalNeumannSpectrum p
        unitIntervalNeumannSpectrum_hasNeumannSpectrum ha hb
        (lt_of_lt_of_le h3.2.2.2
          (chiStrong3Formula_le_paperCriticalSensitivity
            unitIntervalNeumannSpectrum p
            unitIntervalNeumannSpectrum_hasNeumannSpectrum
            hab h3.1 M0 hαmγ))
  · have hαmγ : p.m + p.γ ≤ p.α + 1 := by
      have hγ0 : 0 ≤ p.γ := p.hγ.le
      linarith [h4.2.2.2.1]
    exact
      positiveEquilibrium_linearlyStable_of_chi_lt_paperCriticalSensitivity_neumann
        unitIntervalNeumannSpectrum p
        unitIntervalNeumannSpectrum_hasNeumannSpectrum ha hb
        (lt_of_lt_of_le h4.2.2.2.2
          (chiStrong4Formula_le_paperCriticalSensitivity
            unitIntervalNeumannSpectrum p
            unitIntervalNeumannSpectrum_hasNeumannSpectrum
            hab h4.1 M0 hαmγ))
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The concrete interval supremum norm is nonnegative, without a separate
boundedness premise. -/
theorem intervalDomain_supNorm_nonneg
    (f : intervalDomainPoint → ℝ) :
    0 ≤ intervalDomain.supNorm f := by
  unfold intervalDomain intervalDomainSupNorm
  apply Real.sSup_nonneg
  intro y hy
  rcases hy with ⟨x, rfl⟩
  exact abs_nonneg _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- An eventual exponential bound in the concrete physical `C¹` gauge implies
uniform convergence of the `u` component in the primitive sup norm. -/
theorem intervalDomain_uniformConvergesInSup_of_eventualExponentialC1
    {u v : ℝ → intervalDomainPoint → ℝ}
    {uStar vStar C rate t₀ : ℝ}
    (hrate : 0 < rate)
    (hbound : EventualExponentialC1ConvergenceWith
      intervalDomain intervalDomainSectorialStabilityNorms
        u v uStar vStar C rate t₀) :
    UniformConvergesInSup intervalDomain u uStar := by
  have hnonneg : ∀ᶠ t : ℝ in atTop,
      0 ≤ intervalDomain.supNorm (fun x => u t x - uStar) :=
    Filter.Eventually.of_forall fun t => intervalDomain_supNorm_nonneg _
  have hupper : ∀ᶠ t : ℝ in atTop,
      intervalDomain.supNorm (fun x => u t x - uStar) ≤
        C * Real.exp (-rate * t) := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hb : intervalDomainSectorialC1Distance (fun x => u t x) (fun _ => uStar) +
        intervalDomainSectorialC1Distance (fun x => v t x) (fun _ => vStar) ≤
        C * Real.exp (-rate * t) := hbound t ht
    unfold intervalDomainSectorialC1Distance at hb
    have huGrad : 0 ≤ intervalDomain.supNorm
        (fun x => intervalDomain.gradNorm (fun y => u t y - uStar) x) :=
      intervalDomain_supNorm_nonneg _
    have hvValue : 0 ≤ intervalDomain.supNorm (fun x => v t x - vStar) :=
      intervalDomain_supNorm_nonneg _
    have hvGrad : 0 ≤ intervalDomain.supNorm
        (fun x => intervalDomain.gradNorm (fun y => v t y - vStar) x) :=
      intervalDomain_supNorm_nonneg _
    linarith
  have hmul : Tendsto (fun t : ℝ => rate * t) atTop atTop :=
    (Filter.tendsto_id.atTop_mul_const hrate).congr
      (fun t => mul_comm t rate)
  have hneg : Tendsto (fun t : ℝ => -(rate * t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hmul
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(rate * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hright : Tendsto
      (fun t : ℝ => C * Real.exp (-rate * t)) atTop (𝓝 0) := by
    convert tendsto_const_nhds.mul hexp using 1
    · ext t
      ring_nf
    · simp
  exact squeeze_zero' hnonneg hupper hright
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Nonnegativity of the elliptic signal gives the lower-boundedness input
needed by the liminf API. -/
theorem intervalDomain_infValue_v_isBoundedUnder_of_positiveGlobalBoundedSolution
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v) :
    IsBoundedUnder GE.ge atTop (fun t => intervalDomain.infValue (v t)) := by
  have hfloor : ∀ᶠ t in atTop, 0 ≤ intervalDomain.infValue (v t) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hT : 0 < t + 1 := by linarith
    have hsol := huv.classical (t + 1) hT
    change 0 ≤ sInf (Set.range (v t))
    apply le_csInf
    · exact ⟨v t ⟨0, ⟨by norm_num, by norm_num⟩⟩,
        ⟨⟨0, ⟨by norm_num, by norm_num⟩⟩, rfl⟩⟩
    · rintro y ⟨x, rfl⟩
      exact hsol.v_nonneg ht0 (by linarith) (x := x)
  exact isBoundedUnder_of_eventually_ge hfloor
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Under the half-logistic `chiBar` threshold, the actual-linear signal
lower value is strictly larger than `vABLowerFormula`. -/
theorem vABLowerFormula_lt_part2SignalLower
    (p : CM2Params) (hm : p.m = 1)
    (ha : 0 < p.a) (hb : 0 < p.b) (hβ : 1 ≤ p.β)
    (hχpos : 0 < p.χ₀)
    (hχbar : p.χ₀ < chiBarFormula p) :
    vABLowerFormula p <
      p.ν / p.μ * theorem21Part2LowerU p ^ p.γ := by
  have _ := hχpos
  let theta : ℝ := Theta_beta (p.β - 1)
  have htheta : 0 < theta := by
    exact Theta_beta_pos_of_nonneg (by linarith)
  have hχhalf : p.χ₀ < p.a / (2 * p.μ * theta) := by
    unfold chiBarFormula at hχbar
    rw [if_pos hm] at hχbar
    simpa [theta] using hχbar
  have hdenHalf : 0 < 2 * p.μ * theta :=
    mul_pos (mul_pos (by norm_num) p.hμ) htheta
  have htwoloss : p.χ₀ * (2 * p.μ * theta) < p.a :=
    (lt_div_iff₀ hdenHalf).mp hχhalf
  have hloss : p.χ₀ * p.μ * theta < p.a / 2 := by
    nlinarith
  let base0 : ℝ := p.a / (2 * p.b)
  let base1 : ℝ :=
    (p.a - p.χ₀ * p.μ * theta) / p.b
  have hbase0 : 0 < base0 := div_pos ha (mul_pos (by norm_num) hb)
  have hbase : base0 < base1 := by
    dsimp [base0, base1]
    rw [div_lt_div_iff₀ (mul_pos (by norm_num) hb) hb]
    nlinarith
  have hexp : 0 < 1 / p.α := one_div_pos.mpr p.hα
  have hroot : base0 ^ (1 / p.α) < base1 ^ (1 / p.α) :=
    Real.rpow_lt_rpow hbase0.le hbase hexp
  have hrootGamma :
      (base0 ^ (1 / p.α)) ^ p.γ <
        (base1 ^ (1 / p.α)) ^ p.γ :=
    Real.rpow_lt_rpow (Real.rpow_nonneg hbase0.le _) hroot p.hγ
  have hscale : 0 < p.ν / p.μ := div_pos p.hν p.hμ
  have hscaled := mul_lt_mul_of_pos_left hrootGamma hscale
  have hbasePow :
      base0 ^ (p.γ / p.α) = (base0 ^ (1 / p.α)) ^ p.γ := by
    rw [← Real.rpow_mul hbase0.le]
    congr 1
    field_simp [p.hα.ne']
  have hlowerRoot : theorem21Part2LowerU p = base1 ^ (1 / p.α) := by
    simp [theorem21Part2LowerU, base1, theta]
  unfold vABLowerFormula
  rw [if_pos hm, hbasePow, hlowerRoot]
  exact hscaled
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The half-logistic `chiBar` threshold alone yields the concrete eventual
pointwise signal floor.  This is the common persistence input for the second
and fourth strict formula branches. -/
theorem intervalDomain_eventually_vABLower_of_chi_lt_chiBar
    (p : CM2Params) (hm : p.m = 1)
    (ha : 0 < p.a) (hb : 0 < p.b) (hβ : 1 ≤ p.β)
    (hχpos : 0 < p.χ₀)
    (hχbar : p.χ₀ < chiBarFormula p)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v) :
    ∀ᶠ t in atTop, ∀ x : intervalDomainPoint,
      vABLowerFormula p ≤ v t x := by
  let theta : ℝ := Theta_beta (p.β - 1)
  have htheta : 0 < theta :=
    Theta_beta_pos_of_nonneg (by linarith)
  have hχhalf : p.χ₀ < p.a / (2 * p.μ * theta) := by
    unfold chiBarFormula at hχbar
    rw [if_pos hm] at hχbar
    simpa [theta] using hχbar
  have hden : 0 < p.μ * theta := mul_pos p.hμ htheta
  have hχpersistence : p.χ₀ < p.a / (p.μ * theta) := by
    have hmul : p.χ₀ * (2 * (p.μ * theta)) < p.a := by
      have hden2 : 0 < 2 * p.μ * theta :=
        mul_pos (mul_pos (by norm_num) p.hμ) htheta
      have := (lt_div_iff₀ hden2).mp hχhalf
      simpa [mul_assoc] using this
    apply (lt_div_iff₀ hden).2
    nlinarith [mul_pos hχpos hden]
  have hvlim :=
    (intervalDomain_part2_liminfUV
      ha hb hχpos hm hβ (by simpa [theta] using hχpersistence)
      huv (by norm_num : 0 < (1 : ℝ))).2
  have hvstrict : vABLowerFormula p < liminfInfValue intervalDomain v :=
    (vABLowerFormula_lt_part2SignalLower
      p hm ha hb hβ hχpos hχbar).trans_le hvlim
  have hevInf : ∀ᶠ t in atTop,
      vABLowerFormula p < intervalDomain.infValue (v t) :=
    eventually_lt_of_lt_liminf hvstrict
      (intervalDomain_infValue_v_isBoundedUnder_of_positiveGlobalBoundedSolution huv)
  have hvABpos : 0 < vABLowerFormula p :=
    vABLowerFormula_pos p ha hb (by rw [hm])
  exact intervalDomain_eventually_pointwise_lower_of_eventuallyLowerBound
    ⟨hvABpos, hevInf.mono (fun _ ht => ht.le)⟩
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Entropy basin entry followed by the proved faithful general-`m` weak-sup
Stage-B theorem: eventual exponential `C¹` convergence for every positive
bounded global orbit in the first strict formula branch. -/
theorem intervalDomainM_strongM_eventualC1
    (p : CM2Params) (hm : 1 ≤ p.m)
    {uStar vStar : ℝ}
    (ha : 0 < p.a) (hb : 0 < p.b)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hrel : 2 * p.γ ≤ p.α + 1)
    (hχpos : 0 < p.χ₀)
    (hχ : p.χ₀ < chiStrong1Formula p uStar vStar)
    (hstable : LinearlyStable unitIntervalNeumannSpectrum p uStar vStar)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
      EventualExponentialC1ConvergenceWith
        intervalDomainM intervalDomainMSectorialStabilityNorms
          u v uStar vStar C rate t₀ :=
  intervalDomainM_eventualC1_of_lateSupClose p ha heq hstable huv
    (fun _eps heps =>
      intervalDomainM_strongM_exists_late_supClose
        p hm hb heq hrel hχpos hχ huv 1 heps)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- An eventual exponential bound in the faithful `C¹` gauge implies uniform
sup convergence of the `u` component, on the faithful domain. -/
theorem intervalDomainM_uniformConvergesInSup_of_eventualExponentialC1
    {u v : ℝ → intervalDomainPoint → ℝ}
    {uStar vStar C rate t₀ : ℝ}
    (hrate : 0 < rate)
    (hbound : EventualExponentialC1ConvergenceWith
      intervalDomainM intervalDomainMSectorialStabilityNorms
        u v uStar vStar C rate t₀) :
    UniformConvergesInSup intervalDomainM u uStar := by
  have hbound' : EventualExponentialC1ConvergenceWith
      intervalDomain intervalDomainSectorialStabilityNorms
        u v uStar vStar C rate t₀ := by
    intro t ht
    have hb := hbound t ht
    exact hb
  have hconv :=
    intervalDomain_uniformConvergesInSup_of_eventualExponentialC1
      hrate hbound'
  exact hconv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Unconditional first formula branch of faithful eventual Theorem 2.4 on
the general-`m` unit-interval equation.  No `p.m = 1` hypothesis. -/
theorem intervalDomainM_eventuallyGloballyExponentiallyStableNonminimal_strong1
    (p : CM2Params)
    (ha : 0 < p.a) (hb : 0 < p.b)
    (hmge : 1 ≤ p.m)
    (hrel : 2 * p.γ ≤ p.α + 1)
    (hχpos : 0 < p.χ₀)
    (hχ : p.χ₀ < chiStrong1Formula p
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    EventuallyGloballyExponentiallyStableNonminimal intervalDomainM p
      intervalDomainMSectorialStabilityNorms eq.1 eq.2 := by
  let eq := positiveEquilibrium p ⟨ha, hb⟩
  have heq : Paper3ConstantEquilibrium p eq.1 eq.2 := by
    simpa [eq] using paper3ConstantEquilibrium_positive p ha hb
  have hcond : NonminimalGlobalStabilityFormulaCondition p eq.1 eq.2 0 :=
    Or.inl ⟨hmge, hrel, hχpos, by simpa [eq] using hχ⟩
  have hstable : LinearlyStable unitIntervalNeumannSpectrum p eq.1 eq.2 := by
    simpa [eq] using hcond.linearlyStable_unitInterval p ha hb
  have hproduce : ∀ u v : ℝ → intervalDomainPoint → ℝ,
      PositiveGlobalBoundedSolution intervalDomainM p u v →
      ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
        EventualExponentialC1ConvergenceWith intervalDomainM
          intervalDomainMSectorialStabilityNorms u v eq.1 eq.2 C rate t₀ := by
    intro u v huv
    exact intervalDomainM_strongM_eventualC1 p hmge ha hb heq hrel hχpos
      (by simpa [eq] using hχ) hstable huv
  refine ⟨?_, hproduce⟩
  intro u v huv
  obtain ⟨C, hC, rate, hrate, t₀, ht₀, hbound⟩ := hproduce u v huv
  exact intervalDomainM_uniformConvergesInSup_of_eventualExponentialC1
    hrate hbound
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Late-slice version of the nonnegative-energy argument: the dissipation
inequality is only required from the supplied starting time onward. -/
theorem exists_late_dissipation_lt_of_nonnegative_energy_on_Ici
    {E D slope : ℝ → ℝ} {c T q : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hq : 0 < q)
    (hE : ∀ t, 0 < t → 0 ≤ E t)
    (hderiv : ∀ t, 0 < t → HasDerivAt E (slope t) t)
    (hdiss : ∀ t, T ≤ t → slope t ≤ -c * D t) :
    ∃ t, T ≤ t ∧ D t < q := by
  by_contra hsmall
  push Not at hsmall
  have hcq : 0 < c * q := mul_pos hc hq
  let L : ℝ := E T / (c * q) + 1
  let b : ℝ := T + L
  let F : ℝ → ℝ := fun t => E t + c * q * t
  have hET : 0 ≤ E T := hE T hT
  have hL : 0 < L := by
    dsimp [L]
    have : 0 ≤ E T / (c * q) := div_nonneg hET hcq.le
    linarith
  have hTb : T ≤ b := by dsimp [b]; linarith
  have hb : 0 < b := lt_of_lt_of_le hT hTb
  have hFderiv : ∀ t, 0 < t → HasDerivAt F (slope t + c * q) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ => c * q * s) (c * q) t := by
      simpa using (hasDerivAt_id t).const_mul (c * q)
    exact (hderiv t ht).add hlin
  have hFcont : ContinuousOn F (Set.Icc T b) := by
    intro t ht
    exact (hFderiv t (lt_of_lt_of_le hT ht.1)).continuousAt.continuousWithinAt
  have hFdiff : DifferentiableOn ℝ F (Set.Ioo T b) := by
    intro t ht
    exact (hFderiv t (lt_trans hT ht.1)).differentiableAt.differentiableWithinAt
  have hFderiv_nonpos : ∀ t ∈ interior (Set.Icc T b), deriv F t ≤ 0 := by
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 < t := lt_trans hT ht.1
    rw [(hFderiv t ht0).deriv]
    have hD : q ≤ D t := hsmall t ht.1.le
    have hcD : c * q ≤ c * D t := mul_le_mul_of_nonneg_left hD hc.le
    linarith [hdiss t ht.1.le]
  have hanti : AntitoneOn F (Set.Icc T b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hFcont
    · rw [interior_Icc]
      exact hFdiff
    · exact hFderiv_nonpos
  have hFb : F b ≤ F T :=
    hanti (Set.left_mem_Icc.mpr hTb) (Set.right_mem_Icc.mpr hTb) hTb
  have hcancel : c * q * (E T / (c * q)) = E T := by
    field_simp [hcq.ne']
  have hEb : E b ≤ -(c * q) := by
    dsimp [F, b, L] at hFb
    nlinarith [hcancel]
  exact (not_lt_of_ge (hE b hb))
    (lt_of_le_of_lt hEb (neg_neg_of_pos hcq))
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A faithful `intervalDomainM` classical solution is a legacy
`intervalDomain` classical solution on the explicit `m = 1` slice — the
converse of `isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one`. -/
theorem isPaper2ClassicalSolution_of_intervalDomainM_of_m_eq_one
    (p : CM2Params) (hm : p.m = 1) {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution
      intervalDomainM p T u v) :
    Chemotaxis.Paper2.IsPaper2ClassicalSolution
      intervalDomain p T u v := by
  open Chemotaxis.Paper2 in
  refine IsPaper2ClassicalSolution.of_components
    hsol.T_pos ?_ ?_ ?_ ?_ ?_ ?_
  · exact hsol.regularity
  · intro t x ht0 htT
    exact hsol.u_pos_prime ht0 htT
  · intro t x ht0 htT
    exact hsol.v_nonneg ht0 htT
  · intro t x ht0 htT hx
    have h := hsol.pde_u ht0 htT hx
    change
      intervalDomainM.timeDeriv u t x =
        intervalDomainM.laplacian (u t) x -
          p.χ₀ * intervalDomainM.chemotaxisDiv p (u t) (v t) x +
            u t x * (p.a - p.b * u t x ^ p.α) at h
    change
      intervalDomain.timeDeriv u t x =
        intervalDomain.laplacian (u t) x -
          p.χ₀ * intervalDomain.chemotaxisDiv p (u t) (v t) x +
            u t x * (p.a - p.b * u t x ^ p.α)
    change
      deriv (fun s : ℝ => u s x) t =
        intervalDomainLaplacian (u t) x -
          p.χ₀ * intervalDomainChemotaxisDiv p (u t) (v t) x +
            u t x * (p.a - p.b * u t x ^ p.α)
    erw [← intervalDomainChemotaxisDivM_eq_of_m_eq_one p hm]
    exact h
  · intro t x ht0 htT hx
    exact hsol.pde_v ht0 htT hx
  · intro t x ht0 htT hx
    exact hsol.neumann ht0 htT hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Positive bounded global faithful orbits transfer to the legacy domain on
the `m = 1` slice. -/
theorem positiveGlobalBoundedSolution_of_intervalDomainM_of_m_eq_one
    (p : CM2Params) (hm : p.m = 1)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    PositiveGlobalBoundedSolution intervalDomain p u v := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    exact isPaper2ClassicalSolution_of_intervalDomainM_of_m_eq_one
      p hm (huv.classical T hT)
  · exact huv.bounded
  · exact fun t x ht hx => huv.pos (t := t) (x := x) ht hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- For `m > 1` under the half-logistic `chiBar` threshold, the faithful
Theorem 2.1(3) signal level dominates `vABLowerFormula` (non-strictly; the two
coincide when `a ≥ 2b` saturates both clamps). -/
theorem vABLowerFormula_le_part3Signal
    (p : CM2Params) (ha : 0 < p.a) (hb : 0 < p.b)
    (hmgt : 1 < p.m) (hβ : 1 ≤ p.β)
    (hχpos : 0 < p.χ₀)
    (hχbar : p.χ₀ < chiBarFormula p) :
    vABLowerFormula p ≤
      p.ν / p.μ * theorem21Part3LowerU p ^ p.γ := by
  have hm_ne : p.m ≠ 1 := ne_of_gt hmgt
  have htheta : 0 < Theta_beta (p.β - 1) :=
    Theta_beta_pos_of_nonneg (by linarith)
  have hχμθ : p.χ₀ * p.μ * Theta_beta (p.β - 1) < p.b := by
    unfold chiBarFormula at hχbar
    rw [if_neg hm_ne] at hχbar
    have hden : 0 < p.μ * Theta_beta (p.β - 1) := mul_pos p.hμ htheta
    have hmul := (lt_div_iff₀ hden).mp hχbar
    calc p.χ₀ * p.μ * Theta_beta (p.β - 1) =
        p.χ₀ * (p.μ * Theta_beta (p.β - 1)) := by ring
      _ < p.b := hmul
  have hdenX : 0 < p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1) := by
    have : 0 < p.χ₀ * p.μ * Theta_beta (p.β - 1) :=
      mul_pos (mul_pos hχpos p.hμ) htheta
    linarith
  have hYpos : 0 < p.a / (2 * p.b) := div_pos ha (by linarith)
  have hYX : p.a / (2 * p.b) ≤
      p.a / (p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1)) :=
    div_le_div_of_nonneg_left ha.le hdenX (by linarith)
  have hEpos : 0 < max (1 / (p.m - 1)) (1 / p.α) :=
    lt_of_lt_of_le (div_pos one_pos p.hα) (le_max_right _ _)
  have hinner :
      min 1 ((p.a / (2 * p.b)) ^ max (1 / (p.m - 1)) (1 / p.α)) ≤
        (min 1 (p.a / (p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1)))) ^
          max (1 / (p.m - 1)) (1 / p.α) := by
    rcases le_or_gt 1 (p.a / (p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1)))
      with hX1 | hX1
    · rw [min_eq_left hX1, Real.one_rpow]
      exact min_le_left _ _
    · rw [min_eq_right hX1.le]
      calc
        min 1 ((p.a / (2 * p.b)) ^ max (1 / (p.m - 1)) (1 / p.α)) ≤
            (p.a / (2 * p.b)) ^ max (1 / (p.m - 1)) (1 / p.α) :=
          min_le_right _ _
        _ ≤ (p.a / (p.b + p.χ₀ * p.μ * Theta_beta (p.β - 1))) ^
              max (1 / (p.m - 1)) (1 / p.α) :=
          Real.rpow_le_rpow hYpos.le hYX hEpos.le
  have hminNonneg :
      0 ≤ min 1 ((p.a / (2 * p.b)) ^ max (1 / (p.m - 1)) (1 / p.α)) :=
    le_min (by norm_num) (Real.rpow_nonneg hYpos.le _)
  unfold vABLowerFormula theorem21Part3LowerU
  rw [if_neg hm_ne]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hminNonneg hinner p.hγ.le)
    (div_nonneg p.hν.le p.hμ.le)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Nonnegativity of the faithful elliptic signal supplies the
lower-boundedness input for the liminf API. -/
theorem intervalDomainM_infValue_v_isBoundedUnder
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    IsBoundedUnder GE.ge atTop
      (fun t => intervalDomainM.infValue (v t)) := by
  have hfloor : ∀ᶠ t in atTop, 0 ≤ intervalDomainM.infValue (v t) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hT : 0 < t + 1 := by linarith
    have hsol := huv.classical (t + 1) hT
    change 0 ≤ sInf (Set.range (v t))
    apply le_csInf
    · exact ⟨v t ⟨0, ⟨by norm_num, by norm_num⟩⟩,
        ⟨⟨0, ⟨by norm_num, by norm_num⟩⟩, rfl⟩⟩
    · rintro y ⟨x, rfl⟩
      exact hsol.v_nonneg ht0 (by linarith) (x := x)
  exact isBoundedUnder_of_eventually_ge hfloor
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Eventual pointwise signal floor for faithful general-`m` orbits: any level
strictly below `vABLowerFormula` (or any nonpositive level) is eventually a
pointwise lower barrier for the signal.  The `m = 1` slice goes through the
model bridge and the committed legacy persistence; the `m > 1` slice uses the
committed faithful Theorem 2.1(3). -/
theorem intervalDomainM_strong2_eventually_floor
    (p : CM2Params) (ha : 0 < p.a) (hb : 0 < p.b)
    (hm : 1 ≤ p.m) (hβ : 1 ≤ p.β)
    (hχpos : 0 < p.χ₀)
    (hχbar : p.χ₀ < chiBarFormula p)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    {floor : ℝ}
    (hfloorlt : floor ≤ 0 ∨ floor < vABLowerFormula p) :
    ∀ᶠ t in atTop, ∀ x : intervalDomainPoint, floor ≤ v t x := by
  by_cases hf0 : floor ≤ 0
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht x
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    have hsol := huv.classical (t + 1) (by linarith)
    exact hf0.trans (hsol.v_nonneg ht0 (by linarith))
  have hflt : floor < vABLowerFormula p := by
    rcases hfloorlt with h | h
    · exact absurd h hf0
    · exact h
  rcases eq_or_lt_of_le hm with hm1 | hmgt
  · have huv' := positiveGlobalBoundedSolution_of_intervalDomainM_of_m_eq_one
      p hm1.symm huv
    have hev := intervalDomain_eventually_vABLower_of_chi_lt_chiBar
      p hm1.symm ha hb hβ hχpos hχbar huv'
    filter_upwards [hev] with t ht x
    exact hflt.le.trans (ht x)
  · have hpart3 := intervalDomainM_part3_liminfUV
      ha hb hχpos hmgt hβ huv (T0 := 1) one_pos
    have hsig := vABLowerFormula_le_part3Signal p ha hb hmgt hβ hχpos hχbar
    have hlim : floor < liminfInfValue intervalDomainM v :=
      lt_of_lt_of_le hflt (hsig.trans hpart3.2)
    have hevInf : ∀ᶠ t in atTop,
        floor < intervalDomainM.infValue (v t) :=
      eventually_lt_of_lt_liminf hlim
        (intervalDomainM_infValue_v_isBoundedUnder huv)
    filter_upwards [hevInf, eventually_ge_atTop (1 : ℝ)] with t htInf ht x
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    have hsol := huv.classical (t + 1) (by linarith)
    have hBdd : BddBelow (Set.range (v t)) := by
      refine ⟨0, ?_⟩
      rintro y ⟨z, rfl⟩
      exact hsol.v_nonneg ht0 (by linarith)
    have hle : intervalDomainM.infValue (v t) ≤ v t x :=
      csInf_le hBdd ⟨x, rfl⟩
    linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Every positive bounded global faithful orbit in branch two has arbitrarily
late small theta-dissipation slices. -/
theorem intervalDomainM_strong2_exists_late_thetaDissipation_lt
    (p : CM2Params)
    (ha : 0 < p.a) (hb : 0 < p.b)
    (hm : 1 ≤ p.m) (hβ : 1 ≤ p.β)
    (hrel : 2 * p.γ ≤ p.α + 1)
    (hχpos : 0 < p.χ₀)
    (hχ : p.χ₀ < chiStrong2Formula p
      (positiveEquilibrium p ⟨ha, hb⟩).1)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    {T q : ℝ} (hq : 0 < q) :
    ∃ t, T ≤ t ∧
      chemotaxisThetaDissipation intervalDomain
        (positiveEquilibrium p ⟨ha, hb⟩).1 p.α (u t) < q := by
  set uStar := (positiveEquilibrium p ⟨ha, hb⟩).1 with huStarDef
  set vStar := (positiveEquilibrium p ⟨ha, hb⟩).2 with hvStarDef
  have heq : Paper3ConstantEquilibrium p uStar vStar := by
    simpa [huStarDef, hvStarDef] using
      paper3ConstantEquilibrium_positive p ha hb
  obtain ⟨floor, hfloor0, hfloorlt, hcpos⟩ :=
    strong2MFloorCoefficient_exists_floor p hb hm hβ heq.u_pos
      (vABLowerFormula_pos p ha hb hm).le hχpos hχ
  have hevFloor := intervalDomainM_strong2_eventually_floor
    p ha hb hm hβ hχpos
    (chi_lt_chiBarFormula_of_lt_chiStrong2Formula p hχ) huv hfloorlt
  rcases eventually_atTop.1 hevFloor with ⟨Tv, hTv⟩
  set Tbase : ℝ := max (max T Tv) 1 with hTbaseDef
  have hTbase : 0 < Tbase :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hTle : T ≤ Tbase :=
    (le_max_left T Tv).trans (le_max_left (max T Tv) 1)
  have hTvle : Tv ≤ Tbase :=
    (le_max_right T Tv).trans (le_max_left (max T Tv) 1)
  obtain ⟨t, htbase, htSmall⟩ :=
    exists_late_dissipation_lt_of_nonnegative_energy_on_Ici
      (E := fun s => chemotaxisEntropyFunctional intervalDomain p.m uStar u s)
      (D := fun s => chemotaxisThetaDissipation intervalDomain uStar p.α (u s))
      (slope := fun s => intervalDomain.integral (fun x =>
        chemotaxisEntropyIntegrand p.m uStar (u s x) *
          intervalDomain.timeDeriv u s x))
      hcpos hTbase hq
      (fun s hs =>
        intervalDomain_chemotaxisEntropyFunctional_nonneg_of_inside_pos
          (by linarith : (1 / 2 : ℝ) ≤ p.m) heq.u_pos
          (fun x hx => huv.pos (t := s) (x := x) hs hx))
      (intervalDomainM_strongMEntropy_hasDerivAt p heq huv)
      (fun s hs => by
        have hs0 : 0 < s := lt_of_lt_of_le hTbase hs
        have hH : 0 < s + 1 := by linarith
        exact intervalDomainM_entropySlope_le_strong2MFloorCoefficient
          hm (huv.classical (s + 1) hH) hs0 (by linarith) heq hrel
          hfloor0 (hTv s (hTvle.trans hs)))
  exact ⟨t, hTle.trans htbase, htSmall⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Unconditional second formula branch of faithful eventual Theorem 2.4 on
the general-`m` unit-interval equation.  No `p.m = 1` hypothesis. -/
theorem intervalDomainM_eventuallyGloballyExponentiallyStableNonminimal_strong2
    (p : CM2Params)
    (ha : 0 < p.a) (hb : 0 < p.b)
    (hmge : 1 ≤ p.m) (hβ : 1 ≤ p.β)
    (hrel : 2 * p.γ ≤ p.α + 1)
    (hχpos : 0 < p.χ₀)
    (hχ : p.χ₀ < chiStrong2Formula p
      (positiveEquilibrium p ⟨ha, hb⟩).1) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    EventuallyGloballyExponentiallyStableNonminimal intervalDomainM p
      intervalDomainMSectorialStabilityNorms eq.1 eq.2 := by
  let eq := positiveEquilibrium p ⟨ha, hb⟩
  have heq : Paper3ConstantEquilibrium p eq.1 eq.2 := by
    simpa [eq] using paper3ConstantEquilibrium_positive p ha hb
  have hcond : NonminimalGlobalStabilityFormulaCondition p eq.1 eq.2 0 :=
    Or.inr (Or.inl ⟨hmge, hβ, hrel, hχpos, by simpa [eq] using hχ⟩)
  have hstable : LinearlyStable unitIntervalNeumannSpectrum p eq.1 eq.2 := by
    simpa [eq] using hcond.linearlyStable_unitInterval p ha hb
  have hproduce : ∀ u v : ℝ → intervalDomainPoint → ℝ,
      PositiveGlobalBoundedSolution intervalDomainM p u v →
      ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
        EventualExponentialC1ConvergenceWith intervalDomainM
          intervalDomainMSectorialStabilityNorms u v eq.1 eq.2 C rate t₀ := by
    intro u v huv
    refine intervalDomainM_eventualC1_of_lateSupClose p ha heq hstable huv ?_
    intro eps heps
    refine intervalDomainM_exists_late_supClose_of_thetaDissipation
      p heq.u_pos huv ?_ 1 heps
    intro T' q _hT' hq
    exact intervalDomainM_strong2_exists_late_thetaDissipation_lt
      p ha hb hmge hβ hrel hχpos (by simpa [eq] using hχ) huv hq
  refine ⟨?_, hproduce⟩
  intro u v huv
  obtain ⟨C, hC, rate, hrate, t₀, ht₀, hbound⟩ := hproduce u v huv
  exact intervalDomainM_uniformConvergesInSup_of_eventualExponentialC1
    hrate hbound
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The ordinary strong-three clamped logarithmic gap converges to zero for
every positive global bounded orbit. -/
theorem intervalDomainM_rectangleLogGap_tendsto_zero_strong3
    (p : CM2Params) (hm : 1 ≤ p.m)
    (ha : 0 < p.a) (hb : 0 < p.b)
    (hγ : 1 ≤ p.γ)
    (hrel : p.α + 1 ≥ p.m + p.γ +
      (if p.β = 0 then 0 else p.γ))
    (hχpos : 0 < p.χ₀)
    (hχ : p.χ₀ < chiStrong3Formula p
      (unitIntervalNormalizedResolverGradientConstant p)
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    Tendsto
      (intervalDomain_rectangleLogGap
        (positiveEquilibrium p ⟨ha, hb⟩).1 u)
      atTop (nhds 0) := by
  have hweights : ∀ t : ℝ, 1 ≤ t → ∀ y ∈ Icc (0 : ℝ) 1,
      (1 + intervalDomainLift (v t) y) ^ (-p.β) ≤ 1 ∧
        (1 + intervalDomainLift (v t) y) ^ (-p.β - 1) ≤ 1 := by
    intro t ht y hy
    let T := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have hv : 0 ≤ intervalDomainLift (v t) y := by
      rw [intervalDomainLift, dif_pos hy]
      exact (huv.classical T hT).v_nonneg
        (lt_of_lt_of_le zero_lt_one ht) (by dsimp [T]; linarith)
    have hbase : 1 ≤ 1 + intervalDomainLift (v t) y := by linarith
    exact ⟨
      Real.rpow_le_one_of_one_le_of_nonpos hbase (neg_nonpos.mpr p.hβ),
      Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith [p.hβ])⟩
  exact intervalDomainM_rectangleLogGap_tendsto_zero_of_weighted_strong3
    p hm ha hb hγ hrel 1 1 zero_lt_one zero_le_one hχpos.le
      (by simpa using hχpos) (by simpa using hχ) huv hweights
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The physical sup distance to the equilibrium is squeezed by an explicit
continuous function of the clamped logarithmic gap. -/
theorem intervalDomainM_supNorm_sub_equilibrium_le_logGapEnvelope
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    0 ≤ intervalDomainM.supNorm (fun x => u t x - uStar) ∧
      intervalDomainM.supNorm (fun x => u t x - uStar) ≤
        uStar *
          (Real.exp (intervalDomain_rectangleLogGap uStar u t) -
            Real.exp (-intervalDomain_rectangleLogGap uStar u t)) := by
  let U := intervalDomain_clampedUpper uStar u t
  let L := intervalDomain_clampedLower uStar u t
  let G := intervalDomain_rectangleLogGap uStar u t
  have hL : 0 < L := intervalDomainM_clampedLower_pos huStar hsol ht
  have hLu : L ≤ uStar :=
    (intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
      uStar u t).1
  have huU : uStar ≤ U :=
    (intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
      uStar u t).2
  have hU : 0 < U := huStar.trans_le huU
  have hpoint : ∀ x : intervalDomainPoint, |u t x - uStar| ≤ U - L := by
    intro x
    have hx := intervalDomainM_equilibriumChoiceValue_mem_clamped
      (uStar := uStar) hsol ht (Sum.inr x)
    simp only [intervalDomain_equilibriumChoiceValue_inr] at hx
    rw [abs_le]
    constructor <;> linarith
  have hsup : intervalDomainM.supNorm (fun x => u t x - uStar) ≤ U - L :=
    intervalDomain_supNorm_le_of_pointwise_abs_le hpoint
  have hsup0 : 0 ≤ intervalDomainM.supNorm (fun x => u t x - uStar) :=
    intervalDomain_supNorm_nonneg_of_pointwise_abs_bounded hpoint
  have hG : G = Real.log U - Real.log L := by
    rfl
  have hexpG : Real.exp G = U / L := by
    rw [hG, Real.exp_sub, Real.exp_log hU, Real.exp_log hL]
  have hexpNegG : Real.exp (-G) = L / U := by
    rw [hG]
    have hneg : -(Real.log U - Real.log L) =
        Real.log L - Real.log U := by ring
    rw [hneg, Real.exp_sub, Real.exp_log hL, Real.exp_log hU]
  have hUeq : U = L * Real.exp G := by
    rw [hexpG]
    field_simp [hL.ne']
  have hLeq : L = U * Real.exp (-G) := by
    rw [hexpNegG]
    field_simp [hU.ne']
  have hUupper : U ≤ uStar * Real.exp G := by
    rw [hUeq]
    exact mul_le_mul_of_nonneg_right hLu (Real.exp_pos _).le
  have hLlower : uStar * Real.exp (-G) ≤ L := by
    rw [hLeq]
    exact mul_le_mul_of_nonneg_right huU (Real.exp_pos _).le
  have henvelope : U - L ≤
      uStar * (Real.exp G - Real.exp (-G)) := by
    nlinarith
  exact ⟨hsup0, hsup.trans henvelope⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Vanishing of the clamped logarithmic gap implies uniform convergence of
the population component, with no compactness package. -/
theorem intervalDomainM_uniformConvergesInSup_of_rectangleLogGap
    (p : CM2Params) {uStar : ℝ} (huStar : 0 < uStar)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    (hgap : Tendsto (intervalDomain_rectangleLogGap uStar u)
      atTop (nhds 0)) :
    UniformConvergesInSup intervalDomainM u uStar := by
  let G := intervalDomain_rectangleLogGap uStar u
  let B : ℝ → ℝ := fun t =>
    uStar * (Real.exp (G t) - Real.exp (-G t))
  have hexpG : Tendsto (fun t => Real.exp (G t)) atTop (nhds 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp hgap
    have hsimpa := h; simp only [Real.exp_zero, G] at hsimpa ⊢; exact hsimpa
  have hexpNegG : Tendsto (fun t => Real.exp (-G t)) atTop (nhds 1) := by
    have hneg : Tendsto (fun t => -G t) atTop (nhds 0) := by
      simpa [G] using hgap.neg
    have h := Real.continuous_exp.continuousAt.tendsto.comp hneg
    have hsimpa := h; simp only [Real.exp_zero] at hsimpa ⊢; exact hsimpa
  have hB : Tendsto B atTop (nhds 0) := by
    have hconst : Tendsto (fun _ : ℝ => uStar) atTop (nhds uStar) :=
      tendsto_const_nhds
    have h := hconst.mul (hexpG.sub hexpNegG)
    simpa [B] using h
  have hbounds : ∀ᶠ t : ℝ in atTop,
      0 ≤ intervalDomainM.supNorm (fun x => u t x - uStar) ∧
        intervalDomainM.supNorm (fun x => u t x - uStar) ≤ B t := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    let T := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t ∈ Ioo (0 : ℝ) T := by
      exact ⟨lt_of_lt_of_le zero_lt_one ht, by
        dsimp [T]
        exact lt_add_one t⟩
    simpa [B, G] using
      intervalDomainM_supNorm_sub_equilibrium_le_logGapEnvelope
        huStar (huv.classical T hT) htT
  unfold UniformConvergesInSup
  exact squeeze_zero' (hbounds.mono fun _ h => h.1)
    (hbounds.mono fun _ h => h.2) hB
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The rectangle route converts qualitative global attraction into eventual
exponential `C¹` stability on the faithful general-`m` domain. -/
theorem intervalDomainM_eventualGlobal_of_globallyAsymptotic
    (p : CM2Params) {uStar vStar : ℝ}
    (ha : 0 < p.a)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hstable : LinearlyStable unitIntervalNeumannSpectrum p uStar vStar)
    (hglobal : GloballyAsymptoticallyStableNonminimal intervalDomainM p uStar vStar) :
    EventuallyGloballyExponentiallyStableNonminimal intervalDomainM p
      intervalDomainMSectorialStabilityNorms uStar vStar := by
  refine ⟨hglobal, ?_⟩
  intro u v huv
  have hconv : UniformConvergesInSup intervalDomainM u uStar := hglobal u v huv
  refine intervalDomainM_eventualC1_of_lateSupClose p ha heq hstable huv ?_
  intro eps heps
  rw [UniformConvergesInSup, Metric.tendsto_atTop] at hconv
  obtain ⟨N, hN⟩ := hconv eps heps
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  have h := hN (max N 1) (le_max_left _ _)
  rw [Real.dist_eq, sub_zero] at h
  change intervalDomainM.supNorm (fun x => u (max N 1) x - uStar) < eps
  exact (le_abs_self _).trans_lt h
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Concrete qualitative global-attractor producer for the third formula
branch, faithful general-`m`.  Strictly attractive sensitivity is the
rectangle argument; the neutral/repulsive case `χ₀ ≤ 0` is the supplied
frontier. -/
theorem intervalDomainM_strong3_globallyAsymptoticallyStableNonminimal
    (p : CM2Params) (hm : 1 ≤ p.m)
    (ha : 0 < p.a) (hb : 0 < p.b)
    (hγ : 1 ≤ p.γ)
    (hrel : p.α + 1 ≥ p.m + p.γ + (if p.β = 0 then 0 else p.γ))
    (hχ : p.χ₀ < chiStrong3Formula p
      (unitIntervalNormalizedResolverGradientConstant p)
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2)
    (hchiNonpos : p.χ₀ ≤ 0 →
      GloballyAsymptoticallyStableNonminimal intervalDomainM p
        (positiveEquilibrium p ⟨ha, hb⟩).1
        (positiveEquilibrium p ⟨ha, hb⟩).2) :
    GloballyAsymptoticallyStableNonminimal intervalDomainM p
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2 := by
  by_cases hχnonpos : p.χ₀ ≤ 0
  · exact hchiNonpos hχnonpos
  · have hχpos : 0 < p.χ₀ := lt_of_not_ge hχnonpos
    intro u v huv
    exact intervalDomainM_uniformConvergesInSup_of_rectangleLogGap
      p (positiveEquilibrium_fst_pos p ⟨ha, hb⟩) huv
      (intervalDomainM_rectangleLogGap_tendsto_zero_strong3
        p hm ha hb hγ hrel hχpos hχ huv)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Concrete qualitative global-attractor producer for the fourth formula
branch, faithful general-`m`. -/
theorem intervalDomainM_strong4_globallyAsymptoticallyStableNonminimal
    (p : CM2Params) (hm : 1 ≤ p.m)
    (ha : 0 < p.a) (hb : 0 < p.b)
    (hβ : 1 ≤ p.β) (hγ : 1 ≤ p.γ)
    (hrel : p.α + 1 ≥ p.m + 2 * p.γ)
    (hχ : p.χ₀ < chiStrong4Formula p
      (unitIntervalNormalizedResolverGradientConstant p)
      (positiveEquilibrium p ⟨ha, hb⟩).1)
    (hchiNonpos : p.χ₀ ≤ 0 →
      GloballyAsymptoticallyStableNonminimal intervalDomainM p
        (positiveEquilibrium p ⟨ha, hb⟩).1
        (positiveEquilibrium p ⟨ha, hb⟩).2) :
    GloballyAsymptoticallyStableNonminimal intervalDomainM p
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2 := by
  by_cases hχnonpos : p.χ₀ ≤ 0
  · exact hchiNonpos hχnonpos
  · have hχpos : 0 < p.χ₀ := lt_of_not_ge hχnonpos
    intro u v huv
    exact intervalDomainM_uniformConvergesInSup_of_rectangleLogGap
      p (positiveEquilibrium_fst_pos p ⟨ha, hb⟩) huv
      (intervalDomainM_rectangleLogGap_tendsto_zero_strong4
        p hm ha hb hβ hγ hrel hχpos hχ huv)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Unconditional-in-`χ₀>0` third branch of faithful eventual Theorem 2.4
(general `m`); `χ₀ ≤ 0` supplied as a frontier. -/
theorem intervalDomainM_eventuallyGloballyExponentiallyStableNonminimal_strong3
    (p : CM2Params) (hm : 1 ≤ p.m)
    (ha : 0 < p.a) (hb : 0 < p.b)
    (hγ : 1 ≤ p.γ)
    (hrel : p.α + 1 ≥ p.m + p.γ + (if p.β = 0 then 0 else p.γ))
    (hχ : p.χ₀ < chiStrong3Formula p
      (unitIntervalNormalizedResolverGradientConstant p)
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2)
    (hchiNonpos : p.χ₀ ≤ 0 →
      GloballyAsymptoticallyStableNonminimal intervalDomainM p
        (positiveEquilibrium p ⟨ha, hb⟩).1
        (positiveEquilibrium p ⟨ha, hb⟩).2) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    EventuallyGloballyExponentiallyStableNonminimal intervalDomainM p
      intervalDomainMSectorialStabilityNorms eq.1 eq.2 := by
  let eq := positiveEquilibrium p ⟨ha, hb⟩
  let M0 := unitIntervalNormalizedResolverGradientConstant p
  have hcond : NonminimalGlobalStabilityFormulaCondition p eq.1 eq.2 M0 :=
    Or.inr (Or.inr (Or.inl ⟨hm, hγ, hrel, by simpa [eq, M0] using hχ⟩))
  have hstable : LinearlyStable unitIntervalNeumannSpectrum p eq.1 eq.2 := by
    simpa [eq] using hcond.linearlyStable_unitInterval p ha hb
  exact intervalDomainM_eventualGlobal_of_globallyAsymptotic p ha
    (by simpa [eq] using paper3ConstantEquilibrium_positive p ha hb) hstable
    (intervalDomainM_strong3_globallyAsymptoticallyStableNonminimal
      p hm ha hb hγ hrel hχ hchiNonpos)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Unconditional-in-`χ₀>0` fourth branch of faithful eventual Theorem 2.4
(general `m`); `χ₀ ≤ 0` supplied as a frontier. -/
theorem intervalDomainM_eventuallyGloballyExponentiallyStableNonminimal_strong4
    (p : CM2Params) (hm : 1 ≤ p.m)
    (ha : 0 < p.a) (hb : 0 < p.b)
    (hβ : 1 ≤ p.β) (hγ : 1 ≤ p.γ)
    (hrel : p.α + 1 ≥ p.m + 2 * p.γ)
    (hχ : p.χ₀ < chiStrong4Formula p
      (unitIntervalNormalizedResolverGradientConstant p)
      (positiveEquilibrium p ⟨ha, hb⟩).1)
    (hchiNonpos : p.χ₀ ≤ 0 →
      GloballyAsymptoticallyStableNonminimal intervalDomainM p
        (positiveEquilibrium p ⟨ha, hb⟩).1
        (positiveEquilibrium p ⟨ha, hb⟩).2) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    EventuallyGloballyExponentiallyStableNonminimal intervalDomainM p
      intervalDomainMSectorialStabilityNorms eq.1 eq.2 := by
  let eq := positiveEquilibrium p ⟨ha, hb⟩
  let M0 := unitIntervalNormalizedResolverGradientConstant p
  have hcond : NonminimalGlobalStabilityFormulaCondition p eq.1 eq.2 M0 :=
    Or.inr (Or.inr (Or.inr ⟨hm, hβ, hγ, hrel, by simpa [eq, M0] using hχ⟩))
  have hstable : LinearlyStable unitIntervalNeumannSpectrum p eq.1 eq.2 := by
    simpa [eq] using hcond.linearlyStable_unitInterval p ha hb
  exact intervalDomainM_eventualGlobal_of_globallyAsymptotic p ha
    (by simpa [eq] using paper3ConstantEquilibrium_positive p ha hb) hstable
    (intervalDomainM_strong4_globallyAsymptoticallyStableNonminimal
      p hm ha hb hβ hγ hrel hχ hchiNonpos)
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Package-free faithful eventual form of Paper 3 Theorem 2.4 for the
general-`m` equation, from the two (not yet discharged) rectangle-branch
producers.  Branches one and two are holds; no `p.m = 1` hypothesis
appears anywhere. -/
theorem intervalDomainM_Theorem_2_4_EventualGlobalStabilityFormula_of_rectangle_criteria
    (p : CM2Params)
    (hstrong3 :
      ∀ (ha : 0 < p.a) (hb : 0 < p.b),
        1 ≤ p.m → 1 ≤ p.γ →
        p.α + 1 ≥ p.m + p.γ + (if p.β = 0 then 0 else p.γ) →
        p.χ₀ < chiStrong3Formula p
          (unitIntervalNormalizedResolverGradientConstant p)
          (positiveEquilibrium p ⟨ha, hb⟩).1
          (positiveEquilibrium p ⟨ha, hb⟩).2 →
        EventuallyGloballyExponentiallyStableNonminimal intervalDomainM p
          intervalDomainMSectorialStabilityNorms
          (positiveEquilibrium p ⟨ha, hb⟩).1
          (positiveEquilibrium p ⟨ha, hb⟩).2)
    (hstrong4 :
      ∀ (ha : 0 < p.a) (hb : 0 < p.b),
        1 ≤ p.m → 1 ≤ p.β → 1 ≤ p.γ →
        p.α + 1 ≥ p.m + 2 * p.γ →
        p.χ₀ < chiStrong4Formula p
          (unitIntervalNormalizedResolverGradientConstant p)
          (positiveEquilibrium p ⟨ha, hb⟩).1 →
        EventuallyGloballyExponentiallyStableNonminimal intervalDomainM p
          intervalDomainMSectorialStabilityNorms
          (positiveEquilibrium p ⟨ha, hb⟩).1
          (positiveEquilibrium p ⟨ha, hb⟩).2) :
    Theorem_2_4_EventualGlobalStabilityFormula intervalDomainM p
      intervalDomainMSectorialStabilityNorms
      (unitIntervalNormalizedResolverGradientConstant p) := by
  intro ha0 hb0 hβ0 hα0 hγ0 ha hb
  dsimp
  intro hcond
  rcases hcond with hcond | hcond | hcond | hcond
  · exact
      intervalDomainM_eventuallyGloballyExponentiallyStableNonminimal_strong1
        p ha hb hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2
  · exact
      intervalDomainM_eventuallyGloballyExponentiallyStableNonminimal_strong2
        p ha hb hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
          hcond.2.2.2.2
  · exact hstrong3 ha hb hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2
  · exact hstrong4 ha hb hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
      hcond.2.2.2.2
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) :
    Theorem_2_4_EventualGlobalStabilityFormula intervalDomainM p
      intervalDomainMSectorialStabilityNorms
      (unitIntervalNormalizedResolverGradientConstant p) := by
  have hchiNonpos : ∀ (ha : 0 < p.a) (hb : 0 < p.b), p.χ₀ ≤ 0 →
      GloballyAsymptoticallyStableNonminimal intervalDomainM p
        (positiveEquilibrium p ⟨ha, hb⟩).1
        (positiveEquilibrium p ⟨ha, hb⟩).2 :=
    fun ha hb hχ =>
      intervalDomainM_chiNonpos_globallyAsymptoticallyStableNonminimal p hχ ha hb
  refine intervalDomainM_Theorem_2_4_EventualGlobalStabilityFormula_of_rectangle_criteria
    p ?_ ?_
  · intro ha hb hm hγ hrel hχ
    exact intervalDomainM_eventuallyGloballyExponentiallyStableNonminimal_strong3
      p hm ha hb hγ hrel hχ (hchiNonpos ha hb)
  · intro ha hb hm hβ hγ hrel hχ
    exact intervalDomainM_eventuallyGloballyExponentiallyStableNonminimal_strong4
      p hm ha hb hβ hγ hrel hχ (hchiNonpos ha hb)
