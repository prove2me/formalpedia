-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_rectangleLogGap_tendsto_zero_strong4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:30:50.611256+00:00
-- url     : https://prove2.me/submissions/fd4ce3ef-5295-4651-8f3e-d61c3326dc35

import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_2a.hex_b0.Def_Chemotaxis_Paper2_IntervalDomainFluxIntegrandDeriv
import Definitions.hex_d1.hex_6d.Def_Chemotaxis_Paper2_IntervalDomainL2UDifferenceEnergy
import Definitions.hex_dd.hex_d9.Def_Chemotaxis_Paper2_UnitPointLogisticODE
import Definitions.hex_f9.hex_14.Def_Chemotaxis_Paper3_IntervalDomainLinearizationAtUnitExponent
import Definitions.hex_31.hex_9b.Def_Chemotaxis_Paper3_IntervalDomainPersistenceGeneralMDini
import Definitions.hex_77.hex_4b.Def_Chemotaxis_Paper3_IntervalDomainPersistenceLinearDini
import Mathlib
import Theorems.hex_38.hex_78.Thm_Chemotaxis_Paper3_generalM_liminf_ge_of_RightLowerDiniGE
import Theorems.hex_20.hex_35.Thm_Chemotaxis_Paper3_intervalDomainM_generalM_uniformRightDerivLower
import Theorems.hex_a9.hex_fe.Thm_Chemotaxis_Paper3_intervalDomainM_infValue_v_isCoboundedUnder
import Theorems.hex_e8.hex_0d.Thm_Chemotaxis_Paper3_intervalDomainM_rectangleLogGap_tendsto_zero_of_weighted_strong3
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

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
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
lemma IsPaper2GlobalClassicalSolution.classical
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {p : CM2Params} {T : ℝ}
    {u v : ℝ → D.Point → ℝ}
    (h : IsPaper2GlobalClassicalSolution D p u v) (hT : 0 < T) :
    IsPaper2ClassicalSolution D p T u v :=
  h T hT
lemma Theta_beta_pos {beta : ℝ} (hbeta : 0 < beta) :
    0 < Theta_beta beta := by
  unfold Theta_beta
  positivity
lemma Theta_beta_zero :
    Theta_beta 0 = 1 := by
  norm_num [Theta_beta]
lemma Theta_beta_pos_of_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 < Theta_beta beta := by
  by_cases hzero : beta = 0
  · subst beta
    rw [Theta_beta_zero]
    norm_num
  · exact Theta_beta_pos (lt_of_le_of_ne hbeta (Ne.symm hzero))
lemma Theta_beta_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 ≤ Theta_beta beta := by
  exact (Theta_beta_pos_of_nonneg hbeta).le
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
@[simp] lemma bernoulliLogisticDenominator_zero
    (p : CM2Params) (u₀ : ℝ) :
    bernoulliLogisticDenominator p u₀ 0 = u₀ ^ (-p.α) := by
  simp [bernoulliLogisticDenominator, bernoulliLogisticWeight]
@[simp] lemma bernoulliLogisticSolution_of_nonneg
    (p : CM2Params) (u₀ t : ℝ) (ht : 0 ≤ t) :
    bernoulliLogisticSolution p u₀ t = bernoulliLogisticForward p u₀ t := by
  simp [bernoulliLogisticSolution, ht]
@[simp] lemma bernoulliLogisticSolution_of_neg
    (p : CM2Params) (u₀ t : ℝ) (ht : t < 0) :
    bernoulliLogisticSolution p u₀ t =
      u₀ * Real.exp ((p.a - p.b * u₀ ^ p.α) * t) := by
  simp [bernoulliLogisticSolution, not_le.mpr ht]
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
lemma bernoulliLogisticWeight_hasDerivAt (p : CM2Params) (t : ℝ) :
    HasDerivAt (fun s : ℝ => bernoulliLogisticWeight p s)
      (-(p.α * p.a) * bernoulliLogisticWeight p t) t := by
  have h :=
    (((hasDerivAt_id t).const_mul (-(p.α * p.a))).exp)
  simpa [bernoulliLogisticWeight, mul_comm, mul_left_comm, mul_assoc] using h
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
lemma bernoulliLogisticForward_hasDerivAt
    (p : CM2Params) {u₀ t : ℝ} (ha : 0 < p.a) (hb : 0 < p.b)
    (hu₀ : 0 < u₀) (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ => bernoulliLogisticForward p u₀ s)
      (bernoulliLogisticForward p u₀ t *
        (p.a - p.b * (bernoulliLogisticForward p u₀ t) ^ p.α)) t :=
  (bernoulliLogisticForward_hasDerivAt_raw p ha hb hu₀ ht).congr_deriv
    (bernoulliLogisticForward_raw_derivative_eq_vectorField p ha hb hu₀ ht)
@[simp] lemma bernoulliLogisticForward_zero
    (p : CM2Params) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    bernoulliLogisticForward p u₀ 0 = u₀ := by
  have hα_ne : p.α ≠ 0 := ne_of_gt p.hα
  rw [bernoulliLogisticForward, bernoulliLogisticDenominator_zero]
  rw [← Real.rpow_mul hu₀.le]
  have hmul : (-p.α) * (-1 / p.α) = 1 := by
    field_simp [hα_ne]
  rw [hmul, Real.rpow_one]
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
lemma bernoulliLogisticWeight_tendsto_atTop
    (p : CM2Params) (ha : 0 < p.a) :
    Tendsto (fun t : ℝ => bernoulliLogisticWeight p t) atTop (𝓝 0) := by
  have hcoef : -(p.α * p.a) < 0 := by
    linarith [mul_pos p.hα ha]
  have hlin : Tendsto (fun t : ℝ => -(p.α * p.a) * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg hcoef
  change Tendsto (fun t : ℝ => Real.exp (-(p.α * p.a) * t)) atTop (𝓝 0)
  exact Real.tendsto_exp_atBot.comp hlin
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
lemma logisticEquilibrium_rpow_inv
    (p : CM2Params) (ha : 0 < p.a) (hb : 0 < p.b) :
    (p.b / p.a) ^ (-1 / p.α) =
      (p.a / p.b) ^ (1 / p.α) := by
  rw [show -1 / p.α = -(1 / p.α) by ring]
  rw [Real.rpow_neg_eq_inv_rpow]
  congr 1
  field_simp [ne_of_gt ha, ne_of_gt hb]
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
lemma PositiveGlobalBoundedSolution.classical
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2GlobalClassicalSolution D p u v :=
  h.1
lemma PositiveGlobalBoundedSolution.bounded
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2Bounded D u :=
  h.2.1
lemma PositiveGlobalBoundedSolution.pos
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v)
    {t : ℝ} {x : D.Point} (ht : 0 < t) (hx : x ∈ D.inside) :
    0 < u t x :=
  h.2.2 t x ht hx
lemma EventuallyLowerBound.delta_pos
    {D : BoundedDomainData} {u : ℝ → D.Point → ℝ} {δ : ℝ}
    (h : EventuallyLowerBound D u δ) :
    0 < δ :=
  h.1
lemma EventuallyLowerBound.eventually
    {D : BoundedDomainData} {u : ℝ → D.Point → ℝ} {δ : ℝ}
    (h : EventuallyLowerBound D u δ) :
    ∀ᶠ t in atTop, δ ≤ D.infValue (u t) :=
  h.2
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
lemma chiStrong4Formula_le_chiBarFormula
    (p : CM2Params) (M0 uStar : ℝ) :
    chiStrong4Formula p M0 uStar ≤ chiBarFormula p := by
  unfold chiStrong4Formula
  exact min_le_left _ _
lemma chi_lt_chiBarFormula_of_lt_chiStrong4Formula
    (p : CM2Params) {chi M0 uStar : ℝ}
    (hchi : chi < chiStrong4Formula p M0 uStar) :
    chi < chiBarFormula p :=
  lt_of_lt_of_le hchi (chiStrong4Formula_le_chiBarFormula p M0 uStar)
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
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms (contDiffOn_two_hasDerivAt_pair)
namespace Chemotaxis.Paper3
noncomputable section
 theorem lift_eq_interior_from_ce62e3b82b (f : intervalDomainPoint → ℝ)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLift f y = f ⟨y, Set.Ioo_subset_Icc_self hy⟩ := by
  rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hy)]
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
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalResolverGradientTransfer
open scoped Topology BigOperators
namespace Chemotaxis.Paper2
noncomputable section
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
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
namespace Chemotaxis.Paper3
noncomputable section
 theorem lift_eq_interior_from_6a3c6036ac (f : intervalDomain.Point → ℝ)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLift f y = f ⟨y, Set.Ioo_subset_Icc_self hy⟩ :=
  intervalDomainLift_apply_of_mem _ (Set.Ioo_subset_Icc_self hy)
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
 theorem lift_eq_interior_from_ccb44912cd (f : intervalDomain.Point → ℝ)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLift f y = f ⟨y, Set.Ioo_subset_Icc_self hy⟩ :=
  intervalDomainLift_apply_of_mem _ (Set.Ioo_subset_Icc_self hy)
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

section
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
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
 theorem lift_eq_interior_M (f : intervalDomainPoint → ℝ)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLift f y = f ⟨y, Set.Ioo_subset_Icc_self hy⟩ :=
  intervalDomainLift_apply_of_mem _ (Set.Ioo_subset_Icc_self hy)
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
open Filter Topology Set
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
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
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
/-- A pointwise signal floor bounds both sensitivity weights by the common
factor used in the fourth rectangle branch. -/
theorem intervalDomain_sensitivity_weights_le_of_signal_floor
    (p : CM2Params) {floor V : ℝ}
    (hfloor : 0 ≤ floor) (hV : floor ≤ V) :
    (1 + V) ^ (-p.β) ≤ (1 + floor) ^ (-p.β) ∧
      (1 + V) ^ (-p.β - 1) ≤ (1 + floor) ^ (-p.β) := by
  have hbase : 0 < 1 + floor := by linarith
  have hbaseV : 1 + floor ≤ 1 + V := by linarith
  have hβweight : (1 + V) ^ (-p.β) ≤ (1 + floor) ^ (-p.β) :=
    Real.rpow_le_rpow_of_nonpos hbase hbaseV (neg_nonpos.mpr p.hβ)
  have hβoneFloor :
      (1 + floor) ^ (-p.β - 1) ≤ (1 + floor) ^ (-p.β) := by
    exact Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + floor)
      (by linarith)
  have hβone :
      (1 + V) ^ (-p.β - 1) ≤ (1 + floor) ^ (-p.β - 1) :=
    Real.rpow_le_rpow_of_nonpos hbase hbaseV (by linarith [p.hβ])
  exact ⟨hβweight, hβone.trans hβoneFloor⟩
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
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
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
/-- The fourth threshold reduced by the eventual signal-floor factor lies
below the third threshold (general `m`). -/
theorem intervalDomainM_chi_mul_vABWeight_lt_chiStrong3_of_lt_chiStrong4
    (p : CM2Params) (hm : 1 ≤ p.m)
    (ha : 0 < p.a) (hb : 0 < p.b) {M0 : ℝ}
    (hχ : p.χ₀ < chiStrong4Formula p M0
      (positiveEquilibrium p ⟨ha, hb⟩).1) :
    p.χ₀ * (1 + vABLowerFormula p) ^ (-p.β) <
      chiStrong3Formula p M0
        (positiveEquilibrium p ⟨ha, hb⟩).1
        (positiveEquilibrium p ⟨ha, hb⟩).2 := by
  set uStar := (positiveEquilibrium p ⟨ha, hb⟩).1 with huStarDef
  set vStar := (positiveEquilibrium p ⟨ha, hb⟩).2 with hvStarDef
  set base := 1 + vABLowerFormula p with hbaseDef
  set factor := base ^ p.β with hfactorDef
  have hbase : 0 < base := by
    rw [hbaseDef]; linarith [vABLowerFormula_pos p ha hb hm]
  have hfactor : 0 < factor := Real.rpow_pos_of_pos hbase _
  have hvStar : vStar = p.ν / p.μ * uStar ^ p.γ := rfl
  have hsecond : p.χ₀ < factor *
      chiStrong3Formula p M0 uStar vStar := by
    have hmRight : chiStrong4Formula p M0 uStar ≤
        (1 + vABLowerFormula p) ^ p.β *
          chiStrong3Formula p M0 uStar
            (p.ν / p.μ * uStar ^ p.γ) := by
      unfold chiStrong4Formula
      exact min_le_right _ _
    have := hχ.trans_le (by simpa [huStarDef] using hmRight)
    simpa [factor, base, hvStar] using this
  have hdiv : p.χ₀ / factor <
      chiStrong3Formula p M0 uStar vStar := by
    rw [div_lt_iff₀ hfactor]
    simpa [mul_comm] using hsecond
  have hq : base ^ (-p.β) = factor⁻¹ := by
    rw [Real.rpow_neg hbase.le]
  simpa [huStarDef, hvStarDef, base, factor, hq, div_eq_mul_inv] using hdiv
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Set Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3

theorem solution
    (p : CM2Params) (hm : 1 ≤ p.m)
    (ha : 0 < p.a) (hb : 0 < p.b)
    (hβ : 1 ≤ p.β) (hγ : 1 ≤ p.γ)
    (hrel : p.α + 1 ≥ p.m + 2 * p.γ)
    (hχpos : 0 < p.χ₀)
    (hχ : p.χ₀ < chiStrong4Formula p
      (unitIntervalNormalizedResolverGradientConstant p)
      (positiveEquilibrium p ⟨ha, hb⟩).1)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    Tendsto
      (intervalDomain_rectangleLogGap
        (positiveEquilibrium p ⟨ha, hb⟩).1 u)
      atTop (nhds 0) := by
  set uStar := (positiveEquilibrium p ⟨ha, hb⟩).1 with huStarDef
  set vStar := (positiveEquilibrium p ⟨ha, hb⟩).2 with hvStarDef
  set M0 := unitIntervalNormalizedResolverGradientConstant p with hM0Def
  set S := chiStrong3Formula p M0 uStar vStar with hSDef
  have hvAB : 0 < vABLowerFormula p := vABLowerFormula_pos p ha hb hm
  have hχbar : p.χ₀ < chiBarFormula p :=
    chi_lt_chiBarFormula_of_lt_chiStrong4Formula p hχ
  have hstrict : p.χ₀ * (1 + vABLowerFormula p) ^ (-p.β) < S := by
    rw [hSDef, huStarDef, hvStarDef, hM0Def]
    exact intervalDomainM_chi_mul_vABWeight_lt_chiStrong3_of_lt_chiStrong4
      p hm ha hb hχ
  have hβpos : 0 < p.β := lt_of_lt_of_le zero_lt_one hβ
  have hβne : p.β ≠ 0 := ne_of_gt hβpos
  have hrel3 : p.α + 1 ≥ p.m + p.γ +
      (if p.β = 0 then 0 else p.γ) := by
    rw [if_neg hβne]; linarith
  -- continuity slack: a floor strictly below vABLower still beats S
  have hcont : ContinuousAt (fun f => p.χ₀ * (1 + f) ^ (-p.β))
      (vABLowerFormula p) := by
    refine continuousAt_const.mul ?_
    refine ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id) ?_
    exact Or.inl (by simpa using ne_of_gt (show (0:ℝ) < 1 + vABLowerFormula p by linarith))
  have hev : ∀ᶠ f in 𝓝 (vABLowerFormula p),
      p.χ₀ * (1 + f) ^ (-p.β) < S :=
    hcont.tendsto.eventually_lt tendsto_const_nhds hstrict
  have hposev : ∀ᶠ f in 𝓝 (vABLowerFormula p), (0 : ℝ) < f :=
    eventually_gt_nhds hvAB
  have hltev : ∀ᶠ f in 𝓝[<] (vABLowerFormula p), f < vABLowerFormula p :=
    eventually_mem_nhdsWithin.mono (fun _ h => h)
  obtain ⟨floor, ⟨hflchi, hfl0⟩, hflt⟩ :=
    ((((hev.filter_mono nhdsWithin_le_nhds).and
      (hposev.filter_mono nhdsWithin_le_nhds)).and hltev)).exists
  have hfloorPos : 0 < floor := hfl0
  have hfloorlt : floor < vABLowerFormula p := hflt
  set weight := (1 + floor) ^ (-p.β) with hweightDef
  have hweight : 0 < weight :=
    Real.rpow_pos_of_pos (by linarith) _
  have hχweight : p.χ₀ * weight < chiStrong3Formula p
      (unitIntervalNormalizedResolverGradientConstant p) uStar vStar := by
    rw [hweightDef, ← hM0Def, ← hSDef]; exact hflchi
  -- eventual pointwise floor via the faithful general-m persistence
  have hevFloor := intervalDomainM_strong2_eventually_floor
    p ha hb hm hβ hχpos hχbar huv (floor := floor) (Or.inr hfloorlt)
  rcases eventually_atTop.1 hevFloor with ⟨Tv, hTv⟩
  set start := max Tv 1 with hstartDef
  have hstart : 0 < start :=
    lt_of_lt_of_le zero_lt_one (le_max_right Tv 1)
  have hTvStart : Tv ≤ start := le_max_left Tv 1
  have hweights : ∀ t, start ≤ t → ∀ y ∈ Icc (0 : ℝ) 1,
      (1 + intervalDomainLift (v t) y) ^ (-p.β) ≤ weight ∧
        (1 + intervalDomainLift (v t) y) ^ (-p.β - 1) ≤ weight := by
    intro t ht y hy
    have hpoint : floor ≤ intervalDomainLift (v t) y := by
      have hv := hTv t (hTvStart.trans ht) (⟨y, hy⟩ : intervalDomainPoint)
      simpa [intervalDomainLift, hy] using hv
    simpa [weight] using intervalDomain_sensitivity_weights_le_of_signal_floor
      p hfloorPos.le hpoint
  have hgoal := intervalDomainM_rectangleLogGap_tendsto_zero_of_weighted_strong3
    p hm ha hb hγ hrel3 start weight hstart hweight.le hχpos.le
      (mul_pos hχpos hweight) hχweight huv hweights
  simpa [huStarDef] using hgoal
