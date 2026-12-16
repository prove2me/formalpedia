-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds.correctedTheorem13_intervalDomainM
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:19:00.3129+00:00
-- url     : https://prove2.me/submissions/d1dc1edf-d22c-48ca-8239-a919a7197c85

import Definitions.hex_7a.hex_6d.Def_Chemotaxis_PDE_Interval_CoupledClassicalRegularity
import Definitions.hex_b6.hex_73.Def_Chemotaxis_PDE_Interval_IntervalResolverLaplacianTransfer
import Definitions.hex_e8.hex_46.Def_Chemotaxis_PDE_Interval_IntervalSemigroupNeumann
import Definitions.hex_cd.hex_99.Def_Chemotaxis_Paper2_IntervalDomainLpTimeLeibniz
import Definitions.hex_4b.hex_6b.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildClosedSpatial
import Definitions.hex_73.hex_97.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildLogisticTimeDerivative
import Definitions.hex_51.hex_5b.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildTimeDerivativeClosed
import Definitions.hex_ff.hex_b9.Def_Chemotaxis_Paper2_IntervalDomainMFiniteDescent
import Definitions.hex_43.hex_08.Def_Chemotaxis_Paper2_IntervalDomainMFlux
import Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
import Definitions.hex_1f.hex_4c.Def_Chemotaxis_Paper2_IntervalDomainPositiveWindowK1OnEndpoint
import Definitions.hex_50.hex_71.Def_Chemotaxis_Paper2_IntervalDomainTheorem13CorrectedGlobalBoundsAndExistence
import Definitions.hex_e7.hex_14.Def_Chemotaxis_Paper2_IntervalMildRegularityFromSpectrum
import Definitions.hex_23.hex_58.Def_Chemotaxis_Paper2_IntervalResolverTimeFromJointUT
import Mathlib
import Theorems.hex_5f.hex_63.Thm_Chemotaxis_IntervalDomainExistence_intervalDomainClassicalRegularity_congr_Ioo
import Theorems.hex_48.hex_81.Thm_Chemotaxis_Paper2_IntervalDomainMConjugatePicardFloorInhabit_positiveFloorPicardDataM_exists_uniform
import Theorems.hex_4d.hex_31.Thm_Chemotaxis_Paper2_IntervalDomainMContinuation_intervalDomainClassicalRegularity_of_strict_subhorizons
import Theorems.hex_20.hex_00.Thm_Chemotaxis_Paper2_IntervalDomainMContinuation_reachablePastM_of_bounded
import Theorems.hex_bf.hex_e6.Thm_Chemotaxis_Paper2_IntervalDomainMRestartedLpLinfGeneral_solutionSlice_le_of_restart_affine_lp_general
import Theorems.hex_6d.hex_ba.Thm_Chemotaxis_Paper2_IntervalDomainM_intervalDomainM_classicalSolution_overlap_unique
import Theorems.hex_2a.hex_a6.Thm_Chemotaxis_Paper2_IntervalDomainM_lp_power_bounded_before_of_linear_damping
import Theorems.hex_83.hex_a6.Thm_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalBootstrap_critical_case_iii_cross_bound
import Theorems.hex_91.hex_78.Thm_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalBootstrap_critical_target_lp_energy_damping_of_bound
import Theorems.hex_24.hex_54.Thm_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalSeed_critical_case_iii_lp_energy_damping
import Theorems.hex_b2.hex_6a.Thm_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalSeed_critical_case_iv_lp_energy_damping
import Theorems.hex_7c.hex_dc.Thm_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalSeed_critical_weighted_gradient_moment_le_paperMstar
import Theorems.hex_ea.hex_37.Thm_Chemotaxis_Paper2_IntervalDomainTheorem13StrongLogisticConstruction_strong_case_i_lp_energy_damping
import Theorems.hex_23.hex_88.Thm_Chemotaxis_Paper2_IntervalDomainTheorem13StrongLogisticConstruction_strong_case_ii_lp_energy_damping
import Theorems.hex_d9.hex_2d.Thm_Chemotaxis_Paper2_conjugateMildMChemDivJointRep_jointContinuousOn
import Theorems.hex_bb.hex_91.Thm_Chemotaxis_Paper2_conjugateMildM_chemDuhamel_hasDerivAt_time
import Theorems.hex_5d.hex_fc.Thm_Chemotaxis_Paper2_conjugateMildM_chemDuhamel_hasDerivAt_time_Icc
import Theorems.hex_7a.hex_b1.Thm_Chemotaxis_Paper2_conjugateMildM_chemHessian_decomposition_after
import Theorems.hex_78.hex_77.Thm_Chemotaxis_Paper2_conjugateMildM_logisticDuhamel_hasDerivAt_time
import Theorems.hex_4a.hex_79.Thm_Chemotaxis_Paper2_conjugateMildM_timeSlice_continuousOn_Ioc
import Theorems.hex_8d.hex_66.Thm_Chemotaxis_Paper2_intervalConjugateDuhamelMapM_initialApproach
import Theorems.hex_4f.hex_60.Thm_Chemotaxis_Paper2_intervalFullDuhamel_secondDeriv_jointContinuousOn_of_positiveStripHolder

set_option maxSynthPendingDepth 3

section
open Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise continuity in the first variable and a uniform positive-power
Holder modulus in the second variable imply joint continuity on a product set. -/
theorem jointContinuousOn_of_timeSlices_and_uniformHolder
    {f : ℝ → ℝ → ℝ} {I X : Set ℝ} {K theta : ℝ}
    (hK : 0 ≤ K) (htheta : 0 < theta)
    (htime : ∀ x ∈ X, ContinuousOn (fun t ↦ f t x) I)
    (hholder : ∀ t ∈ I, ∀ x ∈ X, ∀ y ∈ X,
      |f t x - f t y| ≤ K * |x - y| ^ theta) :
    ContinuousOn (Function.uncurry f) (I ×ˢ X) := by
  rw [Metric.continuousOn_iff]
  intro q hq eps heps
  obtain ⟨hqI, hqX⟩ := Set.mem_prod.mp hq
  have heps2 : 0 < eps / 2 := by linarith
  have htime_q := htime q.2 hqX
  rw [Metric.continuousOn_iff] at htime_q
  obtain ⟨delta_t, hdelta_t, htime_delta⟩ :=
    htime_q q.1 hqI (eps / 2) heps2
  let modulus : ℝ × ℝ → ℝ :=
    fun z ↦ K * |z.2 - q.2| ^ theta
  have hmodulus_cont : Continuous modulus := by
    dsimp [modulus]
    have habs_cont : Continuous (fun z : ℝ × ℝ ↦ |z.2 - q.2|) := by
      fun_prop
    exact continuous_const.mul
      (habs_cont.rpow_const (fun _ ↦ Or.inr htheta.le))
  have hmodulus_q : modulus q = 0 := by
    simp [modulus, htheta.ne']
  have hmodulus_cont_at : ContinuousAt modulus q :=
    hmodulus_cont.continuousAt
  rw [Metric.continuousAt_iff] at hmodulus_cont_at
  obtain ⟨delta_x, hdelta_x, hmodulus_delta⟩ :=
    hmodulus_cont_at (eps / 2) heps2
  refine ⟨min delta_t delta_x, lt_min hdelta_t hdelta_x, ?_⟩
  intro z hz hzdist
  obtain ⟨hzI, hzX⟩ := Set.mem_prod.mp hz
  have hzdist_t : dist z.1 q.1 < delta_t := by
    calc
      dist z.1 q.1 ≤ dist z q := by
        rw [Prod.dist_eq]
        exact le_max_left _ _
      _ < delta_t := lt_of_lt_of_le hzdist (min_le_left _ _)
  have hzdist_x : dist z q < delta_x :=
    lt_of_lt_of_le hzdist (min_le_right _ _)
  have htime_close := htime_delta z.1 hzI hzdist_t
  have hmodulus_close := hmodulus_delta hzdist_x
  have hmodulus_nonneg : 0 ≤ modulus z :=
    mul_nonneg hK (Real.rpow_nonneg (abs_nonneg _) _)
  have hspace_close : K * |z.2 - q.2| ^ theta < eps / 2 := by
    rw [hmodulus_q, Real.dist_eq, sub_zero,
      abs_of_nonneg hmodulus_nonneg] at hmodulus_close
    exact hmodulus_close
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq]
  calc
    |f z.1 z.2 - f q.1 q.2|
        ≤ |f z.1 z.2 - f z.1 q.2| +
            |f z.1 q.2 - f q.1 q.2| :=
          abs_sub_le _ _ _
    _ < eps / 2 + eps / 2 := by
      apply add_lt_add_of_le_of_lt
      · exact (hholder z.1 hzI z.2 hzX q.2 hqX).trans
          hspace_close.le
      · simpa [Real.dist_eq] using htime_close
    _ = eps := by ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A Holder modulus uniform on every positive-time strip is enough for joint
continuity on the open positive-time slab.  The modulus may deteriorate as the
lower time cutoff tends to zero. -/
theorem jointContinuousOn_Ioo_of_timeSlices_and_positiveStripHolder
    {f : ℝ → ℝ → ℝ} {T : ℝ} {X : Set ℝ} {theta : ℝ}
    (htheta : 0 < theta)
    (htime : ∀ x ∈ X,
      ContinuousOn (fun t ↦ f t x) (Set.Ioo (0 : ℝ) T))
    (hholder : ∀ tau : ℝ, 0 < tau →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc tau T, ∀ x ∈ X, ∀ y ∈ X,
        |f t x - f t y| ≤ K * |x - y| ^ theta) :
    ContinuousOn (Function.uncurry f)
      (Set.Ioo (0 : ℝ) T ×ˢ X) := by
  intro q hq
  obtain ⟨hq_time, hqX⟩ := Set.mem_prod.mp hq
  let tau : ℝ := q.1 / 2
  have htau_pos : 0 < tau := by
    dsimp [tau]
    linarith [hq_time.1]
  have htau_q : tau < q.1 := by
    dsimp [tau]
    linarith [hq_time.1]
  obtain ⟨K, hK, hKholder⟩ := hholder tau htau_pos
  have htime_local : ∀ x ∈ X,
      ContinuousOn (fun t ↦ f t x) (Set.Ioo tau T) := by
    intro x hx
    exact (htime x hx).mono (by
      intro t ht
      exact ⟨htau_pos.trans ht.1, ht.2⟩)
  have hholder_local : ∀ t ∈ Set.Ioo tau T, ∀ x ∈ X, ∀ y ∈ X,
      |f t x - f t y| ≤ K * |x - y| ^ theta := by
    intro t ht x hx y hy
    exact hKholder t ⟨ht.1.le, ht.2.le⟩ x hx y hy
  have hjoint_local :=
    jointContinuousOn_of_timeSlices_and_uniformHolder
      hK htheta htime_local hholder_local
  have hq_local : q ∈ Set.Ioo tau T ×ˢ X :=
    Set.mem_prod.mpr ⟨⟨htau_q, hq_time.2⟩, hqX⟩
  apply (hjoint_local q hq_local).mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Set.Ioi tau ×ˢ Set.univ,
    prod_mem_nhds (Ioi_mem_nhds htau_q) Filter.univ_mem, ?_⟩
  intro z hz
  obtain ⟨hz_open, hz_global⟩ := hz
  obtain ⟨hz_tau, _hz_univ⟩ := Set.mem_prod.mp hz_open
  obtain ⟨hz_time, hzX⟩ := Set.mem_prod.mp hz_global
  exact Set.mem_prod.mpr ⟨⟨hz_tau, hz_time.2⟩, hzX⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma positivePart_pos_iff {r : ℝ} :
    0 < positivePart r ↔ 0 < r := by
  constructor
  · intro h
    by_contra hn
    have hzero : positivePart r = 0 :=
      positivePart_eq_zero_of_nonpos (le_of_not_gt hn)
    linarith
  · intro hr
    have hle : r ≤ positivePart r := le_positivePart r
    linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma IsPaper2GlobalClassicalSolution.classical
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {p : CM2Params} {T : ℝ}
    {u v : ℝ → D.Point → ℝ}
    (h : IsPaper2GlobalClassicalSolution D p u v) (hT : 0 < T) :
    IsPaper2ClassicalSolution D p T u v :=
  h T hT
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma PaperPositiveInitialDatum.admissible
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {u₀ : D.Point → ℝ}
    (h : PaperPositiveInitialDatum D u₀) :
    D.initialAdmissible u₀ :=
  h.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The paper-faithful datum projects onto the weaker interior-positivity datum:
the uniform floor `η ≤ u₀ x` with `0 < η` gives `0 < u₀ x` everywhere, in
particular on `D.inside`. -/
lemma PaperPositiveInitialDatum.toPositive
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {u₀ : D.Point → ℝ}
    (h : PaperPositiveInitialDatum D u₀) :
    PositiveInitialDatum D u₀ := by
  refine ⟨h.1, ?_⟩
  obtain ⟨η, hη, hfloor⟩ := h.2
  intro x _hx
  exact lt_of_lt_of_le hη (hfloor x)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma IsPaper2Bounded.of_forall_ge_supNorm_le
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {u : ℝ → D.Point → ℝ} {T M : ℝ}
    (h : ∀ t, T ≤ t → D.supNorm (u t) ≤ M) :
    IsPaper2Bounded D u := by
  exact ⟨M, eventually_atTop.mpr ⟨T, h⟩⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma Psi_beta_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 ≤ Psi_beta beta := by
  unfold Psi_beta
  positivity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma Theta_beta_pos {beta : ℝ} (hbeta : 0 < beta) :
    0 < Theta_beta beta := by
  unfold Theta_beta
  positivity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma Theta_beta_zero :
    Theta_beta 0 = 1 := by
  norm_num [Theta_beta]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma Theta_beta_pos_of_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 < Theta_beta beta := by
  by_cases hzero : beta = 0
  · subst beta
    rw [Theta_beta_zero]
    norm_num
  · exact Theta_beta_pos (lt_of_le_of_ne hbeta (Ne.symm hzero))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma Theta_beta_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 ≤ Theta_beta beta := by
  exact (Theta_beta_pos_of_nonneg hbeta).le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Helper: under continuous `M` on `(0, T)` and the pointwise-nonpositive-derivative
hypothesis above a threshold, the threshold persists backwards through `(0, t₀]`
whenever it is exceeded at `t₀`.  Proved by a `sSup` closed-set argument plus
Mathlib's `antitoneOn_of_deriv_nonpos`. -/
lemma threshold_persists_below_of_hasDerivAt_nonpos
    {M : ℝ → ℝ} {t₀ threshold T : ℝ}
    (ht₀_pos : 0 < t₀) (ht₀_T : t₀ < T)
    (hM_cont : ContinuousOn M (Set.Ioo 0 T))
    (hM_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) T, threshold < M t →
      ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt M d t)
    (hM_t₀ : threshold < M t₀) :
    ∀ t ∈ Set.Ioc (0 : ℝ) t₀, threshold < M t := by
  have _ := ht₀_pos
  intro t ht
  obtain ⟨ht_pos, ht_le⟩ := ht
  by_contra h_le
  push Not at h_le
  -- h_le : M t ≤ threshold; M t₀ > threshold ⇒ t ≠ t₀
  have ht_lt_t₀ : t < t₀ := by
    rcases lt_or_eq_of_le ht_le with h | h
    · exact h
    · exfalso
      rw [h] at h_le
      linarith
  -- Closed bounded nonempty set S of times in [t, t₀] where M ≤ threshold
  set S : Set ℝ := Set.Icc t t₀ ∩ M ⁻¹' Set.Iic threshold with hS_def
  have ht_in_S : t ∈ S := ⟨⟨le_refl t, ht_le⟩, h_le⟩
  have hS_bdd : BddAbove S := ⟨t₀, fun s hs => hs.1.2⟩
  have hS_ne : S.Nonempty := ⟨t, ht_in_S⟩
  -- M continuous on Icc t t₀ via restriction
  have hIcc_sub_Ioo : Set.Icc t t₀ ⊆ Set.Ioo (0 : ℝ) T := fun s ⟨h1, h2⟩ =>
    ⟨lt_of_lt_of_le ht_pos h1, lt_of_le_of_lt h2 ht₀_T⟩
  have hM_cont_Icc : ContinuousOn M (Set.Icc t t₀) := hM_cont.mono hIcc_sub_Ioo
  -- S is closed
  have hS_closed : IsClosed S :=
    hM_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  -- Sup of S is in S (closed bounded nonempty in ℝ)
  set s_star := sSup S with hs_star_def
  have hs_star_mem : s_star ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  obtain ⟨⟨hs_star_t_le, hs_star_le_t₀⟩, hs_star_M_raw⟩ := hs_star_mem
  have hs_star_M : M s_star ≤ threshold := hs_star_M_raw
  -- s_star < t₀ since M s_star ≤ threshold < M t₀
  have hs_star_lt_t₀ : s_star < t₀ := by
    rcases lt_or_eq_of_le hs_star_le_t₀ with h | h
    · exact h
    · exfalso
      rw [h] at hs_star_M
      linarith
  -- For s ∈ Ioc s_star t₀, M s > threshold (else s ∈ S, contradicting sup)
  have hM_gt_on_Ioc :
      ∀ s ∈ Set.Ioc s_star t₀, threshold < M s := by
    intro s ⟨hs_gt, hs_le⟩
    by_contra hM_le
    push Not at hM_le
    have hs_in_S : s ∈ S := ⟨⟨le_trans hs_star_t_le hs_gt.le, hs_le⟩, hM_le⟩
    have := le_csSup hS_bdd hs_in_S
    linarith
  -- Apply antitoneOn_of_deriv_nonpos on Icc s_star t₀
  have hConvex : Convex ℝ (Set.Icc s_star t₀) := convex_Icc _ _
  have hIcc_sub_Ioo' : Set.Icc s_star t₀ ⊆ Set.Ioo (0 : ℝ) T := fun s ⟨h1, h2⟩ =>
    ⟨lt_of_lt_of_le ht_pos (le_trans hs_star_t_le h1),
      lt_of_le_of_lt h2 ht₀_T⟩
  have hM_cont_Icc' : ContinuousOn M (Set.Icc s_star t₀) :=
    hM_cont.mono hIcc_sub_Ioo'
  -- For each t' ∈ interior Icc s_star t₀ = Ioo s_star t₀: M > threshold, hence
  -- DifferentiableAt M t' with deriv ≤ 0.
  have hM_deriv_Ioo :
      ∀ t' ∈ Set.Ioo s_star t₀,
        DifferentiableAt ℝ M t' ∧ deriv M t' ≤ 0 := by
    intro t' ht'
    have ht'_in_Ioc : t' ∈ Set.Ioc s_star t₀ := ⟨ht'.1, ht'.2.le⟩
    have ht'_gt : threshold < M t' := hM_gt_on_Ioc t' ht'_in_Ioc
    have ht'_in_Ioo : t' ∈ Set.Ioo (0 : ℝ) T :=
      ⟨lt_of_lt_of_le ht_pos (le_trans hs_star_t_le ht'.1.le),
        lt_of_lt_of_le ht'.2 ht₀_T.le⟩
    obtain ⟨d, hd_nonpos, hd⟩ := hM_deriv t' ht'_in_Ioo ht'_gt
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    exact hd_nonpos
  have hDiff_Ioo : DifferentiableOn ℝ M (Set.Ioo s_star t₀) := fun t' ht' =>
    (hM_deriv_Ioo t' ht').1.differentiableWithinAt
  have hDeriv_nonpos : ∀ t' ∈ interior (Set.Icc s_star t₀), deriv M t' ≤ 0 := by
    intro t' ht'
    rw [interior_Icc] at ht'
    exact (hM_deriv_Ioo t' ht').2
  have hAntitone : AntitoneOn M (Set.Icc s_star t₀) := by
    apply antitoneOn_of_deriv_nonpos hConvex hM_cont_Icc'
    · rw [interior_Icc]
      exact hDiff_Ioo
    · exact hDeriv_nonpos
  -- Apply antitone at s_star and t₀
  have : M t₀ ≤ M s_star := hAntitone
    (Set.left_mem_Icc.mpr hs_star_le_t₀)
    (Set.right_mem_Icc.mpr hs_star_le_t₀)
    hs_star_le_t₀
  linarith
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.Paper2 Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.IntervalDomainExistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- `intervalDomainClassicalRegularity` restricts from a longer horizon to a
shorter horizon. -/
lemma intervalDomainClassicalRegularity_mono
    {Tshort Tlong : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hTL : Tshort ≤ Tlong)
    (hreg : intervalDomainClassicalRegularity Tlong u v) :
    intervalDomainClassicalRegularity Tshort u v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact hreg.1 t ⟨ht.1, lt_of_lt_of_le ht.2 hTL⟩
  · intro x t ht
    obtain ⟨hdiff, hcontU, hcontV⟩ :=
      hreg.2.1 x t ⟨ht.1, lt_of_lt_of_le ht.2 hTL⟩
    exact ⟨hdiff,
      hcontU.mono (Set.Ioo_subset_Ioo_right hTL),
      hcontV.mono (Set.Ioo_subset_Ioo_right hTL)⟩
  · obtain ⟨hjU, hjV⟩ := hreg.2.2.1
    exact ⟨hjU.mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hTL) (le_refl _)),
      hjV.mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hTL) (le_refl _))⟩
  · intro t ht
    exact hreg.2.2.2.1 t ⟨ht.1, lt_of_lt_of_le ht.2 hTL⟩
  · intro t ht
    exact hreg.2.2.2.2.1 t ⟨ht.1, lt_of_lt_of_le ht.2 hTL⟩
  · obtain ⟨hjU, hjV⟩ := hreg.2.2.2.2.2.1
    exact ⟨hjU.mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hTL) (le_refl _)),
      hjV.mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hTL) (le_refl _))⟩
  · obtain ⟨hjU, hjV⟩ := hreg.2.2.2.2.2.2
    exact ⟨hjU.mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hTL) (le_refl _)),
      hjV.mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hTL) (le_refl _))⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma intervalDomainLift_eventuallyEq_of_pointwise_eq
    {f g : intervalDomainPoint → ℝ}
    (hfg : ∀ x : intervalDomainPoint, f x = g x)
    {x : intervalDomainPoint} (hx : x ∈ intervalDomain.inside) :
    intervalDomainLift f =ᶠ[nhds x.1] intervalDomainLift g := by
  have hEqOn : Set.EqOn (intervalDomainLift f) (intervalDomainLift g)
      (Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    unfold intervalDomainLift
    simp [hyIcc, hfg ⟨y, hyIcc⟩]
  exact Set.EqOn.eventuallyEq_of_mem hEqOn (isOpen_Ioo.mem_nhds hx)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma intervalDomainLift_deriv_eventuallyEq_of_pointwise_eq
    {f g : intervalDomainPoint → ℝ}
    (hfg : ∀ x : intervalDomainPoint, f x = g x)
    {x : intervalDomainPoint} (hx : x ∈ intervalDomain.inside) :
    (fun y => deriv (intervalDomainLift f) y) =ᶠ[nhds x.1]
      (fun y => deriv (intervalDomainLift g) y) := by
  have hEqOn : Set.EqOn
      (fun y => deriv (intervalDomainLift f) y)
      (fun y => deriv (intervalDomainLift g) y)
      (Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hy_inside : (⟨y, hyIcc⟩ : intervalDomainPoint) ∈ intervalDomain.inside := hy
    exact Filter.EventuallyEq.deriv_eq
      (intervalDomainLift_eventuallyEq_of_pointwise_eq hfg hy_inside)
  exact Set.EqOn.eventuallyEq_of_mem hEqOn (isOpen_Ioo.mem_nhds hx)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma intervalDomainTimeDeriv_eq_of_Ioo_eq
    {T t : ℝ} {u U : ℝ → intervalDomainPoint → ℝ}
    (hEq : ∀ s, 0 < s → s < T → u s = U s)
    (ht0 : 0 < t) (htT : t < T) (x : intervalDomainPoint) :
    intervalDomain.timeDeriv u t x = intervalDomain.timeDeriv U t x := by
  have hEqOn : Set.EqOn (fun s => u s x) (fun s => U s x) (Set.Ioo (0 : ℝ) T) := by
    intro s hs
    exact congrFun (hEq s hs.1 hs.2) x
  have heventually :
      (fun s => u s x) =ᶠ[nhds t] (fun s => U s x) :=
    Set.EqOn.eventuallyEq_of_mem hEqOn
      (isOpen_Ioo.mem_nhds ⟨ht0, htT⟩)
  change deriv (fun s : ℝ => u s x) t = deriv (fun s : ℝ => U s x) t
  exact Filter.EventuallyEq.deriv_eq heventually
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma intervalDomainLaplacian_eq_of_pointwise_eq
    {f g : intervalDomainPoint → ℝ}
    (hfg : ∀ x : intervalDomainPoint, f x = g x)
    {x : intervalDomainPoint} (hx : x ∈ intervalDomain.inside) :
    intervalDomainLaplacian f x = intervalDomainLaplacian g x := by
  change deriv (fun y : ℝ => deriv (intervalDomainLift f) y) x.1 =
    deriv (fun y : ℝ => deriv (intervalDomainLift g) y) x.1
  exact Filter.EventuallyEq.deriv_eq
    (intervalDomainLift_deriv_eventuallyEq_of_pointwise_eq hfg hx)
end Chemotaxis.IntervalDomainExistence
end
end

section
open MeasureTheory Filter Topology Set
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Choosing a ball inside `(0,T)`.**  If `τ ∈ Ioo 0 T` then there is a
positive radius `δ` with `Metric.ball τ δ ⊆ Ioo 0 T`.  This is the geometric
fact that makes the localization work: on this ball, every time is an interior
time, so the `.2.2.2.1` differentiability conjunct of
`intervalDomainClassicalRegularity` applies at *every* `s` in the ball, giving
the (D1) hypothesis of `intervalIntegral_hasDerivAt_time_of_local`. -/
theorem exists_ball_subset_Ioo
    {τ T : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball τ δ ⊆ Set.Ioo (0 : ℝ) T := by
  have hopen : IsOpen (Set.Ioo (0 : ℝ) T) := isOpen_Ioo
  obtain ⟨δ, hδpos, hsub⟩ := Metric.isOpen_iff.mp hopen τ hτ
  exact ⟨δ, hδpos, hsub⟩
end Chemotaxis.IntervalUnderIntegralLeibniz
end
end

section
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Rewrite a subtype power integral as the corresponding lift power integral. -/
theorem intervalDomain_integral_rpow_eq_lift_integral
    {q : ℝ} {f : intervalDomain.Point → ℝ} :
    intervalDomain.integral (fun x => f x ^ q) =
      ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q := by
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x : intervalDomain.Point => f x ^ q) y) =
    ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q
  refine intervalIntegral.integral_congr ?_
  intro y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hy
  simp [intervalDomainLift, hyIcc]
end Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
end
end

section
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A jointly-continuous space-time field on the open-time/closed-space slab,
restricted to a fixed interior time, is continuous in space on `[0,1]`. -/
theorem intervalDomain_continuousOn_timeSlice
    {g : ℝ → ℝ → ℝ} {T t : ℝ}
    (hg : ContinuousOn (Function.uncurry g)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1))
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun x => g t x) (Set.Icc (0 : ℝ) 1) := by
  have hmap : ContinuousOn (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hsub : Set.MapsTo (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun x hx => Set.mk_mem_prod ht hx
  exact hg.comp hmap hsub
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A closed time-slab `[t−δ,t+δ] ⊆ (0,T)` together with the open ball, for a
positive radius `δ`. -/
theorem exists_closedSlab_subset
    {t T : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball t δ ⊆ Set.Ioo (0 : ℝ) T ∧
      Set.Icc (t - δ) (t + δ) ⊆ Set.Ioo (0 : ℝ) T := by
  obtain ⟨δ', hδ'pos, hsub'⟩ := exists_ball_subset_Ioo ht
  refine ⟨δ' / 2, by positivity, ?_, ?_⟩
  · exact subset_trans (Metric.ball_subset_ball (by linarith)) hsub'
  · intro x hx
    apply hsub'
    rw [Metric.mem_ball, Real.dist_eq]
    rw [Set.mem_Icc] at hx
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainLpEnergy_eq_powerEnergy_of_pos
    {q t : ℝ} {u : ℝ → intervalDomain.Point → ℝ}
    (hpos : ∀ x : intervalDomain.Point, 0 < u t x) :
    intervalDomainLpEnergy q u t = intervalDomainPowerEnergy q u t := by
  unfold intervalDomainLpEnergy intervalDomainPowerEnergy
  change intervalDomainIntegral (fun x => |u t x| ^ q) = _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le (zero_le_one)] at hy
  simp [intervalDomainLift, hy, abs_of_pos (hpos ⟨y, hy⟩)]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem timeDeriv_isGenuine
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {x : intervalDomain.Point} (_hx : (x.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s : ℝ => u s x) (intervalDomain.timeDeriv u t x) t := by
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => u s x) t :=
    (hreg.2.1 x t ht).1.1
  simpa [intervalDomain, intervalDomainClassicalRegularity] using hdiff.hasDerivAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem power_hasDerivAt_interior
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun r => (intervalDomainLift (u r) y) ^ q)
      (intervalDomainPowerDeriv q u s y) s := by
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
  set x : intervalDomain.Point := ⟨y, hyIcc⟩ with hx
  have hlift : ∀ r : ℝ, intervalDomainLift (u r) y = u r x := by
    intro r
    simp [intervalDomainLift, hyIcc, hx]
  have hslice := timeDeriv_isGenuine hsol (x := x) hy hs
  have hpow := hslice.rpow_const (p := q)
    (Or.inl (ne_of_gt (_root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol hs.1 hs.2 x)))
  have hfun : (fun r : ℝ => (intervalDomainLift (u r) y) ^ q) =
      fun r : ℝ => (u r x) ^ q := by
    funext r
    rw [hlift r]
  rw [hfun]
  unfold intervalDomainPowerDeriv
  rw [hlift s, show (fun r : ℝ => intervalDomainLift (u r) y) =
      (fun r : ℝ => u r x) from funext hlift]
  refine hpow.congr_deriv ?_
  change deriv (fun r : ℝ => u r x) s * q * u s x ^ (q - 1) =
    q * u s x ^ (q - 1) * deriv (fun r : ℝ => u r x) s
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem powerDeriv_continuousOn
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) :
    ContinuousOn (Function.uncurry (intervalDomainPowerDeriv q u))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hU := hsol.regularity.2.2.2.2.2.2.1
  have hUt := hsol.regularity.2.2.2.2.2.1.1
  have hne : ∀ z ∈ Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u z.1) z.2 ≠ 0 := by
    intro z hz
    rcases Set.mem_prod.mp hz with ⟨ht, hx⟩
    let x : intervalDomain.Point := ⟨z.2, hx⟩
    have hpos : 0 < u z.1 x := _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht.1 ht.2 x
    exact ne_of_gt (by simpa [intervalDomainLift, hx] using hpos)
  have hpow := hU.rpow_const (p := q - 1) (fun z hz => Or.inl (hne z hz))
  have hconst : ContinuousOn (fun _ : ℝ × ℝ => q)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := continuousOn_const
  have hprod := hconst.mul (hpow.mul hUt)
  refine hprod.congr ?_
  intro z hz
  simp [intervalDomainPowerDeriv, Function.uncurry]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem power_continuousOn_timeSlice
    {p : CM2Params} {T q t : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun y => (intervalDomainLift (u t) y) ^ q)
      (Set.Icc (0 : ℝ) 1) := by
  have hU := intervalDomain_continuousOn_timeSlice
    hsol.regularity.2.2.2.2.2.2.1 ht
  exact hU.rpow_const (fun y hy => Or.inl (ne_of_gt (by
    let x : intervalDomain.Point := ⟨y, hy⟩
    have hpos : 0 < u t x := _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht.1 ht.2 x
    simpa [intervalDomainLift, hy] using hpos)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem powerEnergy_hasDerivAt
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s => intervalDomainPowerEnergy q u s)
      (∫ y in (0 : ℝ)..1, intervalDomainPowerDeriv q u t y) t := by
  obtain ⟨δ, hδ, hball, hIcc⟩ := exists_closedSlab_subset ht
  have hjoint := powerDeriv_continuousOn (q := q) hsol
  have hslab := hjoint.mono (Set.prod_mono hIcc (le_refl _))
  have hslice := intervalDomain_continuousOn_timeSlice hjoint ht
  have hF'_meas : AEStronglyMeasurable
      (intervalDomainPowerDeriv q u t) intervalDomainInteriorMeasure :=
    (hslice.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hF_int : IntervalIntegrable
      (fun y => (intervalDomainLift (u t) y) ^ q) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact power_continuousOn_timeSlice (q := q) hsol ht
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun y => (intervalDomainLift (u s) y) ^ q)
        intervalDomainInteriorMeasure := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ((power_continuousOn_timeSlice (q := q) hsol hs).mono
      Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  obtain ⟨bound, hbound_int, h_bound⟩ :=
    exists_bound_of_continuousOn_slab hδ hslab
  have h_diff : ∀ᵐ y ∂intervalDomainInteriorMeasure,
      ∀ s ∈ Metric.ball t δ,
        HasDerivAt (fun r => (intervalDomainLift (u r) y) ^ q)
          (intervalDomainPowerDeriv q u s y) s := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    exact Filter.Eventually.of_forall (fun y hy s hs =>
      power_hasDerivAt_interior hsol hy (hball hs))
  exact intervalIntegral_hasDerivAt_time_of_local hδ hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open MeasureTheory intervalIntegral Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open scoped Topology BigOperators
namespace Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Convert an interval-domain power integral to the raw lift integral. -/
theorem intervalDomain_integral_power_lift
    {f : intervalDomainPoint → ℝ} {a : ℝ} :
    intervalDomain.integral (fun x => f x ^ a) =
      ∫ y in (0 : ℝ)..1, intervalDomainLift f y ^ a := by
  change intervalDomainIntegral (fun x => f x ^ a) =
    ∫ y in (0 : ℝ)..1, intervalDomainLift f y ^ a
  rw [intervalDomainIntegral]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
  simp [intervalDomainLift, hy]
end
end Chemotaxis.Paper2
end

section
open MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open Chemotaxis.IntervalFullKernelRegularity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Continuity of `deriv (lift f)` on the closed `[0,1]` from closed-`C²` and the
genuine endpoint Neumann values `derivWithin (lift f) [0,1] {0,1} = 0`. -/
theorem deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    {f : intervalDomainPoint → ℝ}
    (hf : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
    (hdw0 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 0 = 0)
    (hdw1 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 1 = 0) :
    ContinuousOn (deriv (intervalDomainLift f)) (Set.Icc (0:ℝ) 1) := by
  refine (continuousOn_derivWithin_of_contDiffOn_two hf).congr ?_
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rw [← hx0, deriv_intervalDomainLift_eq_zero_at_zero, hdw0]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · rw [hx1, deriv_intervalDomainLift_eq_zero_at_one, hdw1]
    · exact deriv_eq_derivWithin_interior ⟨hx0, hx1⟩
end Chemotaxis.Paper2
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology BigOperators
namespace Chemotaxis.IntervalResolverLaplacianTransfer
noncomputable section
open Chemotaxis.Paper2 Chemotaxis.PDE Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.Paper2 (liftRepr clamp01 clamp01_continuous clamp01_mem clamp01_eq_self liftRepr_eq_on_Icc
  liftRepr_continuous cosineCoeffs_congr_on_Icc cosineCoeffs_liftRepr
  fourierCoeff_reflCircle_summable_of_repr solution_lift_pos source_contDiffOn_Icc
  source_deriv_endpoint_eq_zero source_deriv_tendsto_endpoint
  sourceCoeffQuadraticDecay_of_solution rpow_lipschitz_on_Icc_zeroM_of_one_le_gamma)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalCosineInversion (intervalCosine_hasSum_pointwise intervalCosineCoeff_summable_abs reflCircle)
open Chemotaxis.HeatKernelGradientEstimates (unitIntervalNeumannCosineCoeff)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Pointwise identity `deriv (resolverGradReal p u) y = intervalNeumannResolverRLap p u ⟨y,hy⟩`**
on `Icc 0 1`, under `SourceCoeffQuadraticDecay`.  Direct corollary of
`resolverGradReal_hasDerivAt_RLap`. -/
theorem deriv_resolverGradReal_eq_RLap
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    deriv (fun z : ℝ => resolverGradReal p u z) y =
      intervalNeumannResolverRLap p u ⟨y, hy⟩ :=
  (resolverGradReal_hasDerivAt_RLap hdecay hy).deriv
end
end Chemotaxis.IntervalResolverLaplacianTransfer
end

section
open MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology BigOperators
namespace Chemotaxis.IntervalResolverSpatialC2
noncomputable section
open Chemotaxis.PDE
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalDuhamelClosedC2
open Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **`ContDiffOn` on `[0,1]`** for the resolver cosine series, the `Icc`-restricted
form of `resolverR_contDiff_two`. -/
theorem resolverR_contDiffOn_Icc
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u) :
    ContDiffOn ℝ 2
      (fun x : ℝ => ∑' k : ℕ,
        (intervalNeumannResolverCoeff p u k).re * cosineMode k x)
      (Set.Icc (0 : ℝ) 1) :=
  (resolverR_contDiff_two hdecay).contDiffOn
end
end Chemotaxis.IntervalResolverSpatialC2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem solution_lift_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  exact (_root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht.1 ht.2 ⟨x, hx⟩).trans_eq
    (intervalDomainLift_apply_of_mem (u t) hx).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem bddAbove_range_abs_diff_of_bddAbove
    {f g : intervalDomain.Point → ℝ}
    (hf : BddAbove (Set.range (fun x => |f x|)))
    (hg : BddAbove (Set.range (fun x => |g x|))) :
    BddAbove (Set.range (fun x => |f x - g x|)) := by
  obtain ⟨Mf, hMf⟩ := hf
  obtain ⟨Mg, hMg⟩ := hg
  refine ⟨Mf + Mg, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (abs_sub (f x) (g x)).trans
    (add_le_add (hMf ⟨x, rfl⟩) (hMg ⟨x, rfl⟩))
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Chemotaxis.Paper2
open Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.PDE (intervalNeumannResolverWeight intervalNeumannResolverWeight_nonneg)
open Chemotaxis.IntervalResolverSpatialC2 (resolverWeight_summable)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Local target-time differentiation of a resolver-weighted cosine series.

On an open preconnected time set `I`, assume each coefficient `a · k` has
derivative `adot · k`, while coefficient values and derivatives have bounds
uniform in `k` and time.  Summability of the resolver weights then gives
termwise differentiation at every target time in `I`.

The constants need not be separately assumed nonnegative: the proof uses
`|A|` and `|D|` as summable majorants. -/
theorem resolverWeightedCosineSeries_hasDerivAt_of_local_uniform
    (p : CM2Params) {I : Set ℝ} (hI_open : IsOpen I)
    (hI_preconnected : IsPreconnected I)
    {a adot : ℝ → ℕ → ℝ} {A D : ℝ}
    (ha_deriv : ∀ k s, s ∈ I →
      HasDerivAt (fun r : ℝ => a r k) (adot s k) s)
    (ha_bound : ∀ s ∈ I, ∀ k, |a s k| ≤ A)
    (hadot_bound : ∀ s ∈ I, ∀ k, |adot s k| ≤ D)
    {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    HasDerivAt
      (fun s : ℝ => ∑' k : ℕ,
        a s k * intervalNeumannResolverWeight p k * cosineMode k x)
      (∑' k : ℕ,
        adot t k * intervalNeumannResolverWeight p k * cosineMode k x)
      t := by
  let derivMajorant : ℕ → ℝ := fun k =>
    |D| * intervalNeumannResolverWeight p k
  have hderivMajorant : Summable derivMajorant := by
    simpa [derivMajorant] using
      (resolverWeight_summable p).mul_left |D|
  have hterm_deriv : ∀ k s, s ∈ I →
      HasDerivAt
        (fun r : ℝ =>
          a r k * intervalNeumannResolverWeight p k * cosineMode k x)
        (adot s k * intervalNeumannResolverWeight p k * cosineMode k x) s := by
    intro k s hs
    simpa only [mul_assoc] using
      (ha_deriv k s hs).mul_const
        (intervalNeumannResolverWeight p k * cosineMode k x)
  have hterm_deriv_bound : ∀ k s, s ∈ I →
      ‖adot s k * intervalNeumannResolverWeight p k * cosineMode k x‖ ≤
        derivMajorant k := by
    intro k s hs
    rw [Real.norm_eq_abs]
    have hweight : 0 ≤ intervalNeumannResolverWeight p k :=
      intervalNeumannResolverWeight_nonneg p k
    have hDk : |adot s k| ≤ |D| :=
      (hadot_bound s hs k).trans (le_abs_self D)
    have hcos : |cosineMode k x| ≤ 1 := by
      unfold cosineMode
      exact Real.abs_cos_le_one _
    calc
      |adot s k * intervalNeumannResolverWeight p k * cosineMode k x|
          = |adot s k| * intervalNeumannResolverWeight p k *
              |cosineMode k x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hweight]
      _ ≤ |D| * intervalNeumannResolverWeight p k * 1 := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right hDk hweight) hcos
            (abs_nonneg _) (mul_nonneg (abs_nonneg D) hweight)
      _ = derivMajorant k := by simp [derivMajorant]
  have hvalue_summable : Summable (fun k : ℕ =>
      a t k * intervalNeumannResolverWeight p k * cosineMode k x) := by
    apply Summable.of_norm_bounded
      (g := fun k : ℕ => |A| * intervalNeumannResolverWeight p k)
      ((resolverWeight_summable p).mul_left |A|)
    intro k
    rw [Real.norm_eq_abs]
    have hweight : 0 ≤ intervalNeumannResolverWeight p k :=
      intervalNeumannResolverWeight_nonneg p k
    have hAk : |a t k| ≤ |A| :=
      (ha_bound t ht k).trans (le_abs_self A)
    have hcos : |cosineMode k x| ≤ 1 := by
      unfold cosineMode
      exact Real.abs_cos_le_one _
    calc
      |a t k * intervalNeumannResolverWeight p k * cosineMode k x|
          = |a t k| * intervalNeumannResolverWeight p k *
              |cosineMode k x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hweight]
      _ ≤ |A| * intervalNeumannResolverWeight p k * 1 := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right hAk hweight) hcos
            (abs_nonneg _) (mul_nonneg (abs_nonneg A) hweight)
      _ = |A| * intervalNeumannResolverWeight p k := by ring
  exact hasDerivAt_tsum_of_isPreconnected
    hderivMajorant hI_open hI_preconnected
    hterm_deriv hterm_deriv_bound ht hvalue_summable ht
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of a resolver-weighted cosine series on a time-space slab.

Each coefficient is only required to be continuous on the supplied time set
`I`; a single bound uniform in time and mode yields the Weierstrass majorant
`|A| * resolverWeight k`. -/
theorem resolverWeightedCosineSeries_continuousOn_prod_Icc
    (p : CM2Params) {I : Set ℝ} {a : ℝ → ℕ → ℝ} {A : ℝ}
    (ha_cont : ∀ k, ContinuousOn (fun s : ℝ => a s k) I)
    (ha_bound : ∀ s ∈ I, ∀ k, |a s k| ≤ A) :
    ContinuousOn
      (fun q : ℝ × ℝ => ∑' k : ℕ,
        a q.1 k * intervalNeumannResolverWeight p k * cosineMode k q.2)
      (I ×ˢ Set.Icc (0 : ℝ) 1) := by
  apply continuousOn_tsum
  · intro k
    have htime : ContinuousOn (fun q : ℝ × ℝ => a q.1 k)
        (I ×ˢ Set.Icc (0 : ℝ) 1) :=
      (ha_cont k).comp continuous_fst.continuousOn
        (fun q hq => (Set.mem_prod.mp hq).1)
    have hcos : Continuous (fun q : ℝ × ℝ => cosineMode k q.2) := by
      unfold cosineMode
      fun_prop
    exact (htime.mul continuousOn_const).mul hcos.continuousOn
  · exact (resolverWeight_summable p).mul_left |A|
  · intro k q hq
    obtain ⟨ht, _hx⟩ := Set.mem_prod.mp hq
    rw [Real.norm_eq_abs]
    have hweight : 0 ≤ intervalNeumannResolverWeight p k :=
      intervalNeumannResolverWeight_nonneg p k
    have hAk : |a q.1 k| ≤ |A| :=
      (ha_bound q.1 ht k).trans (le_abs_self A)
    have hcos : |cosineMode k q.2| ≤ 1 := by
      unfold cosineMode
      exact Real.abs_cos_le_one _
    calc
      |a q.1 k * intervalNeumannResolverWeight p k * cosineMode k q.2|
          = |a q.1 k| * intervalNeumannResolverWeight p k *
              |cosineMode k q.2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hweight]
      _ ≤ |A| * intervalNeumannResolverWeight p k * 1 := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right hAk hweight) hcos
            (abs_nonneg _) (mul_nonneg (abs_nonneg A) hweight)
      _ = |A| * intervalNeumannResolverWeight p k := by ring
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem deriv_v_continuousOn_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn (deriv (intervalDomainLift (v t))) (Set.Icc (0 : ℝ) 1) := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2
  have hdw0 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    let X0 : intervalDomain.Point := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have hbd : X0 ∈ intervalDomainM.boundary := Or.inl rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Ici (0 : ℝ)) 0 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X0] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (0 : ℝ)] Set.Ici 0 := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, le_of_lt hy⟩
    rwa [derivWithin_congr_set hsets]
  have hdw1 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 1 = 0 := by
    let X1 : intervalDomain.Point := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    have hbd : X1 ∈ intervalDomainM.boundary := Or.inr rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Iic (1 : ℝ)) 1 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X1] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (1 : ℝ)] Set.Iic 1 := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨le_of_lt hy, h⟩
    rwa [derivWithin_congr_set hsets]
  exact deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    hV.1 hdw0 hdw1
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem descentVGradient_intervalIntegrable
    {p : CM2Params} {T t r eta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable (fun x =>
      intervalDomainLift (u t) x ^ r *
        |deriv (intervalDomainLift (v t)) x| ^ 2 *
        (1 + intervalDomainLift (v t) x) ^ (-eta)) volume 0 1 := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hU := solution_lift_continuousOn_Icc hsol ht
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hdV := deriv_v_continuousOn_Icc hsol ht0 htT
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg := lift_v_nonneg_Icc hsol ht0 htT
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact ((hU.rpow_const (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul
    (hdV.abs.pow 2)).mul
    ((continuousOn_const.add hV).rpow_const (fun x hx => Or.inl
      (ne_of_gt (show 0 < 1 + intervalDomainLift (v t) x by
        linarith [hVnonneg x hx]))))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem descentMixed_intervalIntegrable
    {p : CM2Params} {T t r beta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable (fun x =>
      intervalDomainLift (u t) x ^ (r - 1) *
        |deriv (intervalDomainLift (u t)) x| *
        |deriv (intervalDomainLift (v t)) x| *
        (1 + intervalDomainLift (v t) x) ^ (-beta)) volume 0 1 := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hU2 := (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hU := hU2.continuousOn
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hdU := (deriv_lift_contDiffOn_one_Icc hU2
    (derivWithin_left_zero hsol ht0 htT u (Or.inl rfl))
    (derivWithin_right_zero hsol ht0 htT u (Or.inl rfl))).continuousOn
  have hdV := deriv_v_continuousOn_Icc hsol ht0 htT
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg := lift_v_nonneg_Icc hsol ht0 htT
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact ((((hU.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul hdU.abs).mul hdV.abs).mul
    ((continuousOn_const.add hV).rpow_const (fun x hx => Or.inl
      (ne_of_gt (show 0 < 1 + intervalDomainLift (v t) x by
        linarith [hVnonneg x hx])))))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem descent_pointwise_young
    {U UX VX B C eps pExp r beta : ℝ}
    (hU : 0 < U) (hB : 0 < B) (heps : 0 < eps) :
    C * (U ^ (r - 1) * |UX| * |VX| * B ^ (-beta)) ≤
      eps * (U ^ (pExp - 2) * |UX| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          (U ^ (2 * r - pExp) * |VX| ^ 2 * B ^ (-(2 * beta))) := by
  let X := U ^ ((pExp - 2) / 2) * |UX|
  let Y := C * U ^ (r - pExp / 2) * |VX| * B ^ (-beta)
  have hyoung : X * Y ≤ eps * X ^ 2 + Y ^ 2 / (4 * eps) := by
    have h4 : 0 < 4 * eps := by positivity
    have hsquare : 0 ≤ (2 * eps * X - Y) ^ 2 / (4 * eps) := by positivity
    have hid : eps * X ^ 2 + Y ^ 2 / (4 * eps) - X * Y =
        (2 * eps * X - Y) ^ 2 / (4 * eps) := by
      field_simp
      ring
    linarith
  have hXY : X * Y = C * (U ^ (r - 1) * |UX| * |VX| * B ^ (-beta)) := by
    dsimp [X, Y]
    have hp : U ^ ((pExp - 2) / 2) * U ^ (r - pExp / 2) = U ^ (r - 1) := by
      rw [← Real.rpow_add hU]
      congr 1
      ring
    rw [show U ^ ((pExp - 2) / 2) * |UX| *
        (C * U ^ (r - pExp / 2) * |VX| * B ^ (-beta)) =
      C * (U ^ ((pExp - 2) / 2) * U ^ (r - pExp / 2)) *
        |UX| * |VX| * B ^ (-beta) by ring, hp]
    ring
  have hX2 : X ^ 2 = U ^ (pExp - 2) * |UX| ^ 2 := by
    dsimp [X]
    rw [mul_pow, ← Real.rpow_mul_natCast hU.le ((pExp - 2) / 2) 2]
    congr 1
    ring_nf
  have hY2 : Y ^ 2 / (4 * eps) =
      (C ^ 2 / (4 * eps)) *
        (U ^ (2 * r - pExp) * |VX| ^ 2 * B ^ (-(2 * beta))) := by
    dsimp [Y]
    have hUpow : (U ^ (r - pExp / 2)) ^ (2 : ℕ) = U ^ (2 * r - pExp) := by
      rw [← Real.rpow_mul_natCast hU.le]
      congr 1
      ring
    have hBpow : (B ^ (-beta)) ^ (2 : ℕ) = B ^ (-(2 * beta)) := by
      rw [← Real.rpow_mul_natCast hB.le]
      congr 1
      ring
    rw [show (C * U ^ (r - pExp / 2) * |VX| * B ^ (-beta)) ^ 2 =
      C ^ 2 * (U ^ (r - pExp / 2)) ^ 2 * |VX| ^ 2 *
        (B ^ (-beta)) ^ 2 by ring, hUpow, hBpow]
    ring
  calc
    C * (U ^ (r - 1) * |UX| * |VX| * B ^ (-beta)) = X * Y := hXY.symm
    _ ≤ eps * X ^ 2 + Y ^ 2 / (4 * eps) := hyoung
    _ = eps * (U ^ (pExp - 2) * |UX| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          (U ^ (2 * r - pExp) * |VX| ^ 2 * B ^ (-(2 * beta))) := by
      rw [hX2, hY2]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem descentMixed_young_beta
    {p : CM2Params} {T t pExp r C eps beta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (heps : 0 < eps) :
    C * descentMixed r beta u v t ≤
      eps * (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ (pExp - 2) *
          |deriv (intervalDomainLift (u t)) x| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          descentVGradient (2 * r - pExp) (2 * beta) u v t := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x := by
    simpa [V] using lift_v_nonneg_Icc hsol ht0 htT
  have hDint : IntervalIntegrable (fun x =>
      U x ^ (pExp - 2) * |deriv U x| ^ 2) volume 0 1 := by
    have hU2 := (hsol.regularity.2.2.2.2.1 t ht).1.1
    have hdU := (deriv_lift_contDiffOn_one_Icc hU2
      (derivWithin_left_zero hsol ht0 htT u (Or.inl rfl))
      (derivWithin_right_zero hsol ht0 htT u (Or.inl rfl))).continuousOn
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (hU2.continuousOn.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul (hdU.abs.pow 2)
  have hMixInt := descentMixed_intervalIntegrable
    (r := r) (beta := beta) hsol ht0 htT
  have hIInt := descentVGradient_intervalIntegrable
    (r := 2 * r - pExp) (eta := 2 * beta) hsol ht0 htT
  unfold descentMixed descentVGradient
  rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have hright : IntervalIntegrable (fun x =>
      eps * (U x ^ (pExp - 2) * |deriv U x| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          (U x ^ (2 * r - pExp) * |deriv V x| ^ 2 *
            (1 + V x) ^ (-(2 * beta)))) volume 0 1 :=
    (hDint.const_mul eps).add (hIInt.const_mul (C ^ 2 / (4 * eps)))
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      C * (U x ^ (r - 1) * |deriv U x| * |deriv V x| *
        (1 + V x) ^ (-beta)) ≤
      eps * (U x ^ (pExp - 2) * |deriv U x| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          (U x ^ (2 * r - pExp) * |deriv V x| ^ 2 *
            (1 + V x) ^ (-(2 * beta))) := by
    intro x hx
    simpa [mul_assoc] using descent_pointwise_young
      (U := U x) (UX := deriv U x) (VX := deriv V x) (B := 1 + V x)
      (C := C) (eps := eps) (pExp := pExp) (r := r) (beta := beta)
      (hUpos x hx) (by linarith [hVnonneg x hx]) heps
  calc
    _ ≤ ∫ x in (0 : ℝ)..1,
        eps * (U x ^ (pExp - 2) * |deriv U x| ^ 2) +
          (C ^ 2 / (4 * eps)) *
            (U x ^ (2 * r - pExp) * |deriv V x| ^ 2 *
              (1 + V x) ^ (-(2 * beta))) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (hMixInt.const_mul C) hright hpoint
    _ = _ := by
      rw [intervalIntegral.integral_add (hDint.const_mul eps)
        (hIInt.const_mul (C ^ 2 / (4 * eps)))]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem descentMixed_young
    {p : CM2Params} {T t pExp r C eps : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (heps : 0 < eps) :
    C * descentMixed r p.β u v t ≤
      eps * (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ (pExp - 2) *
          |deriv (intervalDomainLift (u t)) x| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          descentVGradient (2 * r - pExp) (2 * p.β) u v t := by
  exact descentMixed_young_beta hsol ht0 htT heps
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem signedCross_abs_le_descentMixed
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    |lpSignedCrossIntegralM p pExp u v t| ≤
      descentMixed (pExp + p.m - 1) p.β u v t := by
  unfold lpSignedCrossIntegralM descentMixed
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x := by
    simpa [V] using lift_v_nonneg_Icc hsol ht0 htT
  calc
    |∫ x in (0 : ℝ)..1,
        U x ^ (pExp + p.m - 2) * deriv U x * deriv V x /
          (1 + V x) ^ p.β| ≤
      ∫ x in (0 : ℝ)..1,
        |U x ^ (pExp + p.m - 2) * deriv U x * deriv V x /
          (1 + V x) ^ p.β| :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ = ∫ x in (0 : ℝ)..1,
        U x ^ (pExp + p.m - 1 - 1) * |deriv U x| * |deriv V x| *
          (1 + V x) ^ (-p.β) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hB : 0 < 1 + V x := by linarith [hVnonneg x hx]
      change |U x ^ (pExp + p.m - 2) * deriv U x * deriv V x /
          (1 + V x) ^ p.β| =
        U x ^ (pExp + p.m - 1 - 1) * |deriv U x| * |deriv V x| *
          (1 + V x) ^ (-p.β)
      rw [abs_div, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (hUpos x hx).le _),
        abs_of_pos (Real.rpow_pos_of_pos hB _),
        Real.rpow_neg hB.le]
      simp only [div_eq_mul_inv]
      dsimp [U]
      ring_nf
    _ = _ := by rfl
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
open Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the interval, binding the formal dimension field to one reduces the
paper's `q_*` to `max{1,alpha/2}`. -/
lemma theorem13CriticalQStar_eq_interval
    (p : CM2Params) (hN : p.N = 1) :
    theorem13CriticalQStar p = max 1 (p.α / 2) := by
  simp [theorem13CriticalQStar, hN]
end Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.Paper2.IntervalDomainEnergyStep
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem lpEnergy_eq_lift_power_of_solution
    {p : CM2Params} {T t q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpEnergy q u t =
      ∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ q := by
  rw [intervalDomainLpEnergy_eq_powerEnergy_of_pos
    (fun x => _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT x)]
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem weightedDissipation_eq_lift
    (q : ℝ) (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) :
    intervalDomainLpWeightedGradientDissipation q u t =
      ∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ (q - 2) *
          |deriv (intervalDomainLift (u t)) x| ^ 2 := by
  unfold intervalDomainLpWeightedGradientDissipation
  unfold intervalDomain intervalDomainIntegral
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  simp [intervalDomainLift, intervalDomainGradNorm, hx, sq_abs]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem lpEnergy_hasDerivAt_of_solution
    {p : CM2Params} {T t q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    HasDerivAt (fun s => intervalDomainLpEnergy q u s)
      (deriv (fun s => intervalDomainLpEnergy q u s) t) t := by
  have hpow := powerEnergy_hasDerivAt (q := q) hsol ⟨ht0, htT⟩
  have heq : (fun s => intervalDomainLpEnergy q u s) =ᶠ[nhds t]
      fun s => intervalDomainPowerEnergy q u s := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, htT⟩] with s hs
    exact intervalDomainLpEnergy_eq_powerEnergy_of_pos
      (fun x => _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol hs.1 hs.2 x)
  exact (heq.hasDerivAt_iff.mpr hpow).differentiableAt.hasDerivAt
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A global linear damping inequality controls the target power after time
one.  No initial trace estimate is needed in this late-time reducer. -/
theorem lp_power_bounded_global_after_one_of_linear_damping
    {p : CM2Params} {pExp D : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (hp : 1 < pExp)
    (hdamp : ∀ t, 0 < t →
      (1 / pExp) * deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
        intervalDomainLpEnergy pExp u t ≤ D) :
    ∃ C, ∀ t, 1 ≤ t →
      intervalDomainM.integral (fun x => (u t x) ^ pExp) ≤ C := by
  let E : ℝ → ℝ := fun s => intervalDomainLpEnergy pExp u s
  let K : ℝ := max 0 D
  have hDK : D ≤ K := le_max_right _ _
  have hsol2 : IsPaper2ClassicalSolution intervalDomainM p 2 u v :=
    hglobal.classical (by norm_num)
  let E1 : ℝ := E 1
  let C : ℝ := max K E1
  refine ⟨C, ?_⟩
  intro t ht1
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have htT : t < T := by dsimp [T]; linarith
  have hsol : IsPaper2ClassicalSolution intervalDomainM p T u v :=
    hglobal.classical hT
  have hEcont : ContinuousOn E (Set.Ioo (0 : ℝ) T) := by
    intro s hs
    exact (lpEnergy_hasDerivAt_of_solution hsol hs.1 hs.2).continuousAt.continuousWithinAt
  have hEderiv : ∀ s ∈ Set.Ioo (0 : ℝ) T, K < E s →
      ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt E d s := by
    intro s hs hKs
    have hD := hdamp s hs.1
    have hinv : 0 < 1 / pExp := one_div_pos.mpr (zero_lt_one.trans hp)
    refine ⟨deriv E s, ?_, ?_⟩
    · dsimp [E] at hD ⊢
      nlinarith
    · simpa [E] using lpEnergy_hasDerivAt_of_solution hsol hs.1 hs.2
  have hEt : E t ≤ C := by
    by_cases hle : E t ≤ K
    · exact hle.trans (le_max_left _ _)
    · push Not at hle
      rcases eq_or_lt_of_le ht1 with rfl | ht1lt
      · exact le_max_right _ _
      · have habove : ∀ s ∈ Set.Ioc (0 : ℝ) t, K < E s :=
          threshold_persists_below_of_hasDerivAt_nonpos
            ht0 htT hEcont hEderiv hle
        have hsubIoo : Set.Icc (1 : ℝ) t ⊆ Set.Ioo (0 : ℝ) T :=
          fun z hz => ⟨lt_of_lt_of_le zero_lt_one hz.1,
            lt_of_le_of_lt hz.2 htT⟩
        have hanti : AntitoneOn E (Set.Icc (1 : ℝ) t) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
            (hEcont.mono hsubIoo)
          · intro z hz
            rw [interior_Icc] at hz
            have hd := lpEnergy_hasDerivAt_of_solution (q := pExp) hsol
              (lt_trans zero_lt_one hz.1) (lt_trans hz.2 htT)
            exact hd.differentiableAt.differentiableWithinAt
          · intro z hz
            rw [interior_Icc] at hz
            have hzIoo : z ∈ Set.Ioo (0 : ℝ) T :=
              ⟨lt_trans zero_lt_one hz.1, lt_trans hz.2 htT⟩
            have hzIoc : z ∈ Set.Ioc (0 : ℝ) t :=
              ⟨lt_trans zero_lt_one hz.1, hz.2.le⟩
            obtain ⟨d, hd, hder⟩ := hEderiv z hzIoo (habove z hzIoc)
            rw [hder.deriv]
            exact hd
        exact (hanti (Set.left_mem_Icc.mpr ht1)
          (Set.right_mem_Icc.mpr ht1) ht1).trans (le_max_right _ _)
  have hdomain : intervalDomainM.integral (fun x => (u t x) ^ pExp) = E t := by
    change intervalDomain.integral (fun x => (u t x) ^ pExp) = E t
    rw [show E t = ∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ pExp by
      dsimp [E]
      exact lpEnergy_eq_lift_power_of_solution hsol ht0 htT]
    exact intervalDomain_integral_rpow_eq_lift_integral
  rw [hdomain]
  exact hEt
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Division form of the weighted signal-gradient integral. -/
theorem descentVGradient_eq_div
    {p : CM2Params} {T t r eta : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    descentVGradient r eta u v t =
      ∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ r *
          (|deriv (intervalDomainLift (v t)) x| ^ 2 /
            (1 + intervalDomainLift (v t) x) ^ eta) := by
  unfold descentVGradient
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  have hbase : 0 < 1 + intervalDomainLift (v t) x := by
    have hv := lift_v_nonneg_Icc hsol ht0 htT x hx
    linarith
  change intervalDomainLift (u t) x ^ r *
      |deriv (intervalDomainLift (v t)) x| ^ 2 *
        (1 + intervalDomainLift (v t) x) ^ (-eta) =
    intervalDomainLift (u t) x ^ r *
      (|deriv (intervalDomainLift (v t)) x| ^ 2 /
        (1 + intervalDomainLift (v t) x) ^ eta)
  rw [Real.rpow_neg hbase.le]
  simp only [div_eq_mul_inv]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Alternative (ii) supplies a genuine finite-power bound at every selected
`P > 2`; no Corollary 2.1 or package field is used. -/
theorem strong_case_ii_lp_power_bounded_before
    {p : CM2Params} {T P : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hb : 0 < p.b) (hP : 2 < P) (hbeta : (1 / 2 : ℝ) ≤ p.β)
    (hgap : 2 * p.m + p.γ - 2 < p.α) :
    LpPowerBoundedBefore intervalDomainM P T u := by
  obtain ⟨_hD, hdamp⟩ :=
    strong_case_ii_lp_energy_damping hsol hb hP hbeta hgap
  exact lp_power_bounded_before_of_linear_damping hu₀ hsol htrace
    (lt_trans one_lt_two hP) zero_lt_one (by simpa using hdamp)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Alternative (i) supplies a genuine finite-power bound at every selected
`P > 2`. -/
theorem strong_case_i_lp_power_bounded_before
    {p : CM2Params} {T P : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hb : 0 < p.b) (hchi : 0 ≤ p.χ₀) (hP : 2 < P)
    (hgap : p.m + p.γ - 1 < p.α) :
    LpPowerBoundedBefore intervalDomainM P T u := by
  obtain ⟨_hD, hdamp⟩ :=
    strong_case_i_lp_energy_damping hsol hb hchi hP hgap
  exact lp_power_bounded_before_of_linear_damping hu₀ hsol htrace
    (lt_trans one_lt_two hP) zero_lt_one (by simpa using hdamp)
end Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
end
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
open Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem critical_case_iii_lp_power_bounded_before
    {p : CM2Params} {T P : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hchi : 0 < p.χ₀) (hbeta : 0 ≤ p.β)
    (hcrit : p.α = p.m + p.γ - 1) (hP : 1 < P)
    (hcoef : criticalCaseIIICoefficient p P < p.b) :
    LpPowerBoundedBefore intervalDomainM P T u := by
  obtain ⟨_hD, hdamp⟩ := critical_case_iii_lp_energy_damping
    hsol hchi hbeta hcrit hP hcoef
  exact lp_power_bounded_before_of_linear_damping hu₀ hsol htrace
    hP zero_lt_one (by simpa using hdamp)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem critical_case_iv_lp_power_bounded_before
    {p : CM2Params} {T P : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hbeta : (1 / 2 : ℝ) ≤ p.β)
    (hcrit : p.α = 2 * p.m + p.γ - 2) (hP : 1 < P)
    (hvalid : 2 - 2 * p.m < P)
    (hcoef : criticalCaseIVCoefficient p P < p.b) :
    LpPowerBoundedBefore intervalDomainM P T u := by
  obtain ⟨_hD, hdamp⟩ := critical_case_iv_lp_energy_damping
    hsol hbeta hcrit hP hvalid hcoef
  exact lp_power_bounded_before_of_linear_damping hu₀ hsol htrace
    hP zero_lt_one (by simpa using hdamp)
end Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed
end
end

section
open MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.PDE
open Chemotaxis.IntervalDomainExistence
open Chemotaxis.IntervalMildSourceDecay
open Chemotaxis.IntervalResolverLaplacianTransfer
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalResolverWeakBounds
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.CosineSpectrum
open Chemotaxis.IntervalCosineInversion
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalCoupledRegularityBootstrap
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Positivity of the concrete resolver from a nonnegative continuous slice. -/
theorem coupledChemical_nonneg
    (p : CM2Params) {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hu_nonneg :
      ∀ t, 0 < t → t < T → ∀ x : intervalDomainPoint, 0 ≤ u t x)
    (hu_cont : ∀ t, 0 < t → t < T → Continuous (u t))
    {t : ℝ} (ht : 0 < t) (htT : t < T) (x : intervalDomainPoint) :
    0 ≤ coupledChemicalConcentration p u t x := by
  unfold coupledChemicalConcentration
  have hw_cont : Continuous (u t) := hu_cont t ht htT
  have hw_nonneg : ∀ y : intervalDomainPoint, 0 ≤ u t y :=
    hu_nonneg t ht htT
  have hcont_on :
      ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrestrict :
        Set.domRestrict (Set.Icc (0 : ℝ) 1) (intervalDomainLift (u t)) =
          u t := by
      ext ⟨y, hy⟩
      simp [Set.domRestrict, intervalDomainLift, hy]
    rw [hrestrict]
    exact hw_cont
  have hcont_src :
      Continuous (fun y : intervalDomainPoint => p.ν * (u t y) ^ p.γ) :=
    continuous_const.mul (hw_cont.rpow_const (fun _ => Or.inr p.hγ.le))
  set clip : ℝ → intervalDomainPoint := fun y =>
    ⟨max 0 (min y 1), le_max_left 0 _,
      max_le (by norm_num) (min_le_right y 1)⟩
  have hclip_cont : Continuous clip :=
    Continuous.subtype_mk
      (continuous_const.max (continuous_id.min continuous_const)) _
  set f : ℝ → ℝ :=
    (fun y : intervalDomainPoint => p.ν * (u t y) ^ p.γ) ∘ clip
  have hf_cont : Continuous f := hcont_src.comp hclip_cont
  have hf_nonneg : ∀ z, 0 ≤ f z := fun _ =>
    mul_nonneg p.hν.le (Real.rpow_nonneg (hw_nonneg _) _)
  have hf_coeff : ∀ k, cosineCoeffs f k =
      (intervalNeumannResolverSourceCoeff p (u t) k).re := by
    intro k
    have hsrc_eq :
        (intervalNeumannResolverSourceCoeff p (u t) k).re =
          cosineCoeffs (fun y => p.ν * intervalDomainLift (u t) y ^ p.γ) k := by
      simp [cosineCoeffs, intervalNeumannResolverSourceCoeff,
        Complex.ofReal_re]
    rw [hsrc_eq]
    exact _root_.Chemotaxis.Paper2.cosineCoeffs_congr_on_Icc (fun y hy => by
      simp only [f, Function.comp, clip]
      have hclip_eq : max 0 (min y 1) = y := by
        rw [min_eq_left hy.2, max_eq_right hy.1]
      simp only [hclip_eq, intervalDomainLift, dif_pos hy]) k
  have ha_sq : Summable (fun k => (cosineCoeffs f k) ^ 2) := by
    have h := resolverSourceCoeff_re_sq_summable_of_continuousOn p hcont_on
    simp only [intervalNeumannResolverSourceCoeff_zero, sub_zero] at h
    exact h.congr (fun k => by rw [hf_coeff])
  exact intervalNeumannResolverR_nonneg_of_nonneg_source
    hf_cont hf_nonneg hf_coeff ha_sq x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Cosine source-value reconstruction for a closed `C²` positive slice. -/
theorem sourceValue_eq_powerSource_of_closedC2_neumann
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hC2 : ContDiffOn ℝ 2 (intervalDomainLift u) (Set.Icc (0 : ℝ) 1))
    (hN0 : Filter.Tendsto (deriv (intervalDomainLift u))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hN1 : Filter.Tendsto (deriv (intervalDomainLift u))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0))
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift u x)
    (y : intervalDomainPoint) :
    intervalNeumannResolverSourceValue p u y =
      p.ν * intervalDomainLift u y.1 ^ p.γ := by
  classical
  set g : ℝ → ℝ := fun x => p.ν * intervalDomainLift u x ^ p.γ with hg
  have hC2g : ContDiffOn ℝ 2 g (Set.Icc (0 : ℝ) 1) := by
    simpa [g] using powerSource_contDiffOn_Icc (p := p) hC2 hpos
  have hbc0 : deriv g 0 = 0 := by
    simpa [g] using
      powerSource_deriv_endpoint_eq_zero (p := p) (u := u) hpos (Or.inl rfl)
  have hbc1 : deriv g 1 = 0 := by
    simpa [g] using
      powerSource_deriv_endpoint_eq_zero (p := p) (u := u) hpos (Or.inr rfl)
  obtain ⟨htend0, htend1⟩ :=
    powerSource_deriv_tendsto_endpoint_of_neumann
      (p := p) (u := u) hC2 hpos hN0 hN1
  have hgC0 : ContinuousOn g (Set.Icc (0 : ℝ) 1) := hC2g.continuousOn
  set G : ℝ → ℝ := fun x => g (clamp01 x) with hGdef
  have hGcont : Continuous G := by
    refine continuousOn_univ.mp ?_
    refine hgC0.comp clamp01_continuous.continuousOn ?_
    intro x _; exact clamp01_mem x
  have hGeqOn : ∀ x ∈ Set.Icc (0 : ℝ) 1, G x = g x := by
    intro x hx
    change g (clamp01 x) = g x
    rw [clamp01_eq_self hx]
  have hGsum : Summable (fun n : ℤ => fourierCoeff (reflCircle G) n) :=
    fourierCoeff_reflCircle_summable_of_repr
      hGcont hC2g hGeqOn htend0 htend1 hbc0 hbc1
  have hcoeff_eq : ∀ k : ℕ,
      (intervalNeumannResolverSourceCoeff p u k).re = cosineCoeffs G k := by
    intro k
    have h1 : (intervalNeumannResolverSourceCoeff p u k).re =
        cosineCoeffs g k := by
      simp only [intervalNeumannResolverSourceCoeff, Complex.ofReal_re,
        cosineCoeffs, hg]
    rw [h1]
    exact _root_.Chemotaxis.Paper2.cosineCoeffs_congr_on_Icc (fun x hx => (hGeqOn x hx).symm) k
  set S : ℝ → ℝ := fun x =>
    ∑' k : ℕ, (intervalNeumannResolverSourceCoeff p u k).re *
      Real.cos ((k : ℝ) * Real.pi * x) with hSdef
  have habs : Summable fun k : ℕ => |cosineCoeffs G k| :=
    intervalCosineCoeff_summable_abs G hGcont hGsum
  have habs' :
      Summable fun k : ℕ => |(intervalNeumannResolverSourceCoeff p u k).re| := by
    refine habs.congr (fun k => ?_)
    rw [hcoeff_eq]
  have hScont : Continuous S := by
    refine continuous_tsum (fun k => ?_) habs' (fun k x => ?_)
    · exact continuous_const.mul (Real.continuous_cos.comp (by fun_prop))
    · rw [Real.norm_eq_abs, abs_mul]
      have hcos : |Real.cos ((k : ℝ) * Real.pi * x)| ≤ 1 :=
        Real.abs_cos_le_one _
      calc |(intervalNeumannResolverSourceCoeff p u k).re| *
              |Real.cos ((k : ℝ) * Real.pi * x)|
          ≤ |(intervalNeumannResolverSourceCoeff p u k).re| * 1 :=
            mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
        _ = |(intervalNeumannResolverSourceCoeff p u k).re| := mul_one _
  have hSeq_int : ∀ x ∈ Set.Ioo (0 : ℝ) 1, S x = g x := by
    intro x hx
    have hinv :
        HasSum (fun k => unitIntervalCosineMode k x * cosineCoeffs G k) (G x) :=
      intervalCosine_hasSum_pointwise G hGcont hx hGsum
    have hterm : ∀ k : ℕ,
        unitIntervalCosineMode k x * cosineCoeffs G k =
          (intervalNeumannResolverSourceCoeff p u k).re *
            Real.cos ((k : ℝ) * Real.pi * x) := by
      intro k
      rw [← hcoeff_eq k]
      unfold unitIntervalCosineMode
      ring
    have hinv' :
        HasSum
          (fun k => (intervalNeumannResolverSourceCoeff p u k).re *
            Real.cos ((k : ℝ) * Real.pi * x))
          (G x) :=
      hinv.congr_fun (fun k => (hterm k).symm)
    have hSx : S x = G x := hinv'.tsum_eq
    rw [hSx, hGeqOn x (Set.Ioo_subset_Icc_self hx)]
  have hSeq_closed : ∀ x ∈ Set.Icc (0 : ℝ) 1, S x = g x := by
    have hcl : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 :=
      closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Ioo_subset_Icc_self
    have hts : Set.Icc (0 : ℝ) 1 ⊆ closure (Set.Ioo (0 : ℝ) 1) := hcl.ge
    have hEq : Set.EqOn S g (Set.Ioo (0 : ℝ) 1) := fun x hx => hSeq_int x hx
    have hclosed : Set.EqOn S g (Set.Icc (0 : ℝ) 1) :=
      hEq.of_subset_closure hScont.continuousOn hgC0 hsub hts
    intro x hx
    exact hclosed hx
  change S y.1 = g y.1
  exact hSeq_closed y.1 y.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Convert closed `C²` and endpoint derivative limits into the formal
`normalDeriv = 0` boundary statement. -/
theorem normalDeriv_zero_of_closedC2_neumann
    {w : intervalDomainPoint → ℝ}
    (hC2 : ContDiffOn ℝ 2 (intervalDomainLift w) (Set.Icc (0 : ℝ) 1))
    (hN0 : Filter.Tendsto (deriv (intervalDomainLift w))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hN1 : Filter.Tendsto (deriv (intervalDomainLift w))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0))
    {x : intervalDomainPoint} (hx : x ∈ intervalDomain.boundary) :
    intervalDomain.normalDeriv w x = 0 := by
  change intervalDomainNormalDeriv w x = 0
  have hdiff : DifferentiableOn ℝ (intervalDomainLift w) (Set.Ioo (0 : ℝ) 1) :=
    (hC2.differentiableOn (by norm_num)).mono Set.Ioo_subset_Icc_self
  have hcont0 :
      ContinuousWithinAt (intervalDomainLift w) (Set.Ioo (0 : ℝ) 1) 0 :=
    (hC2.continuousOn 0 (by constructor <;> norm_num)).mono
      Set.Ioo_subset_Icc_self
  have hcont1 :
      ContinuousWithinAt (intervalDomainLift w) (Set.Ioo (0 : ℝ) 1) 1 :=
    (hC2.continuousOn 1 (by constructor <;> norm_num)).mono
      Set.Ioo_subset_Icc_self
  have hmem0 : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num,
      fun z hz => ⟨hz.2, hz.1⟩⟩
  have hmem1 : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, by norm_num,
      fun z hz => ⟨hz.1, hz.2⟩⟩
  rcases hx with h0 | h1
  · unfold intervalDomainNormalDeriv
    rw [if_pos h0]
    exact (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hcont0 hmem0 hN0).derivWithin
      (uniqueDiffWithinAt_Ici (0 : ℝ))
  · unfold intervalDomainNormalDeriv
    rw [if_neg (by rw [h1]; norm_num), if_pos h1]
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hcont1 hmem1 hN1).derivWithin
      (uniqueDiffWithinAt_Iic (1 : ℝ))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The resolver laplacian equals the `RLap` series on the open interval. -/
theorem resolver_laplacian_eq_RLap_of_sourceDecay
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u)
    {x : intervalDomainPoint} (hx : x ∈ intervalDomain.inside) :
    intervalDomain.laplacian (intervalNeumannResolverR p u) x =
      intervalNeumannResolverRLap p u x := by
  change intervalDomainLaplacian (intervalNeumannResolverR p u) x =
    intervalNeumannResolverRLap p u x
  unfold intervalDomainLaplacian
  have hxIcc : x.1 ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  have hloc :
      deriv (intervalDomainLift (intervalNeumannResolverR p u))
        =ᶠ[𝓝 x.1] resolverGradReal p u := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo hx] with y hy
    classical
    set S : ℝ → ℝ := fun z =>
      ∑' k : ℕ, (intervalNeumannResolverCoeff p u k).re *
        Real.cos ((k : ℝ) * Real.pi * z) with hS
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
    have hSderiv :
        HasDerivAt S (intervalNeumannResolverRGrad p u ⟨y, hyIcc⟩) y := by
      rw [hS]
      exact solution_resolver_grad_hasDerivAt_of_sourceDecay hdecay hyIcc
    have hEq : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        intervalDomainLift (intervalNeumannResolverR p u) z = S z := by
      intro z hz
      have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hz
      simp only [intervalDomainLift, hzIcc, dif_pos]
      rw [resolverR_apply_eq, hS]
    have hlocS : intervalDomainLift (intervalNeumannResolverR p u) =ᶠ[𝓝 y] S := by
      refine Filter.eventuallyEq_of_mem ?_ hEq
      exact IsOpen.mem_nhds isOpen_Ioo hy
    rw [hlocS.deriv_eq, hSderiv.deriv, resolverGradReal_eq p u ⟨y, hyIcc⟩]
  rw [hloc.deriv_eq]
  exact deriv_resolverGradReal_eq_RLap hdecay hxIcc
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The concrete resolver has zero formal normal derivative on the boundary. -/
theorem resolver_normalDeriv_zero_of_sourceDecay
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u)
    {x : intervalDomainPoint} (hx : x ∈ intervalDomain.boundary) :
    intervalDomain.normalDeriv (intervalNeumannResolverR p u) x = 0 := by
  classical
  change intervalDomainNormalDeriv (intervalNeumannResolverR p u) x = 0
  set S : ℝ → ℝ := fun z =>
    ∑' k : ℕ, (intervalNeumannResolverCoeff p u k).re *
      Real.cos ((k : ℝ) * Real.pi * z) with hS
  have hS0 : HasDerivWithinAt S 0 (Set.Ici (0 : ℝ)) 0 := by
    have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> norm_num
    have h := solution_resolver_grad_hasDerivAt_of_sourceDecay hdecay h0Icc
    have hgrad0 : intervalNeumannResolverRGrad p u ⟨0, h0Icc⟩ = 0 := by
      rw [resolverRGrad_apply_eq]
      have hzero :
          (fun k : ℕ => (intervalNeumannResolverCoeff p u k).re *
            (-((k : ℝ) * Real.pi) *
              Real.sin ((k : ℝ) * Real.pi * (0 : ℝ)))) =
            fun _ => (0 : ℝ) := by
        funext k
        simp
      rw [hzero, tsum_zero]
    have hderiv : HasDerivAt S 0 0 := by
      simpa [S] using h.congr_deriv hgrad0
    exact hderiv.hasDerivWithinAt
  have hS1 : HasDerivWithinAt S 0 (Set.Iic (1 : ℝ)) 1 := by
    have h1Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> norm_num
    have h := solution_resolver_grad_hasDerivAt_of_sourceDecay hdecay h1Icc
    have hgrad1 : intervalNeumannResolverRGrad p u ⟨1, h1Icc⟩ = 0 := by
      rw [resolverRGrad_apply_eq]
      have hzero :
          (fun k : ℕ => (intervalNeumannResolverCoeff p u k).re *
            (-((k : ℝ) * Real.pi) *
              Real.sin ((k : ℝ) * Real.pi * (1 : ℝ)))) =
            fun _ => (0 : ℝ) := by
        funext k
        have hsin : Real.sin ((k : ℝ) * Real.pi) = 0 := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using Real.sin_nat_mul_pi k
        simp [hsin]
      rw [hzero, tsum_zero]
    have hderiv : HasDerivAt S 0 1 := by
      simpa [S] using h.congr_deriv hgrad1
    exact hderiv.hasDerivWithinAt
  have hEq0 :
      intervalDomainLift (intervalNeumannResolverR p u)
        =ᶠ[nhdsWithin (0 : ℝ) (Set.Ici 0)] S := by
    have hnear :
        ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ici 0),
          y ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with y hy0 hy1 using ⟨hy0, hy1⟩
    filter_upwards [hnear] with y hy
    simp only [intervalDomainLift, hy, dif_pos]
    rw [resolverR_apply_eq, hS]
  have hEq1 :
      intervalDomainLift (intervalNeumannResolverR p u)
        =ᶠ[nhdsWithin (1 : ℝ) (Set.Iic 1)] S := by
    have hnear :
        ∀ᶠ y in nhdsWithin (1 : ℝ) (Set.Iic 1),
          y ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ici_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with y hy1 hy0 using ⟨hy0, hy1⟩
    filter_upwards [hnear] with y hy
    simp only [intervalDomainLift, hy, dif_pos]
    rw [resolverR_apply_eq, hS]
  rcases hx with h0 | h1
  · unfold intervalDomainNormalDeriv
    rw [if_pos h0]
    have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> norm_num
    have hEqAt0 : intervalDomainLift (intervalNeumannResolverR p u) 0 = S 0 := by
      simp only [intervalDomainLift, h0Icc, dif_pos]
      rw [resolverR_apply_eq, hS]
    exact (hS0.congr_of_eventuallyEq hEq0 hEqAt0).derivWithin
      (uniqueDiffWithinAt_Ici (0 : ℝ))
  · unfold intervalDomainNormalDeriv
    rw [if_neg (by rw [h1]; norm_num), if_pos h1]
    have h1Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> norm_num
    have hEqAt1 : intervalDomainLift (intervalNeumannResolverR p u) 1 = S 1 := by
      simp only [intervalDomainLift, h1Icc, dif_pos]
      rw [resolverR_apply_eq, hS]
    exact (hS1.congr_of_eventuallyEq hEq1 hEqAt1).derivWithin
      (uniqueDiffWithinAt_Iic (1 : ℝ))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The concrete resolver solves the elliptic PDE once `u` has closed `C²`
and homogeneous endpoint derivative data. -/
theorem coupledChemical_ellipticPDE_of_closedC2_neumann
    (p : CM2Params) {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hpos : ∀ t x, 0 < t → t < T → 0 < u t x)
    (hC2 : ∀ t, 0 < t → t < T →
      ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1))
    (hN0 : ∀ t, 0 < t → t < T →
      Filter.Tendsto (deriv (intervalDomainLift (u t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hN1 : ∀ t, 0 < t → t < T →
      Filter.Tendsto (deriv (intervalDomainLift (u t)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) :
    ∀ t x, 0 < t → t < T → x ∈ intervalDomain.inside →
      0 = intervalDomain.laplacian (coupledChemicalConcentration p u t) x
        - p.μ * coupledChemicalConcentration p u t x
        + p.ν * (u t x) ^ p.γ := by
  intro t x ht htT hx
  have hpos_lift : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) y := by
    intro y hy
    simp only [intervalDomainLift, hy, dif_pos]
    exact hpos t ⟨y, hy⟩ ht htT
  have hdecay : SourceCoeffQuadraticDecay p (u t) :=
    sourceCoeffQuadraticDecay_of_closedC2_neumann_slice
      (hC2 t ht htT) (hN0 t ht htT) (hN1 t ht htT) hpos_lift
  have hRLap := intervalNeumannResolverRLap_elliptic_identity hdecay x
  have hlap :
      intervalDomain.laplacian (coupledChemicalConcentration p u t) x =
        intervalNeumannResolverRLap p (u t) x := by
    unfold coupledChemicalConcentration
    exact resolver_laplacian_eq_RLap_of_sourceDecay hdecay hx
  have hsource :
      intervalNeumannResolverSourceValue p (u t) x =
        p.ν * intervalDomainLift (u t) x.1 ^ p.γ :=
    sourceValue_eq_powerSource_of_closedC2_neumann
      (hC2 t ht htT) (hN0 t ht htT) (hN1 t ht htT) hpos_lift x
  have hxIcc : x.1 ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  rw [hlap, hRLap, hsource]
  have hxsub : (⟨x.1, hxIcc⟩ : intervalDomainPoint) = x := Subtype.ext rfl
  simp only [coupledChemicalConcentration, intervalDomainLift, hxIcc, dif_pos]
  rw [hxsub]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Boundary conditions for `u` and its concrete resolver from closed `C²`
and homogeneous endpoint derivative data for `u`. -/
theorem coupledChemical_neumannBC_of_closedC2_neumann
    (p : CM2Params) {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hpos : ∀ t x, 0 < t → t < T → 0 < u t x)
    (hC2 : ∀ t, 0 < t → t < T →
      ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1))
    (hN0 : ∀ t, 0 < t → t < T →
      Filter.Tendsto (deriv (intervalDomainLift (u t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hN1 : ∀ t, 0 < t → t < T →
      Filter.Tendsto (deriv (intervalDomainLift (u t)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) :
    ∀ t x, 0 < t → t < T → x ∈ intervalDomain.boundary →
      intervalDomain.normalDeriv (u t) x = 0 ∧
      intervalDomain.normalDeriv (coupledChemicalConcentration p u t) x = 0 := by
  intro t x ht htT hx
  have hpos_lift : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) y := by
    intro y hy
    simp only [intervalDomainLift, hy, dif_pos]
    exact hpos t ⟨y, hy⟩ ht htT
  have hdecay : SourceCoeffQuadraticDecay p (u t) :=
    sourceCoeffQuadraticDecay_of_closedC2_neumann_slice
      (hC2 t ht htT) (hN0 t ht htT) (hN1 t ht htT) hpos_lift
  constructor
  · exact normalDeriv_zero_of_closedC2_neumann
      (hC2 t ht htT) (hN0 t ht htT) (hN1 t ht htT) hx
  · change intervalDomainNormalDeriv (coupledChemicalConcentration p u t) x = 0
    unfold coupledChemicalConcentration
    exact resolver_normalDeriv_zero_of_sourceDecay hdecay hx
end Chemotaxis.IntervalCoupledRegularityBootstrap
end
end

section
open Chemotaxis.PDE
open MeasureTheory Filter Topology
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue unitIntervalCosineHeatSecondPointWeight)
open Chemotaxis.IntervalDuhamelClosedC2 (cosineCoeffSeries_contDiff_two cosineCoeffSeries_deriv2_eq
  cosineCoeffSeries_grad_hasDerivAt unitIntervalCosineHeatValue_spatial_second_deriv
  unitIntervalCosineHeatSecondPointWeight_eq_neg_eigenvalue_mul)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.FullKernelCosineExpansion (intervalFullSemigroupOperator_eq_cosineHeatValue_Icc)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
noncomputable section
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The propagator's second `x`-derivative equals the spectral second value on the
OPEN interval, via an open-neighbourhood `deriv`-congruence: `S(σ)h` and the
cosine heat value agree on the open `Ioo 0 1` (`…_eq_cosineHeatValue_Icc`), hence so
do their first derivatives near each interior point, hence the second derivatives at
each interior point coincide.  The spectral side is then `unitIntervalCosineHeatSecondValue`
(`unitIntervalCosineHeatValue_spatial_second_deriv`). -/
theorem intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo
    {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs h n| ≤ M) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun z : ℝ => deriv (fun w : ℝ => intervalFullSemigroupOperator σ h w) z) x
      = unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x := by
  -- The two functions agree on the open set `Ioo 0 1`.
  have hEqOn : Set.EqOn (fun w : ℝ => intervalFullSemigroupOperator σ h w)
      (fun w : ℝ => unitIntervalCosineHeatValue σ (cosineCoeffs h) w) (Set.Ioo (0:ℝ) 1) :=
    fun w hw => intervalFullSemigroupOperator_eq_cosineHeatValue_Icc hσ hh hM
      (Set.Ioo_subset_Icc_self hw)
  -- first derivatives agree near every interior point.
  have hderiv1 : Set.EqOn
      (deriv (fun w : ℝ => intervalFullSemigroupOperator σ h w))
      (deriv (fun w : ℝ => unitIntervalCosineHeatValue σ (cosineCoeffs h) w))
      (Set.Ioo (0:ℝ) 1) := by
    intro y hy
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hy) hEqOn)
  -- second derivatives at `x` coincide.
  have hstep : deriv (fun z : ℝ => deriv (fun w : ℝ => intervalFullSemigroupOperator σ h w) z) x
      = deriv (fun z : ℝ => deriv (fun w : ℝ => unitIntervalCosineHeatValue σ (cosineCoeffs h) w) z)
          x :=
    Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hx) hderiv1)
  rw [hstep, unitIntervalCosineHeatValue_spatial_second_deriv hσ hM]
end Chemotaxis.Paper2
end
end

section
open Filter Set Topology
open scoped Topology
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13CriticalThreshold
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma exists_right_of_continuousAt_lt
    {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousAt f a) (hab : f a < b) :
    ∃ x, a < x ∧ f x < b := by
  have hev : ∀ᶠ x in 𝓝[>] a, f x < b :=
    (hf.tendsto.mono_left inf_le_left).eventually (Iio_mem_nhds hab)
  have hright : ∀ᶠ x in 𝓝[>] a, a < x := self_mem_nhdsWithin
  have hboth : ∀ᶠ x in 𝓝[>] a, a < x ∧ f x < b := by
    filter_upwards [hright, hev] with x hx hfx
    exact ⟨hx, hfx⟩
  exact hboth.exists
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma criticalCaseIIICoefficient_continuousAt
    (p : CM2Params) {P : ℝ}
    (hden : P - 1 + p.m ≠ 0)
    (hs : 1 < (P + p.α) / p.γ) :
    ContinuousAt (criticalCaseIIICoefficient p) P := by
  unfold criticalCaseIIICoefficient
  exact
    ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
      (continuousAt_id.sub continuousAt_const |>.add continuousAt_const)
      hden).mul
      (continuousAt_const.add
        (continuousAt_const.mul
          (theorem13CriticalProfile_continuousAt p hs)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma criticalCaseIVCoefficient_continuousAt
    (p : CM2Params) {P : ℝ}
    (hs : 1 < (P + p.α) / p.γ) :
    ContinuousAt (criticalCaseIVCoefficient p) P := by
  unfold criticalCaseIVCoefficient
  exact
    ((((continuousAt_id.sub continuousAt_const).mul continuousAt_const).div_const 4).mul
      continuousAt_const).mul (theorem13CriticalProfile_continuousAt p hs)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma case_iii_qstar_prop_exponent
    (p : CM2Params) (_hN : p.N = 1)
    (hcrit : p.α = p.m + p.γ - 1) :
    1 < (theorem13CriticalQStar p + p.α) / p.γ := by
  have hq : 1 ≤ theorem13CriticalQStar p :=
    one_le_theorem13CriticalQStar p
  rw [one_lt_div p.hγ]
  rw [hcrit]
  linarith [p.hm]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma case_iii_qstar_coefficient_lt
    (p : CM2Params) (hN : p.N = 1)
    (hb : 0 < p.b) (hchi : 0 < p.χ₀) (hbeta : 0 ≤ p.β)
    (hcrit : p.α = p.m + p.γ - 1)
    (hthreshold :
      positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
        p.χ₀ <
          ((positivePart ((p.N : ℝ) * p.α - 2) + 2 * p.m) * p.b) /
            (positivePart ((p.N : ℝ) * p.α - 2) *
              (p.ν + Psi_beta p.β * theorem13CriticalK p))) :
    criticalCaseIIICoefficient p (theorem13CriticalQStar p) < p.b := by
  let d : ℝ := positivePart (p.α - 2)
  have hd : positivePart ((p.N : ℝ) * p.α - 2) = d := by
    simp [d, hN]
  rw [hd] at hthreshold
  have hs := case_iii_qstar_prop_exponent p hN hcrit
  have hK := theorem13CriticalK_eq_profile p hs
  have hqeq := theorem13CriticalQStar_eq_interval p hN
  by_cases hd0 : d = 0
  · have ha : p.α ≤ 2 := by
      have := positivePart_eq_zero_iff.mp (by simpa [d] using hd0)
      linarith
    have hmax : max 1 (p.α / 2) = 1 := max_eq_left (by linarith)
    rw [hqeq, hmax]
    simpa [criticalCaseIIICoefficient] using hb
  · have hdpos : 0 < d := lt_of_le_of_ne (positivePart_nonneg _) (Ne.symm hd0)
    have ha2 : 2 < p.α := by
      have := positivePart_pos_iff.mp (by simpa [d] using hdpos)
      linarith
    have hdeq : d = p.α - 2 := by
      dsimp [d]
      exact positivePart_eq_self_of_nonneg (by linarith)
    have hmax : max 1 (p.α / 2) = p.α / 2 := max_eq_right (by linarith)
    have hth := hthreshold.resolve_left hd0
    rw [hK] at hth
    have hpsi : 0 ≤ Psi_beta p.β := Psi_beta_nonneg hbeta
    have hprof : 0 < theorem13CriticalProfile p (theorem13CriticalQStar p) :=
      theorem13CriticalProfile_pos p hs
    have hA : 0 < p.ν + Psi_beta p.β *
        theorem13CriticalProfile p (theorem13CriticalQStar p) := by
      exact add_pos_of_pos_of_nonneg p.hν (mul_nonneg hpsi hprof.le)
    have hdm : 0 < d + 2 * p.m := by linarith [p.hm]
    have hmul := (lt_div_iff₀ (mul_pos hdpos hA)).mp hth
    have htarget :
        p.χ₀ * d / (d + 2 * p.m) *
            (p.ν + Psi_beta p.β *
              theorem13CriticalProfile p (theorem13CriticalQStar p)) < p.b := by
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ hdm).2 (by nlinarith)
    rw [hqeq, hmax]
    dsimp [criticalCaseIIICoefficient]
    rw [hqeq, hmax, hdeq] at htarget
    have hdenP : 0 < p.α / 2 - 1 + p.m := by linarith [p.hm]
    have hdenD : 0 < p.α - 2 + 2 * p.m := by linarith [p.hm]
    convert htarget using 1
    field_simp [hdenP.ne', hdenD.ne']
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma case_iv_qstar_prop_exponent
    (p : CM2Params)
    (hvalid : 2 - 2 * p.m < theorem13CriticalQStar p)
    (hcrit : p.α = 2 * p.m + p.γ - 2) :
    1 < (theorem13CriticalQStar p + p.α) / p.γ := by
  rw [one_lt_div p.hγ]
  rw [hcrit]
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem exists_case_iii_seed_exponent
    (p : CM2Params) (hN : p.N = 1)
    (hb : 0 < p.b) (hchi : 0 < p.χ₀) (hbeta : 0 ≤ p.β)
    (hcrit : p.α = p.m + p.γ - 1)
    (hthreshold :
      positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
        p.χ₀ <
          ((positivePart ((p.N : ℝ) * p.α - 2) + 2 * p.m) * p.b) /
            (positivePart ((p.N : ℝ) * p.α - 2) *
              (p.ν + Psi_beta p.β * theorem13CriticalK p))) :
    ∃ P, theorem13CriticalQStar p < P ∧
      criticalCaseIIICoefficient p P < p.b := by
  let qstar := theorem13CriticalQStar p
  have hs : 1 < (qstar + p.α) / p.γ :=
    case_iii_qstar_prop_exponent p hN hcrit
  have hden : qstar - 1 + p.m ≠ 0 := by
    have hq := one_le_theorem13CriticalQStar p
    exact ne_of_gt (by dsimp [qstar]; linarith [p.hm])
  have hcont : ContinuousAt (criticalCaseIIICoefficient p) qstar :=
    criticalCaseIIICoefficient_continuousAt p hden hs
  have hlt : criticalCaseIIICoefficient p qstar < p.b :=
    case_iii_qstar_coefficient_lt p hN hb hchi hbeta hcrit hthreshold
  exact exists_right_of_continuousAt_lt hcont hlt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem critical_case_iii_threshold_lp_seed
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hN : p.N = 1) (hb : 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hchi : 0 < p.χ₀) (hbeta : 0 ≤ p.β)
    (hcrit : p.α = p.m + p.γ - 1)
    (hthreshold :
      positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
        p.χ₀ <
          ((positivePart ((p.N : ℝ) * p.α - 2) + 2 * p.m) * p.b) /
            (positivePart ((p.N : ℝ) * p.α - 2) *
              (p.ν + Psi_beta p.β * theorem13CriticalK p))) :
    ∃ P, theorem13CriticalQStar p < P ∧
      LpPowerBoundedBefore intervalDomainM P T u := by
  obtain ⟨P, hqP, hcoef⟩ := exists_case_iii_seed_exponent
    p hN hb hchi hbeta hcrit hthreshold
  have hP : 1 < P :=
    lt_of_le_of_lt (one_le_theorem13CriticalQStar p) hqP
  exact ⟨P, hqP, critical_case_iii_lp_power_bounded_before
    hu₀ hsol htrace hchi hbeta hcrit hP hcoef⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma case_iv_qstar_coefficient_lt
    (p : CM2Params) (hN : p.N = 1)
    (hb : 0 < p.b) (hchi : 0 < p.χ₀)
    (hbeta : (1 / 2 : ℝ) ≤ p.β)
    (hcrit : p.α = 2 * p.m + p.γ - 2)
    (hvalid : 2 - 2 * p.m < theorem13CriticalQStar p)
    (hthreshold :
      positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
        p.χ₀ < Real.sqrt
          (8 * p.b /
            (positivePart ((p.N : ℝ) * p.α - 2) *
              Theta_beta (2 * p.β - 1) * theorem13CriticalK p))) :
    criticalCaseIVCoefficient p (theorem13CriticalQStar p) < p.b := by
  let d : ℝ := positivePart (p.α - 2)
  have hd : positivePart ((p.N : ℝ) * p.α - 2) = d := by
    simp [d, hN]
  rw [hd] at hthreshold
  have hs := case_iv_qstar_prop_exponent p hvalid hcrit
  have hK := theorem13CriticalK_eq_profile p hs
  have hqeq := theorem13CriticalQStar_eq_interval p hN
  by_cases hd0 : d = 0
  · have ha : p.α ≤ 2 := by
      have := positivePart_eq_zero_iff.mp (by simpa [d] using hd0)
      linarith
    have hmax : max 1 (p.α / 2) = 1 := max_eq_left (by linarith)
    rw [hqeq, hmax]
    simpa [criticalCaseIVCoefficient] using hb
  · have hdpos : 0 < d := lt_of_le_of_ne (positivePart_nonneg _) (Ne.symm hd0)
    have ha2 : 2 < p.α := by
      have := positivePart_pos_iff.mp (by simpa [d] using hdpos)
      linarith
    have hdeq : d = p.α - 2 := by
      dsimp [d]
      exact positivePart_eq_self_of_nonneg (by linarith)
    have hmax : max 1 (p.α / 2) = p.α / 2 := max_eq_right (by linarith)
    have hth := hthreshold.resolve_left hd0
    rw [hK] at hth
    let theta : ℝ := Theta_beta (2 * p.β - 1)
    have hbeta' : 0 ≤ 2 * p.β - 1 := by linarith
    have htheta : 0 < theta := Theta_beta_pos_of_nonneg hbeta'
    have hprof : 0 < theorem13CriticalProfile p (theorem13CriticalQStar p) :=
      theorem13CriticalProfile_pos p hs
    have hden : 0 < d * theta *
        theorem13CriticalProfile p (theorem13CriticalQStar p) := by
      exact mul_pos (mul_pos hdpos htheta) hprof
    have hR : 0 < 8 * p.b /
        (d * theta * theorem13CriticalProfile p (theorem13CriticalQStar p)) :=
      div_pos (by positivity) hden
    have hsqrt_sq : (Real.sqrt
        (8 * p.b /
          (d * theta * theorem13CriticalProfile p
            (theorem13CriticalQStar p)))) ^ 2 =
        8 * p.b /
          (d * theta * theorem13CriticalProfile p
            (theorem13CriticalQStar p)) := by
      exact Real.sq_sqrt hR.le
    have hchisq : p.χ₀ ^ 2 < 8 * p.b /
        (d * theta * theorem13CriticalProfile p
          (theorem13CriticalQStar p)) := by
      nlinarith [Real.sqrt_nonneg
        (8 * p.b /
          (d * theta * theorem13CriticalProfile p
            (theorem13CriticalQStar p)))]
    have hmul := (lt_div_iff₀ hden).mp hchisq
    have htarget : d * p.χ₀ ^ 2 / 8 * theta *
        theorem13CriticalProfile p (theorem13CriticalQStar p) < p.b := by
      have : d * p.χ₀ ^ 2 * theta *
          theorem13CriticalProfile p (theorem13CriticalQStar p) < 8 * p.b := by
        nlinarith
      nlinarith
    rw [hqeq, hmax]
    dsimp [criticalCaseIVCoefficient]
    rw [hqeq, hmax, hdeq] at htarget
    dsimp [theta] at htarget
    convert htarget using 1
    ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem exists_case_iv_seed_exponent
    (p : CM2Params) (hN : p.N = 1)
    (hb : 0 < p.b) (hchi : 0 < p.χ₀)
    (hbeta : (1 / 2 : ℝ) ≤ p.β)
    (hcrit : p.α = 2 * p.m + p.γ - 2)
    (hvalid : 2 - 2 * p.m < theorem13CriticalQStar p)
    (hthreshold :
      positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
        p.χ₀ < Real.sqrt
          (8 * p.b /
            (positivePart ((p.N : ℝ) * p.α - 2) *
              Theta_beta (2 * p.β - 1) * theorem13CriticalK p))) :
    ∃ P, theorem13CriticalQStar p < P ∧
      2 - 2 * p.m < P ∧ criticalCaseIVCoefficient p P < p.b := by
  let qstar := theorem13CriticalQStar p
  have hs : 1 < (qstar + p.α) / p.γ :=
    case_iv_qstar_prop_exponent p hvalid hcrit
  have hcont : ContinuousAt (criticalCaseIVCoefficient p) qstar :=
    criticalCaseIVCoefficient_continuousAt p hs
  have hlt : criticalCaseIVCoefficient p qstar < p.b :=
    case_iv_qstar_coefficient_lt p hN hb hchi hbeta hcrit hvalid hthreshold
  obtain ⟨P, hqP, hcoef⟩ := exists_right_of_continuousAt_lt hcont hlt
  exact ⟨P, hqP, hvalid.trans hqP, hcoef⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem critical_case_iv_threshold_lp_seed
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hN : p.N = 1) (hb : 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hchi : 0 < p.χ₀) (hbeta : (1 / 2 : ℝ) ≤ p.β)
    (hcrit : p.α = 2 * p.m + p.γ - 2)
    (hvalid : 2 - 2 * p.m < theorem13CriticalQStar p)
    (hthreshold :
      positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
        p.χ₀ < Real.sqrt
          (8 * p.b /
            (positivePart ((p.N : ℝ) * p.α - 2) *
              Theta_beta (2 * p.β - 1) * theorem13CriticalK p))) :
    ∃ P, theorem13CriticalQStar p < P ∧
      LpPowerBoundedBefore intervalDomainM P T u := by
  obtain ⟨P, hqP, hvalidP, hcoef⟩ := exists_case_iv_seed_exponent
    p hN hb hchi hbeta hcrit hvalid hthreshold
  have hP : 1 < P :=
    lt_of_le_of_lt (one_le_theorem13CriticalQStar p) hqP
  exact ⟨P, hqP, critical_case_iv_lp_power_bounded_before
    hu₀ hsol htrace hbeta hcrit hP hvalidP hcoef⟩
end Chemotaxis.Paper2.IntervalDomainTheorem13CriticalThreshold
end
end

section
open Chemotaxis.FullKernelCosineExpansion
open MeasureTheory
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator weightedHeatHessConst weightedHeatHessConst_nonneg
  cosineCoeffs)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue unitIntervalCosineHeatSecondValue_continuous)
open Chemotaxis.Paper2 (intervalNeumannHeatSemigroup neumannHeat_Linf_to_Ctheta gradSmoothingConst
  gradSmoothingConst_nonneg intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The propagator's second `x`-derivative `∂ₓₓS(σ)h`, written as the spectral second
value `unitIntervalCosineHeatSecondValue σ ĥ` — a globally `C²` cosine series, hence
CONTINUOUS on all of `ℝ` (incl. the endpoints `0,1`).  On the OPEN interior the two
agree (`intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo`); this spectral
form is the endpoint-robust representative used to close the `Icc` estimate. -/
theorem neumannHeatSecondValue_continuous {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ}
    {M : ℝ} (hM : ∀ n, |cosineCoeffs h n| ≤ M) :
    Continuous (fun x : ℝ => unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x) :=
  unitIntervalCosineHeatSecondValue_continuous hσ hM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The full Neumann semigroup only sees source values on `[0,1]`. -/
theorem intervalFullSemigroupOperator_congr_on_Icc {t : ℝ} {f g : ℝ → ℝ}
    (hfg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y = g y) (x : ℝ) :
    intervalFullSemigroupOperator t f x = intervalFullSemigroupOperator t g x := by
  unfold intervalFullSemigroupOperator
  refine MeasureTheory.integral_congr_ae ?_
  rw [Chemotaxis.IntervalDomain.intervalMeasure]
  refine (MeasureTheory.ae_restrict_iff' (by
    simp [Chemotaxis.IntervalDomain.intervalSet])).mpr ?_
  refine Filter.Eventually.of_forall (fun y hy => ?_)
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Chemotaxis.IntervalDomain.intervalSet] using hy
  simp [hfg y hyIcc]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The literal second derivative of the propagator equals the spectral second value
on the closed interval. -/
theorem intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc
    {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs h n| ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (fun z : ℝ => deriv
        (fun w : ℝ => intervalFullSemigroupOperator σ h w) z) x
      = unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x := by
  set S : ℝ → ℝ := fun w => intervalFullSemigroupOperator σ h w with hS
  set F : ℝ → ℝ := fun w => unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) w with hF
  have hS2 : ContDiff ℝ 2 S := by
    rw [hS]
    exact intervalFullSemigroupOperator_contDiff_two_of_bounded_coefficients
      hσ hh hM
  have hSderiv : ContDiff ℝ 1 (deriv S) := by
    simpa using (hS2.deriv' : ContDiff ℝ 1 (deriv S))
  have hLcont : Continuous (fun w : ℝ => deriv (fun z : ℝ => deriv S z) w) :=
    hSderiv.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  have hFcont : Continuous F := by
    rw [hF]
    exact neumannHeatSecondValue_continuous hσ hM
  have hEqOn : Set.EqOn
      (fun w : ℝ => deriv (fun z : ℝ => deriv S z) w) F
      (Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    rw [hS, hF]
    exact intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo hσ hh hM hy
  have hclos := hEqOn.closure hLcont hFcont
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hclos
  simpa [hS, hF] using hclos hx
end Chemotaxis.Paper2
end

section
open Chemotaxis.PDE
open Filter Set Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- At positive time, the target-time derivative of the full Neumann semigroup
is its literal second spatial derivative at every point of the closed interval.

This is the public endpoint-safe wrapper around
`unitIntervalCosineHeatValue_hasDerivAt_time` and
`intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc`. -/
theorem intervalFullSemigroupOperator_hasDerivAt_time_secondDeriv_Icc
    {t x : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ n, |cosineCoeffs f n| ≤ M)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun r : ℝ => intervalFullSemigroupOperator r f x)
      (deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator t f z) y) x)
      t := by
  have htime :
      HasDerivAt
        (fun r : ℝ => unitIntervalCosineHeatValue r (cosineCoeffs f) x)
        (unitIntervalCosineHeatSecondValue t (cosineCoeffs f) x) t :=
    Chemotaxis.IntervalDuhamelClosedC2.unitIntervalCosineHeatValue_hasDerivAt_time
      ht hM
  have htime_semigroup :
      HasDerivAt
        (fun r : ℝ => intervalFullSemigroupOperator r f x)
        (unitIntervalCosineHeatSecondValue t (cosineCoeffs f) x) t := by
    refine htime.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact
      Chemotaxis.FullKernelCosineExpansion.intervalFullSemigroupOperator_eq_cosineHeatValue_Icc
        hr hf hM hx
  rw [intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc ht hf hM hx]
  exact htime_semigroup
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Faithful subtype-datum form of the positive-time generator identity.

Continuity of `u₀` is the only datum hypothesis.  Compactness supplies a
coefficient bound internally.  The continuous clipped extension and the
zero-extension lift agree on `[0,1]`, which is all the full Neumann operator
sees. -/
theorem intervalFullSemigroupOperator_lift_hasDerivAt_time_secondDeriv_Icc
    {u₀ : intervalDomainPoint → ℝ} (hu₀ : Continuous u₀)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun r : ℝ =>
        intervalFullSemigroupOperator r (intervalDomainLift u₀) x)
      (deriv (fun y : ℝ => deriv
        (fun z : ℝ =>
          intervalFullSemigroupOperator t (intervalDomainLift u₀) z) y) x)
      t := by
  let f : ℝ → ℝ := fun y => u₀ (unitClip y)
  have hf : Continuous f := hu₀.comp unitClip_continuous
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  let C : ℝ := max B 0
  have hC : 0 ≤ C := by
    exact le_max_right B 0
  have hf_bound : ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ C := by
    intro y hy
    have hyB := hB y hy
    rw [Real.norm_eq_abs] at hyB
    exact hyB.trans (le_max_left B 0)
  have hcoeff : ∀ n, |cosineCoeffs f n| ≤ 2 * C :=
    cosineCoeffs_abs_le_of_continuous_bounded hf.continuousOn hC hf_bound
  have hmain :=
    intervalFullSemigroupOperator_hasDerivAt_time_secondDeriv_Icc
      ht hf hcoeff hx
  have hlift_eq : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift u₀ y = f y := by
    intro y hy
    simp [f, intervalDomainLift, hy, unitClip_of_mem hy]
  have hsemigroup : ∀ r z,
      intervalFullSemigroupOperator r (intervalDomainLift u₀) z =
        intervalFullSemigroupOperator r f z := by
    intro r z
    exact intervalFullSemigroupOperator_congr_on_Icc hlift_eq z
  have htime_eq :
      (fun r : ℝ =>
        intervalFullSemigroupOperator r (intervalDomainLift u₀) x) =
      (fun r : ℝ => intervalFullSemigroupOperator r f x) := by
    funext r
    exact hsemigroup r x
  have hspace_eq :
      (fun z : ℝ =>
        intervalFullSemigroupOperator t (intervalDomainLift u₀) z) =
      (fun z : ℝ => intervalFullSemigroupOperator t f z) := by
    funext z
    exact hsemigroup t z
  rw [htime_eq, hspace_eq]
  exact hmain
end Chemotaxis.Paper2
end
end

section
open MeasureTheory
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalCoupledRegularityBootstrap
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalDuhamelClosedC2
open Chemotaxis.IntervalFullKernelRegularity
open Chemotaxis.IntervalFullKernelInterchange
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalSemigroupNeumann
open Chemotaxis.Paper2
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainClassicalRegularity_of_atoms
    {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (A : IntervalClassicalRegularityAtoms T u v) :
    intervalDomainClassicalRegularity T u v := by
  exact ⟨A.interiorC2, A.timeC1, A.jointTimeDeriv, A.neumannLimits,
    A.closedC2, A.closedJointTimeDeriv, A.jointValue⟩
end Chemotaxis.IntervalCoupledRegularityBootstrap
end
end

section
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalConjugateChemFluxIntegrable (conjugateDuhamel_intervalIntegrable_of_measurable_bound)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- At every positive lag, the target-time derivative of the conjugate
operator is its literal second spatial derivative, including at the two
Neumann endpoints. -/
theorem intervalConjugateKernelOperator_hasDerivAt_time_secondDeriv_Icc
    {r : ℝ} (hr : 0 < r) {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun q : ℝ => intervalConjugateKernelOperator q Q x)
      (deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalConjugateKernelOperator r Q z) y) x)
      r := by
  have hr2 : 0 < r / 2 := by positivity
  let B : ℝ → ℝ := fun z => intervalConjugateKernelOperator (r / 2) Q z
  have hBdiff : Differentiable ℝ B := fun z =>
    (Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_hasDerivAt
      hr2 hQint hQbound z).differentiableAt
  have hBcont : Continuous B := hBdiff.continuous
  obtain ⟨M, hM⟩ :=
    intervalConjugateKernelOperator_cosineCoeff_bounded hr2 hQcont
  have hheat := intervalFullSemigroupOperator_hasDerivAt_time_secondDeriv_Icc
    (t := r / 2) (x := x) hr2 hBcont hM hx
  have hheat' :
      HasDerivAt
        (fun q : ℝ => intervalFullSemigroupOperator q B x)
        (deriv (fun y : ℝ => deriv
          (fun z : ℝ => intervalFullSemigroupOperator (r / 2) B z) y) x)
        (r - r / 2) := by
    simpa only [show r - r / 2 = r / 2 by ring] using hheat
  have hshift : HasDerivAt (fun q : ℝ => q - r / 2) 1 r :=
    (hasDerivAt_id r).sub_const (r / 2)
  have hfactored :
      HasDerivAt
        (fun q : ℝ => intervalFullSemigroupOperator (q - r / 2) B x)
        (deriv (fun y : ℝ => deriv
          (fun z : ℝ => intervalFullSemigroupOperator (r / 2) B z) y) x)
        r := by
    have hsimpa := hheat'.comp r hshift
    simp only [mul_one] at hsimpa ⊢; exact hsimpa
  have htimeEq :
      (fun q : ℝ => intervalFullSemigroupOperator (q - r / 2) B x) =ᶠ[nhds r]
        (fun q : ℝ => intervalConjugateKernelOperator q Q x) := by
    filter_upwards [Ioi_mem_nhds (by linarith : r / 2 < r)] with q hq
    have hlag : 0 < q - r / 2 := sub_pos.mpr hq
    simpa [B, show q - r / 2 + r / 2 = q by ring] using
      intervalFullSemigroupOperator_comp_conjugateKernel
        hlag hr2 hQcont hQint hQbound hx
  have hspaceEq :
      (fun z : ℝ => intervalFullSemigroupOperator (r / 2) B z) =ᶠ[nhds x]
        (fun z : ℝ => intervalConjugateKernelOperator r Q z) := by
    simpa [B] using
      intervalFullSemigroup_comp_conjugate_eventuallyEq_Icc
        hr hQcont hQint hQbound hx
  have hsecondEq :
      deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator (r / 2) B z) y) x =
        deriv (fun y : ℝ => deriv
          (fun z : ℝ => intervalConjugateKernelOperator r Q z) y) x :=
    hspaceEq.deriv.deriv_eq
  rw [← hsecondEq]
  exact hfactored.congr_of_eventuallyEq htimeEq.symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- A positive lower lag gives one constant dominating the actual target-time
derivative of every later conjugate slice. -/
theorem intervalConjugateKernelOperator_timeDeriv_abs_le_of_lower
    {d r : ℝ} (hd : 0 < d) (hdr : d ≤ r)
    {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |deriv (fun q : ℝ => intervalConjugateKernelOperator q Q x) r| ≤
      (5 * Real.sqrt 2 / 2) * (d / 2) ^ (-(1 : ℝ)) *
        (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
          (d / 2) ^ (-(1 / 2) : ℝ) * CQ) := by
  have hr : 0 < r := hd.trans_le hdr
  have hd2 : 0 < d / 2 := by positivity
  have hhalf : d / 2 ≤ r / 2 := by linarith
  have hp1 : (r / 2) ^ (-(1 : ℝ)) ≤ (d / 2) ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hd2 hhalf (by norm_num)
  have hp2 : (r / 2) ^ (-(1 / 2) : ℝ) ≤ (d / 2) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hd2 hhalf (by norm_num)
  have hCQ : 0 ≤ CQ := (abs_nonneg (Q 0)).trans (hQbound 0)
  rw [(intervalConjugateKernelOperator_hasDerivAt_time_secondDeriv_Icc
    hr hQcont hQint hQbound hx).deriv]
  refine (intervalConjugateKernelOperator_secondDeriv_abs_le_of_split_Icc
    hr hQcont hQint hQbound hx).trans ?_
  have hCmix : 0 ≤ 5 * Real.sqrt 2 / 2 := by positivity
  have hCg : 0 ≤
      Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left hp1 hCmix)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp2 hCg) hCQ)
    (mul_nonneg (mul_nonneg hCg (Real.rpow_nonneg (by positivity) _)) hCQ)
    (mul_nonneg hCmix (Real.rpow_nonneg (by positivity) _))
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.PDE (intervalNeumannResolverSourceCoeff intervalNeumannResolverCoeff
  intervalNeumannResolverWeight)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded cosineCoeffs_hasDerivAt_of_smooth_param)
open Chemotaxis.IntervalDomainPositiveWindowK1OnEndpoint (cosineCoeffs_continuousOn_of_jointContinuousOn_Icc)
noncomputable section
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The source coefficients stored by the concrete resolver are exactly the
cosine coefficients of `ν u^γ`. -/
theorem resolverSourceCoeff_re_eq_resolverPowerSourceCoeff
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (k : ℕ) :
    (intervalNeumannResolverSourceCoeff p (u t) k).re =
      resolverPowerSourceCoeff p u t k := by
  simp [resolverPowerSourceCoeff, resolverPowerSource,
    intervalNeumannResolverSourceCoeff, cosineCoeffs]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Closed-space series identity for the actual elliptic resolver. -/
theorem coupledChemicalConcentration_lift_eq_resolverPowerSeries
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    intervalDomainLift (coupledChemicalConcentration p u t) x =
      ∑' k : ℕ, resolverPowerSourceCoeff p u t k *
        intervalNeumannResolverWeight p k * cosineMode k x := by
  let X : intervalDomainPoint := ⟨x, hx⟩
  have hR := Chemotaxis.IntervalResolverSpatialC2.resolverR_eq_cosineSeries
    (p := p) (u := u t) X
  simp only [coupledChemicalConcentration, intervalDomainLift, hx, dif_pos]
  rw [hR]
  apply tsum_congr
  intro k
  rw [Chemotaxis.IntervalResolverGradientTransfer.resolverCoeff_re_eq]
  rw [resolverSourceCoeff_re_eq_resolverPowerSourceCoeff]
  simp [intervalNeumannResolverWeight, div_eq_mul_inv, X, mul_assoc]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of the power source on the positive-time closed slab. -/
theorem ResolverTimeFromJointUTData.powerSource_jointContinuousOn
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn (Function.uncurry (resolverPowerSource p u))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hpow : ContinuousOn
      (fun q : ℝ × ℝ => intervalDomainLift (u q.1) q.2 ^ p.γ)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    H.jointValue.rpow_const (fun q hq => by
      obtain ⟨ht, hx⟩ := Set.mem_prod.mp hq
      exact Or.inl (ne_of_gt (H.positive q.1 ht q.2 hx)))
  exact continuousOn_const.mul hpow
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of the physical source derivative on the same slab. -/
theorem ResolverTimeFromJointUTData.powerSourceTimeDeriv_jointContinuousOn
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn
      (Function.uncurry (resolverPowerSourceTimeDeriv p u ut))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hpow : ContinuousOn
      (fun q : ℝ × ℝ => intervalDomainLift (u q.1) q.2 ^ (p.γ - 1))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    H.jointValue.rpow_const (fun q hq => by
      obtain ⟨ht, hx⟩ := Set.mem_prod.mp hq
      exact Or.inl (ne_of_gt (H.positive q.1 ht q.2 hx)))
  have hc : ContinuousOn (fun _ : ℝ × ℝ => p.ν * p.γ)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := continuousOn_const
  exact ((hc.mul hpow).mul H.jointTimeDeriv).congr (by
    intro q _hq
    rfl)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise chain rule for the power source, including the two spatial
endpoints. -/
theorem ResolverTimeFromJointUTData.powerSource_hasDerivAt
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    {t x : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => resolverPowerSource p u s x)
      (resolverPowerSourceTimeDeriv p u ut t x) t := by
  have hpow := (H.hasTimeDeriv t ht x hx).rpow_const (p := p.γ)
    (Or.inl (ne_of_gt (H.positive t ht x hx)))
  have hmul := hpow.const_mul p.ν
  refine hmul.congr_deriv ?_
  simp [resolverPowerSourceTimeDeriv]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A jointly continuous family on a compact time-space box has cosine
coefficients bounded uniformly in both time and mode. -/
 theorem exists_uniform_cosineCoeff_bound_on_timeIcc
    {f : ℝ → ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn (Function.uncurry f)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ C, ∀ t ∈ Set.Icc a b, ∀ k : ℕ, |cosineCoeffs (f t) k| ≤ C := by
  classical
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1
  have hKcompact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hfK : ContinuousOn (Function.uncurry f) K := hf
  obtain ⟨B, hB⟩ := hKcompact.bddAbove_image hfK.norm
  let B' : ℝ := max B 0
  have hB'nn : 0 ≤ B' := le_max_right B 0
  have hfb : ∀ t ∈ Set.Icc a b, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |f t x| ≤ B' := by
    intro t ht x hx
    have hmem : (t, x) ∈ K := Set.mem_prod.mpr ⟨ht, hx⟩
    have hraw : ‖Function.uncurry f (t, x)‖ ≤ B :=
      hB (Set.mem_image_of_mem _ hmem)
    simpa [K, B', Function.uncurry, Real.norm_eq_abs] using
      hraw.trans (le_max_left B 0)
  refine ⟨2 * B', ?_⟩
  intro t ht k
  have hsec : ContinuousOn (f t) (Set.Icc (0 : ℝ) 1) := by
    exact hfK.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => Set.mem_prod.mpr ⟨ht, hx⟩)
  exact cosineCoeffs_abs_le_of_continuous_bounded hsec hB'nn
    (fun x hx => hfb t ht x hx) k
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Local time differentiation of every power-source cosine coefficient. -/
theorem ResolverTimeFromJointUTData.powerSourceCoeff_hasDerivAt
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) (k : ℕ) :
    HasDerivAt (fun s : ℝ => resolverPowerSourceCoeff p u s k)
      (resolverPowerSourceTimeDerivCoeff p u ut t k) t := by
  let δ : ℝ := min t (T - t) / 2
  have ht0 : 0 < t := ht.1
  have htT : 0 < T - t := sub_pos.mpr ht.2
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδt : δ ≤ t / 2 := by
    dsimp [δ]
    gcongr
    exact min_le_left _ _
  have hδT : δ ≤ (T - t) / 2 := by
    dsimp [δ]
    gcongr
    exact min_le_right _ _
  have hball : Metric.ball t δ ⊆ Set.Ioo (0 : ℝ) T := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    constructor <;> linarith
  have hslab : Set.Icc (t - δ) (t + δ) ⊆ Set.Ioo (0 : ℝ) T := by
    intro s hs
    have hlo : 0 < t - δ := by linarith [hδt, ht0]
    have hhi : t + δ < T := by linarith [hδT, ht.2]
    exact ⟨hlo.trans_le hs.1, hs.2.trans_lt hhi⟩
  have hf_int : ∀ᶠ s in 𝓝 t,
      IntervalIntegrable (resolverPowerSource p u s) volume (0 : ℝ) 1 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hsec : ContinuousOn (resolverPowerSource p u s)
        (Set.Icc (0 : ℝ) 1) := by
      exact H.powerSource_jointContinuousOn.comp
        (continuousOn_const.prodMk continuousOn_id)
        (fun x hx => Set.mem_prod.mpr ⟨hs, hx⟩)
    exact (hsec.mono (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])).intervalIntegrable
  have hdiff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Metric.ball t δ,
      HasDerivAt (fun r : ℝ => resolverPowerSource p u r x)
        (resolverPowerSourceTimeDeriv p u ut s x) s := by
    intro x hx s hs
    exact H.powerSource_hasDerivAt (hball hs) (Set.Ioo_subset_Icc_self hx)
  have hcont : ContinuousOn
      (Function.uncurry (resolverPowerSourceTimeDeriv p u ut))
      (Set.Icc (t - δ) (t + δ) ×ˢ Set.Icc (0 : ℝ) 1) :=
    H.powerSourceTimeDeriv_jointContinuousOn.mono (fun q hq =>
      Set.mem_prod.mpr ⟨hslab (Set.mem_prod.mp hq).1, (Set.mem_prod.mp hq).2⟩)
  exact cosineCoeffs_hasDerivAt_of_smooth_param
    (f := resolverPowerSource p u)
    (f' := resolverPowerSourceTimeDeriv p u ut)
    (τ := t) (δ := δ) (n := k) hδ hf_int hdiff hcont
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Each derivative coefficient is continuous on the whole positive-time
interval.  The proof is local on compact positive windows. -/
theorem ResolverTimeFromJointUTData.powerSourceTimeDerivCoeff_continuousOn
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    (k : ℕ) :
    ContinuousOn (fun t : ℝ => resolverPowerSourceTimeDerivCoeff p u ut t k)
      (Set.Ioo (0 : ℝ) T) := by
  rw [isOpen_Ioo.continuousOn_iff]
  intro t ht
  let a : ℝ := t / 2
  let b : ℝ := (t + T) / 2
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hbT : b < T := by dsimp [b]; linarith [ht.2]
  have hsub : Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    exact ⟨⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hbT⟩, hx⟩
  have hclosed := cosineCoeffs_continuousOn_of_jointContinuousOn_Icc
    (f := resolverPowerSourceTimeDeriv p u ut) (c := a) (T := b) k
    (H.powerSourceTimeDeriv_jointContinuousOn.mono hsub)
  have hnhds : Set.Icc a b ∈ 𝓝 t := Icc_mem_nhds hat htb
  exact hclosed.continuousAt hnhds
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Uniform coefficient bounds on any compact positive time window. -/
theorem ResolverTimeFromJointUTData.exists_powerSourceCoeff_bounds_on_Icc
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    {a b : ℝ} (ha : 0 < a) (hb : b < T) :
    ∃ A D,
      (∀ t ∈ Set.Icc a b, ∀ k : ℕ,
        |resolverPowerSourceCoeff p u t k| ≤ A) ∧
      (∀ t ∈ Set.Icc a b, ∀ k : ℕ,
        |resolverPowerSourceTimeDerivCoeff p u ut t k| ≤ D) := by
  have hsub : Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩, hx⟩
  obtain ⟨A, hA⟩ := exists_uniform_cosineCoeff_bound_on_timeIcc
    (f := resolverPowerSource p u)
    (H.powerSource_jointContinuousOn.mono hsub)
  obtain ⟨D, hD⟩ := exists_uniform_cosineCoeff_bound_on_timeIcc
    (f := resolverPowerSourceTimeDeriv p u ut)
    (H.powerSourceTimeDeriv_jointContinuousOn.mono hsub)
  exact ⟨A, D, hA, hD⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The actual lifted elliptic resolver has the derivative represented by the
weighted cosine series of `ν γ u^(γ-1) ut`, at every closed-space point. -/
theorem ResolverTimeFromJointUTData.coupledChemical_lift_hasDerivAt
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    {t x : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun s : ℝ => intervalDomainLift (coupledChemicalConcentration p u s) x)
      (resolverTimeDerivFromJointUT p u ut t x) t := by
  let a : ℝ := t / 2
  let b : ℝ := (t + T) / 2
  let I : Set ℝ := Set.Ioo a b
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hbT : b < T := by dsimp [b]; linarith [ht.2]
  have htI : t ∈ I := ⟨hat, htb⟩
  obtain ⟨A, D, hA, hD⟩ :=
    H.exists_powerSourceCoeff_bounds_on_Icc (p := p) ha hbT
  have hcoeff : ∀ k s, s ∈ I →
      HasDerivAt (fun r : ℝ => resolverPowerSourceCoeff p u r k)
        (resolverPowerSourceTimeDerivCoeff p u ut s k) s := by
    intro k s hs
    have hsGlobal : s ∈ Set.Ioo (0 : ℝ) T :=
      ⟨lt_of_lt_of_le ha hs.1.le, lt_of_le_of_lt hs.2.le hbT⟩
    exact H.powerSourceCoeff_hasDerivAt hsGlobal k
  have hseries : HasDerivAt
      (fun s : ℝ => ∑' k : ℕ, resolverPowerSourceCoeff p u s k *
        intervalNeumannResolverWeight p k * cosineMode k x)
      (resolverTimeDerivFromJointUT p u ut t x) t := by
    simpa [resolverTimeDerivFromJointUT] using
      (resolverWeightedCosineSeries_hasDerivAt_of_local_uniform
        p (I := I) (a := resolverPowerSourceCoeff p u)
        (adot := resolverPowerSourceTimeDerivCoeff p u ut)
        (A := A) (D := D)
        (by simpa [I] using isOpen_Ioo)
        (by simpa [I] using isPreconnected_Ioo)
        hcoeff
        (fun s hs k => hA s ⟨hs.1.le, hs.2.le⟩ k)
        (fun s hs k => hD s ⟨hs.1.le, hs.2.le⟩ k)
        htI x)
  have hfun :
      (fun s : ℝ => intervalDomainLift (coupledChemicalConcentration p u s) x) =
      (fun s : ℝ => ∑' k : ℕ, resolverPowerSourceCoeff p u s k *
        intervalNeumannResolverWeight p k * cosineMode k x) := by
    funext s
    exact coupledChemicalConcentration_lift_eq_resolverPowerSeries p u s hx
  rw [hfun]
  exact hseries
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On each compact positive time window, the resolver time-derivative
representative is jointly continuous up to the spatial endpoints. -/
theorem ResolverTimeFromJointUTData.resolverTimeDeriv_continuousOn_timeIcc
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    {a b : ℝ} (ha : 0 < a) (hb : b < T) :
    ContinuousOn (Function.uncurry (resolverTimeDerivFromJointUT p u ut))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := by
  obtain ⟨A, D, hA, hD⟩ :=
    H.exists_powerSourceCoeff_bounds_on_Icc (p := p) ha hb
  have htimeSub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) T := by
    intro t ht
    exact ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
  have hcont : ∀ k, ContinuousOn
      (fun t : ℝ => resolverPowerSourceTimeDerivCoeff p u ut t k)
      (Set.Icc a b) := fun k =>
    (H.powerSourceTimeDerivCoeff_continuousOn (p := p) k).mono htimeSub
  exact (resolverWeightedCosineSeries_continuousOn_prod_Icc
            p (I := Set.Icc a b)
            (a := resolverPowerSourceTimeDerivCoeff p u ut) (A := D)
            hcont hD)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Global positive-time joint continuity of the explicit resolver derivative.
Only local compact bounds are used; no bound near time zero or the horizon is
assumed. -/
theorem ResolverTimeFromJointUTData.resolverTimeDeriv_jointContinuousOn
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn (Function.uncurry (resolverTimeDerivFromJointUT p u ut))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1
  change ContinuousOn (Function.uncurry (resolverTimeDerivFromJointUT p u ut)) S
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  let a : ℝ := t / 2
  let b : ℝ := (t + T) / 2
  let N : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.univ
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hbT : b < T := by dsimp [b]; linarith [ht.2]
  have hlocal := H.resolverTimeDeriv_continuousOn_timeIcc
    (p := p) ha hbT
  have hqLocal : (t, x) ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨⟨hat.le, htb.le⟩, hx⟩
  have hNnhds : N ∈ 𝓝 (t, x) := by
    exact (isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨⟨hat, htb⟩, Set.mem_univ x⟩
  have hmem : S ∩ N ∈ nhdsWithin (t, x) S :=
    Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds hNnhds)
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hmem
  have hsub : S ∩ N ⊆ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨s, y⟩ ⟨⟨hs, hy⟩, ⟨hsN, _⟩⟩
    exact ⟨⟨hsN.1.le, hsN.2.le⟩, hy⟩
  exact (hlocal (t, x) hqLocal).mono hsub
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Derivative-value form of the closed-space resolver differentiation
theorem. -/
theorem ResolverTimeFromJointUTData.coupledChemical_lift_timeDeriv_eq
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    {t x : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv
        (fun s : ℝ => intervalDomainLift (coupledChemicalConcentration p u s) x) t =
      resolverTimeDerivFromJointUT p u ut t x :=
  (H.coupledChemical_lift_hasDerivAt (p := p) ht hx).deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of the literal `deriv` field of the actual elliptic
resolver on `Ioo 0 T × Icc 0 1`. -/
theorem ResolverTimeFromJointUTData.coupledChemical_timeDeriv_jointContinuousOn_closed
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv
            (fun s : ℝ =>
              intervalDomainLift (coupledChemicalConcentration p u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  refine H.resolverTimeDeriv_jointContinuousOn (p := p) |>.congr ?_
  intro q hq
  obtain ⟨ht, hx⟩ := Set.mem_prod.mp hq
  simpa [Function.uncurry] using
    (H.coupledChemical_lift_timeDeriv_eq (p := p) ht hx)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Open-space restriction of the preceding closed-slab theorem. -/
theorem ResolverTimeFromJointUTData.coupledChemical_timeDeriv_jointContinuousOn_interior
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv
            (fun s : ℝ =>
              intervalDomainLift (coupledChemicalConcentration p u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) 1) :=
  (H.coupledChemical_timeDeriv_jointContinuousOn_closed (p := p)).mono
    (Set.prod_mono_right Set.Ioo_subset_Icc_self)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Genuine time derivative of the subtype-valued resolver slice at every
closed-space point. -/
theorem ResolverTimeFromJointUTData.coupledChemical_hasDerivAt_time
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    (X : intervalDomainPoint) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s : ℝ => coupledChemicalConcentration p u s X)
      (resolverTimeDerivFromJointUT p u ut t X.1) t := by
  have h := H.coupledChemical_lift_hasDerivAt (p := p) ht X.2
  have hfun :
      (fun s : ℝ => intervalDomainLift (coupledChemicalConcentration p u s) X.1) =
      (fun s : ℝ => coupledChemicalConcentration p u s X) := by
    funext s
    simp [intervalDomainLift]
  rw [hfun] at h
  exact h
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Time differentiability of the actual resolver at every closed-space
point. -/
theorem ResolverTimeFromJointUTData.coupledChemical_differentiableAt_time
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    (X : intervalDomainPoint) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    DifferentiableAt ℝ (fun s : ℝ => coupledChemicalConcentration p u s X) t :=
  (H.coupledChemical_hasDerivAt_time (p := p) X ht).differentiableAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- For every fixed closed-space point, the actual resolver time derivative is
continuous on the full positive-time interval. -/
theorem ResolverTimeFromJointUTData.coupledChemical_timeDeriv_continuousOn_fixed_x
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    (X : intervalDomainPoint) :
    ContinuousOn
      (fun t : ℝ => deriv
        (fun s : ℝ => coupledChemicalConcentration p u s X) t)
      (Set.Ioo (0 : ℝ) T) := by
  have hline : ContinuousOn
      (fun t : ℝ => deriv
        (fun s : ℝ =>
          intervalDomainLift (coupledChemicalConcentration p u s) X.1) t)
      (Set.Ioo (0 : ℝ) T) := by
    exact (H.coupledChemical_timeDeriv_jointContinuousOn_closed (p := p)).comp
      (continuousOn_id.prodMk continuousOn_const)
      (fun t ht => Set.mem_prod.mpr ⟨ht, X.2⟩)
  have hfun :
      (fun s : ℝ => intervalDomainLift (coupledChemicalConcentration p u s) X.1) =
      (fun s : ℝ => coupledChemicalConcentration p u s X) := by
    funext s
    simp [intervalDomainLift]
  rw [hfun] at hline
  exact hline
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The complete `v`-side time-slice field consumed by classical regularity. -/
theorem ResolverTimeFromJointUTData.coupledChemical_timeSlices
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    (X : intervalDomainPoint) :
    (∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (fun s : ℝ => coupledChemicalConcentration p u s X) t) ∧
    ContinuousOn
      (fun t : ℝ => deriv
        (fun s : ℝ => coupledChemicalConcentration p u s X) t)
      (Set.Ioo (0 : ℝ) T) :=
  ⟨fun _ ht => H.coupledChemical_differentiableAt_time (p := p) X ht,
    H.coupledChemical_timeDeriv_continuousOn_fixed_x (p := p) X⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- One-shot package of exactly the three `v`-side time-regularity outputs:
time slices at every closed-space point, open-slab joint continuity, and
closed-slab joint continuity. -/
theorem ResolverTimeFromJointUTData.coupledChemical_timeRegularity
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    (∀ X : intervalDomainPoint,
      (∀ t ∈ Set.Ioo (0 : ℝ) T,
        DifferentiableAt ℝ
          (fun s : ℝ => coupledChemicalConcentration p u s X) t) ∧
      ContinuousOn
        (fun t : ℝ => deriv
          (fun s : ℝ => coupledChemicalConcentration p u s X) t)
        (Set.Ioo (0 : ℝ) T)) ∧
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv
            (fun s : ℝ =>
              intervalDomainLift (coupledChemicalConcentration p u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) 1) ∧
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv
            (fun s : ℝ =>
              intervalDomainLift (coupledChemicalConcentration p u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
  ⟨fun X => H.coupledChemical_timeSlices (p := p) X,
    H.coupledChemical_timeDeriv_jointContinuousOn_interior (p := p),
    H.coupledChemical_timeDeriv_jointContinuousOn_closed (p := p)⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.PDE.PositiveFloorPicard
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalFullSemigroupOperator_Linfty_bound)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM IntervalConjugateMildSolutionM
  chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_integrable_of_pos_slice)
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.IntervalMildPicardThreshold (intervalFullSemigroupOperator_joint_measurable_prime
  intervalDomainLift_measurable_of_continuous_prime logisticLifted_joint_measurable_prime)
open Chemotaxis.IntervalDuhamelIntegrability (intervalFullSemigroupOperator_continuous_of_bounded)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Every paper-positive datum for the faithful domain has a genuine
general-`m` mild solution. -/
theorem conjugateMildSolutionDataM_exists_paperPositive
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀) :
    Nonempty (ConjugateMildSolutionDataM p u₀) := by
  obtain ⟨Braw, hBraw⟩ := hu₀.admissible.1
  let floor : ℝ := hu₀.floor.choose
  have hfloor_pos : 0 < floor := hu₀.floor.choose_spec.1
  have hfloor_le : ∀ x, floor ≤ u₀ x := hu₀.floor.choose_spec.2
  obtain ⟨T, _hT, hfactory⟩ :=
    positiveFloorPicardDataM_exists_uniform p Braw floor hfloor_pos
  obtain ⟨D, _hDT⟩ := hfactory u₀ hu₀.admissible.2
    (fun x ↦ hBraw (Set.mem_range_self x)) hfloor_le
  exact ⟨conjugateMildSolutionDataM_of_picardData hu₀.admissible.2 D⟩
end Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalDomainM)
open Chemotaxis.IntervalMildPicard (HasContinuousSlices)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM chemFluxMLifted_abs_le_of_pos_slice)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Initial trace of the faithful general-m mild fixed point. -/
theorem conjugateMildSolutionDataM_initialTrace
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    (hu₀_cont : Continuous u₀)
    (D : ConjugateMildSolutionDataM p u₀) :
    InitialTrace intervalDomainM u₀ D.u := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, hsmall⟩ :=
    intervalConjugateDuhamelMapM_initialApproach p hu₀_cont D
      (ε / 2) (by linarith)
  refine ⟨min δ₀ D.T, lt_min hδ₀ D.hT, ?_⟩
  intro t ht htδ
  have htδ₀ : t < δ₀ := lt_of_lt_of_le htδ (min_le_left _ _)
  have htT : t ≤ D.T := (le_of_lt htδ).trans (min_le_right _ _)
  change Chemotaxis.IntervalDomain.intervalDomainSupNorm
    (fun x ↦ D.u t x - u₀ x) < ε
  unfold Chemotaxis.IntervalDomain.intervalDomainSupNorm
  have hpt : ∀ x : intervalDomainPoint, |D.u t x - u₀ x| < ε / 2 := by
    intro x
    rw [D.hmild t ht htT x]
    exact hsmall t ht htδ₀ x
  have : Nonempty intervalDomainPoint :=
    ⟨⟨0, by constructor <;> norm_num⟩⟩
  have hle : sSup (Set.range (fun x : intervalDomainPoint ↦ |D.u t x - u₀ x|)) ≤
      ε / 2 := by
    apply csSup_le (Set.range_nonempty _)
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact (hpt x).le
  linarith
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The lifted faithful mild solution is jointly continuous on the whole
strict-positive-time physical slab, including both spatial endpoints. -/
theorem conjugateMildM_jointValue_u
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1)) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) ↦ intervalDomainLift (D.u t) x))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  apply jointContinuousOn_Ioo_of_timeSlices_and_positiveStripHolder
    (theta := (1 : ℝ) / 2) (by norm_num)
  · intro x hx
    have htime := conjugateMildM_timeSlice_continuousOn_Ioc
      D hu0_bound hu0_meas ⟨x, hx⟩
    have htime_open := htime.mono (by
      intro t (ht : t ∈ Set.Ioo (0 : ℝ) D.T)
      exact ⟨ht.1, ht.2.le⟩)
    simpa [intervalDomainLift, hx] using htime_open
  · intro tau htau
    obtain ⟨K, hK, hholder⟩ := conjugateMildM_positiveTime_holder
      D hu0_bound hu0_meas
        (θ := (1 : ℝ) / 2) (τ := tau)
        (by norm_num) (by norm_num) htau
    refine ⟨K, hK, ?_⟩
    intro t ht x hx y hy
    simpa [intervalDomainLift, hx, hy] using
      hholder t ht ⟨x, hx⟩ ⟨y, hy⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalNeumannFullKernel (intervalNeumannFullKernel intervalFullSemigroupOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Initial trace supplies a uniform pointwise cap on a short interval. -/
theorem exists_initial_trace_pointwise_upper
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    ∃ δ > 0, ∃ E ≥ 0, ∀ t, 0 < t → t < δ →
      ∀ x : intervalDomainPoint, u t x ≤ E := by
  obtain ⟨δ, hδ, htraceδ⟩ := htrace 1 (by norm_num)
  let δ₀ : ℝ := min δ (T / 2)
  have hδ₀ : 0 < δ₀ := lt_min hδ (half_pos hsol.1)
  have hu0bdd : BddAbove (range (fun x : intervalDomainPoint => |u₀ x|)) := by
    simpa [intervalDomainM] using hu₀.admissible.1
  obtain ⟨M₀, hM₀⟩ := hu0bdd
  have hM₀nonneg : 0 ≤ M₀ := by
    let x₀ : intervalDomainPoint := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    exact (abs_nonneg (u₀ x₀)).trans (hM₀ ⟨x₀, rfl⟩)
  let E : ℝ := M₀ + 1
  have hE : 0 ≤ E := by dsimp [E]; linarith
  refine ⟨δ₀, hδ₀, E, hE, ?_⟩
  intro t ht0 htδ₀ x
  have htδ : t < δ := htδ₀.trans_le (min_le_left _ _)
  have htT : t < T :=
    lt_of_lt_of_le htδ₀ (by dsimp [δ₀]; linarith [min_le_right δ (T / 2), hsol.1])
  have hdiffBdd := bddAbove_range_abs_diff_of_bddAbove
    (solution_slice_abs_bddAbove hsol ⟨ht0, htT⟩)
    (by (exact hu₀.admissible.1))
  have hsup : intervalDomain.supNorm (fun y => u t y - u₀ y) < 1 := by
    simpa [intervalDomainM, intervalDomain] using htraceδ t ht0 htδ
  have hdiff : |u t x - u₀ x| ≤
      intervalDomain.supNorm (fun y => u t y - u₀ y) := by
    change |u t x - u₀ x| ≤ intervalDomainSupNorm (fun y => u t y - u₀ y)
    unfold intervalDomainSupNorm
    exact le_csSup hdiffBdd ⟨x, rfl⟩
  have hu₀x : |u₀ x| ≤ M₀ := hM₀ ⟨x, rfl⟩
  have htri : u t x ≤ |u t x - u₀ x| + |u₀ x| := by
    calc
      u t x = (u t x - u₀ x) + u₀ x := by ring
      _ ≤ |u t x - u₀ x| + |u₀ x| :=
        add_le_add (le_abs_self _) (le_abs_self _)
  dsimp [E]
  linarith [lt_of_le_of_lt hdiff hsup]
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration)
open Chemotaxis.IntervalDomainPositiveWindowK1OnEndpoint (cosineCoeffs_continuousOn_of_jointContinuousOn_Icc)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.PDE (intervalNeumannResolverSourceCoeff intervalNeumannResolverWeight)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The canonical elliptic power source attached to the faithful mild solution
is jointly continuous on the strict-positive-time closed spatial slab. -/
theorem conjugateMildM_resolverPowerSource_jointContinuousOn
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1)) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) ↦
          p.ν * intervalDomainLift (D.u t) x ^ p.γ))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hu := conjugateMildM_jointValue_u D hu0_bound hu0_meas
  exact continuousOn_const.mul
    (hu.rpow_const (fun _ _ => Or.inr p.hγ.le))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every canonical resolver source coefficient is continuous throughout the
faithful solution's strict-positive-time interval. -/
theorem conjugateMildM_resolverSourceCoeff_continuousOn_Ioo
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1))
    (k : ℕ) :
    ContinuousOn
      (fun s : ℝ => (intervalNeumannResolverSourceCoeff p (D.u s) k).re)
      (Set.Ioo (0 : ℝ) D.T) := by
  have hsource := conjugateMildM_resolverPowerSource_jointContinuousOn
    D hu0_bound hu0_meas
  intro s hs
  let a : ℝ := s / 2
  let b : ℝ := (s + D.T) / 2
  have ha : 0 < a := by
    dsimp [a]
    linarith [hs.1]
  have hbT : b < D.T := by
    dsimp [b]
    linarith [hs.2]
  have has : a < s := by
    dsimp [a]
    linarith [hs.1]
  have hsb : s < b := by
    dsimp [b]
    linarith [hs.2]
  have hsab : s ∈ Set.Icc a b := ⟨has.le, hsb.le⟩
  have hsub :
      Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 ⊆
        Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro q hq
    obtain ⟨ht, hx⟩ := Set.mem_prod.mp hq
    exact Set.mem_prod.mpr
      ⟨⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hbT⟩, hx⟩
  have hcoeffCos : ContinuousOn
      (fun r : ℝ => cosineCoeffs
        (fun x : ℝ => p.ν * intervalDomainLift (D.u r) x ^ p.γ) k)
      (Set.Icc a b) :=
    cosineCoeffs_continuousOn_of_jointContinuousOn_Icc
      (f := fun r x => p.ν * intervalDomainLift (D.u r) x ^ p.γ)
      (c := a) (T := b) k (hsource.mono hsub)
  have hcoeff : ContinuousOn
      (fun r : ℝ => (intervalNeumannResolverSourceCoeff p (D.u r) k).re)
      (Set.Icc a b) := by
    simpa [intervalNeumannResolverSourceCoeff, cosineCoeffs,
      Complex.ofReal_re] using hcoeffCos
  have hlocal : Set.Ioo a b ∈ 𝓝 s := Ioo_mem_nhds has hsb
  have hnh : Set.Icc a b ∈ 𝓝[Set.Ioo (0 : ℝ) D.T] s := by
    have hinter : Set.Ioo (0 : ℝ) D.T ∩ Set.Ioo a b ∈
        𝓝[Set.Ioo (0 : ℝ) D.T] s :=
      inter_mem_nhdsWithin _ hlocal
    exact mem_of_superset hinter (by
      intro y hy
      exact ⟨hy.2.1.le, hy.2.2.le⟩)
  exact (hcoeff.continuousWithinAt hsab).mono_of_mem_nhdsWithin hnh
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The canonical resolver source modes have one uniform bound on the whole
strict-positive-time interval. -/
theorem conjugateMildM_resolverSourceCoeff_uniform_bound
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1)) :
    ∀ s ∈ Set.Ioo (0 : ℝ) D.T, ∀ k,
      |(intervalNeumannResolverSourceCoeff p (D.u s) k).re| ≤
        2 * (p.ν * D.M ^ p.γ) := by
  have hsource := conjugateMildM_resolverPowerSource_jointContinuousOn
    D hu0_bound hu0_meas
  intro s hs k
  have hsec : ContinuousOn
      (fun x : ℝ => p.ν * intervalDomainLift (D.u s) x ^ p.γ)
      (Set.Icc (0 : ℝ) 1) := by
    have hmaps : Set.MapsTo (fun x : ℝ => ((s, x) : ℝ × ℝ))
        (Set.Icc (0 : ℝ) 1)
        (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) :=
      fun x hx => Set.mem_prod.mpr ⟨hs, hx⟩
    have hcomp := hsource.comp
      (continuousOn_const.prodMk continuousOn_id) hmaps
    exact hcomp
  have hBnn : 0 ≤ p.ν * D.M ^ p.γ :=
    mul_nonneg p.hν.le (Real.rpow_nonneg D.hM.le _)
  have hsrcBound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |p.ν * intervalDomainLift (D.u s) x ^ p.γ| ≤
        p.ν * D.M ^ p.γ := by
    intro x hx
    have hpos : 0 < intervalDomainLift (D.u s) x := by
      simp only [intervalDomainLift, dif_pos hx]
      exact D.hc.trans_le (D.hfloor s hs.1 hs.2.le ⟨x, hx⟩)
    have hubAbs : |intervalDomainLift (D.u s) x| ≤ D.M := by
      simpa [intervalDomainLift, hx] using
        D.hbound s hs.1 hs.2.le ⟨x, hx⟩
    have hub : intervalDomainLift (D.u s) x ≤ D.M := by
      simpa [abs_of_pos hpos] using hubAbs
    have hpow : intervalDomainLift (D.u s) x ^ p.γ ≤ D.M ^ p.γ :=
      Real.rpow_le_rpow hpos.le hub p.hγ.le
    rw [abs_mul, abs_of_pos p.hν,
      abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
    exact mul_le_mul_of_nonneg_left hpow p.hν.le
  have hcos := cosineCoeffs_abs_le_of_continuous_bounded
    hsec hBnn hsrcBound k
  simpa [intervalNeumannResolverSourceCoeff, cosineCoeffs,
    Complex.ofReal_re] using hcos
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The actual elliptically coupled chemical concentration is jointly
continuous on the strict-positive-time closed spatial slab. -/
theorem conjugateMildM_jointValue_v
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1)) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) ↦
          intervalDomainLift (coupledChemicalConcentration p D.u t) x))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hseries := resolverWeightedCosineSeries_continuousOn_prod_Icc
    p
    (a := fun s k => (intervalNeumannResolverSourceCoeff p (D.u s) k).re)
    (A := 2 * (p.ν * D.M ^ p.γ))
    (fun k => conjugateMildM_resolverSourceCoeff_continuousOn_Ioo
      D hu0_bound hu0_meas k)
    (conjugateMildM_resolverSourceCoeff_uniform_bound
      D hu0_bound hu0_meas)
  refine hseries.congr (fun q hq => ?_)
  obtain ⟨ht, hx⟩ := Set.mem_prod.mp hq
  have hphysical :=
    Chemotaxis.Paper2.RegularityFromSpectrum.mildChemicalConcentration_eq_sourceWeight_series
      p D.u q.1 ⟨q.2, hx⟩
  simpa [Function.uncurry, intervalDomainLift, hx,
    coupledChemicalConcentration,
    Chemotaxis.IntervalMildToClassical.mildChemicalConcentration] using
      hphysical
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful mild solution and its actual elliptic resolver discharge
exactly the two halves of `IntervalClassicalRegularityAtoms.jointValue`. -/
theorem conjugateMildM_coupled_jointValue
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1)) :
    ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (D.u t) x))
        (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) =>
            intervalDomainLift (coupledChemicalConcentration p D.u t) x))
        (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) :=
  ⟨conjugateMildM_jointValue_u D hu0_bound hu0_meas,
    conjugateMildM_jointValue_v D hu0_bound hu0_meas⟩
end Chemotaxis.Paper2
end
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval ENNReal
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalNeumannFullKernel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Any faithful general-`m` classical solution with one sufficiently high
finite-power bound is bounded on its whole finite classical horizon. -/
theorem boundedBefore_of_lp_restarted_affine_general
    {p : CM2Params} {T P Q : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hP : 1 < P) (hQ : 1 < Q) (hmQ : p.m * Q = P)
    (hγP : p.γ ≤ P)
    (hLp : LpPowerBoundedBefore intervalDomainM P T u) :
    IsPaper2BoundedBefore intervalDomainM T u := by
  obtain ⟨C, hpower⟩ := hLp
  obtain ⟨δ, hδ, E, hE, hearly⟩ :=
    exists_initial_trace_pointwise_upper hu₀ hsol htrace
  let w : ℝ := min (δ / 4) (1 / 2)
  have hw : 0 < w := lt_min (div_pos hδ (by norm_num)) (by norm_num)
  have hw1 : w ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have h2wδ : 2 * w < δ := by
    have := min_le_left (δ / 4) (1 / 2)
    dsimp [w]
    linarith
  let R : ℝ :=
    (fullHeatShortConstant * w ^ (-(1 / 2 : ℝ))) ^ (1 / P) *
        (C + 1) ^ (1 / P) +
      |p.χ₀| *
        (conjugateLpLinftyConstant Q *
          ((2 * p.ν * (C + 1)) * (C + 1) ^ (1 / Q)) *
          (w ^ (1 - conjugateLpLinftyTheta Q) /
            (1 - conjugateLpLinftyTheta Q))) +
      p.a * fullHeatShortConstant ^ (1 / P) * (C + 1) ^ (1 / P) *
        (w ^ (1 - 1 / (2 * P)) / (1 - 1 / (2 * P)))
  refine ⟨max E R, ?_⟩
  intro t ht0 htT
  change intervalDomainSupNorm (u t) ≤ max E R
  unfold intervalDomainSupNorm
  apply csSup_le
  · let x₀ : intervalDomainPoint := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    exact ⟨|u t x₀|, ⟨x₀, rfl⟩⟩
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  change |u t x| ≤ max E R
  rw [abs_of_pos (u_pos hsol ht0 htT x)]
  by_cases htEarly : t < 2 * w
  · exact (hearly t ht0 (htEarly.trans h2wδ) x).trans (le_max_left _ _)
  · have h2wt : 2 * w ≤ t := le_of_not_gt htEarly
    let a : ℝ := t - w
    have ha : 0 < a := by dsimp [a]; linarith
    have hahT : a + w < T := by dsimp [a]; simpa using htT
    have hslice := solutionSlice_le_of_restart_affine_lp_general
      hsol ha hw.le hahT hP hQ hmQ hγP hpower hw le_rfl hw1 x.property
    have heq : intervalDomainLift (u (a + w)) x.1 = u t x := by
      dsimp [a]
      simp [intervalDomainLift]
    have hraw : u t x ≤ R := by
      rw [← heq]
      simpa [R] using hslice
    exact hraw.trans (le_max_right _ _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The same affine restart estimate yields a horizon-independent eventual
supremum bound once the finite-power estimate is uniform for all positive
times. -/
theorem boundedGlobal_of_lp_restarted_affine_general
    {p : CM2Params} {P Q C : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (hP : 1 < P) (hQ : 1 < Q) (hmQ : p.m * Q = P)
    (hγP : p.γ ≤ P)
    (hpower : ∀ t, 0 < t →
      intervalDomainM.integral (fun z => (u t z) ^ P) ≤ C) :
    IsPaper2Bounded intervalDomainM u := by
  let w : ℝ := 1 / 2
  have hw : 0 < w := by norm_num [w]
  have hw1 : w ≤ 1 := by norm_num [w]
  let R : ℝ :=
    (fullHeatShortConstant * w ^ (-(1 / 2 : ℝ))) ^ (1 / P) *
        (C + 1) ^ (1 / P) +
      |p.χ₀| *
        (conjugateLpLinftyConstant Q *
          ((2 * p.ν * (C + 1)) * (C + 1) ^ (1 / Q)) *
          (w ^ (1 - conjugateLpLinftyTheta Q) /
            (1 - conjugateLpLinftyTheta Q))) +
      p.a * fullHeatShortConstant ^ (1 / P) * (C + 1) ^ (1 / P) *
        (w ^ (1 - 1 / (2 * P)) / (1 - 1 / (2 * P)))
  apply IsPaper2Bounded.of_forall_ge_supNorm_le (T := 2 * w) (M := R)
  intro t ht
  let T : ℝ := t + 1
  let a : ℝ := t - w
  have hT : 0 < T := by dsimp [T]; linarith
  have ha : 0 < a := by dsimp [a]; linarith
  have hahT : a + w < T := by dsimp [a, T]; linarith
  have hsol : IsPaper2ClassicalSolution intervalDomainM p T u v :=
    hglobal.classical hT
  have hpowerT : ∀ τ, 0 < τ → τ < T →
      intervalDomainM.integral (fun z => (u τ z) ^ P) ≤ C :=
    fun τ hτ _ => hpower τ hτ
  change intervalDomainSupNorm (u t) ≤ R
  unfold intervalDomainSupNorm
  apply csSup_le
  · let x₀ : intervalDomainPoint := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    exact ⟨|u t x₀|, ⟨x₀, rfl⟩⟩
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  change |u t x| ≤ R
  have ht0 : 0 < t := lt_of_lt_of_le (by linarith [hw]) ht
  have htT : t < T := by dsimp [T]; linarith
  rw [abs_of_pos (u_pos hsol ht0 htT x)]
  have hslice := solutionSlice_le_of_restart_affine_lp_general
    hsol ha hw.le hahT hP hQ hmQ hγP hpowerT hw le_rfl hw1 x.property
  have heq : intervalDomainLift (u (a + w)) x.1 = u t x := by
    dsimp [a]
    simp [intervalDomainLift]
  rw [← heq]
  simpa [R] using hslice
end Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.PDE (intervalNeumannResolverCoeff intervalNeumannResolverR)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalConjugatePicard (ConjugateMildSolutionData)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration sourceCoeffQuadraticDecay_of_closedC2_neumann_slice)
open Chemotaxis.IntervalResolverSpatialC2 (resolverR_contDiffOn_Icc resolverR_summability)
open Chemotaxis.IntervalCosineSliceRegularity (intervalDomainCosineSlice_contDiffOn_Ioo intervalDomainCosineSlice_neumann_limit_left
  intervalDomainCosineSlice_neumann_limit_right)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- On the physical closed interval, the zero-extended elliptic resolver agrees
with its global cosine-series representative. -/
theorem intervalDomainLift_resolverR_eq_cosineSeries_on_Icc
    (p : CM2Params) (u : intervalDomainPoint → ℝ) :
    Set.EqOn
      (intervalDomainLift (intervalNeumannResolverR p u))
      (fun x : ℝ ↦ ∑' k : ℕ,
        (intervalNeumannResolverCoeff p u k).re * cosineMode k x)
      (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  simp only [intervalDomainLift, dif_pos hx,
    Chemotaxis.IntervalResolverGradientTransfer.resolverR_apply_eq, cosineMode]
end Chemotaxis.Paper2
end
end

section
open Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainPoint intervalDomainLift intervalDomainLaplacian intervalDomainChemotaxisDivM
  intervalDomain intervalDomainM)
open Chemotaxis.IntervalDomainExistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful positive-strip Cauchy theory supplies exactly the overlap
interface needed by canonical continuation. -/
theorem intervalMClassicalSolutionOverlapUniqueAt_of_paperPositive
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀) :
    IntervalMClassicalSolutionOverlapUniqueAt p u₀ := by
  intro T₁ T₂ d₁ d₂ t ht0 htT x
  exact Chemotaxis.Paper2.IntervalDomainM.intervalDomainM_classicalSolution_overlap_unique
    hu₀ d₁.sol d₂.sol d₁.trace d₂.trace t ht0 htT x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Restrict a faithful classical solution to a shorter positive horizon. -/
theorem isPaper2ClassicalSolution_intervalDomainM_mono
    {p : CM2Params} {Tshort Tlong : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hTshort : 0 < Tshort) (hTL : Tshort ≤ Tlong)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p Tlong u v) :
    IsPaper2ClassicalSolution intervalDomainM p Tshort u v :=
  IsPaper2ClassicalSolution.of_components hTshort
    (by
      change Chemotaxis.IntervalDomain.intervalDomainClassicalRegularity Tshort u v
      exact intervalDomainClassicalRegularity_mono hTL hsol.regularity)
    (fun _t _x ht0 htT => hsol.u_pos_prime ht0 (lt_of_lt_of_le htT hTL))
    (fun _t _x ht0 htT => hsol.v_nonneg ht0 (lt_of_lt_of_le htT hTL))
    (fun _t _x ht0 htT hx => hsol.pde_u ht0 (lt_of_lt_of_le htT hTL) hx)
    (fun _t _x ht0 htT hx => hsol.pde_v ht0 (lt_of_lt_of_le htT hTL) hx)
    (fun _t _x ht0 htT hx => hsol.neumann ht0 (lt_of_lt_of_le htT hTL) hx)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Reachability is downward closed. -/
theorem reachableClassicalHorizonM_mono
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ} {Tshort Tlong : ℝ}
    (hTshort : 0 < Tshort) (hTL : Tshort ≤ Tlong)
    (hreach : ReachableClassicalHorizonM p u₀ Tlong) :
    ReachableClassicalHorizonM p u₀ Tshort := by
  rcases hreach with ⟨_hTlong, u, v, hsol, htrace⟩
  exact ⟨hTshort, u, v,
    isPaper2ClassicalSolution_intervalDomainM_mono hTshort hTL hsol, htrace⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- An unbounded reachable set gives every positive finite horizon. -/
theorem reachableArbitrarilyLongM_of_not_bddAbove
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hnbdd : ¬ BddAbove (reachableClassicalHorizonSetM p u₀)) :
    ReachableArbitrarilyLongM p u₀ := by
  intro T hT
  obtain ⟨Tlong, hTlong, hlt⟩ := (not_bddAbove_iff.mp hnbdd) T
  exact reachableClassicalHorizonM_mono hT (le_of_lt hlt) hTlong
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Extensionality of the faithful nonlinear chemotaxis divergence at an
interior point. -/
theorem intervalDomainChemotaxisDivM_eq_of_pointwise_eq
    (p : CM2Params)
    {u U v V : intervalDomainPoint → ℝ}
    (hu : ∀ x : intervalDomainPoint, u x = U x)
    (hv : ∀ x : intervalDomainPoint, v x = V x)
    {x : intervalDomainPoint} (hx : x ∈ intervalDomainM.inside) :
    intervalDomainChemotaxisDivM p u v x =
      intervalDomainChemotaxisDivM p U V x := by
  change deriv
      (fun y : ℝ =>
        (intervalDomainLift u y) ^ p.m * deriv (intervalDomainLift v) y /
          (1 + intervalDomainLift v y) ^ p.β) x.1 =
    deriv
      (fun y : ℝ =>
        (intervalDomainLift U y) ^ p.m * deriv (intervalDomainLift V) y /
          (1 + intervalDomainLift V y) ^ p.β) x.1
  have hEqOn : Set.EqOn
      (fun y : ℝ =>
        (intervalDomainLift u y) ^ p.m * deriv (intervalDomainLift v) y /
          (1 + intervalDomainLift v y) ^ p.β)
      (fun y : ℝ =>
        (intervalDomainLift U y) ^ p.m * deriv (intervalDomainLift V) y /
          (1 + intervalDomainLift V y) ^ p.β)
      (Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hy_inside :
        (⟨y, hyIcc⟩ : intervalDomainPoint) ∈ intervalDomainM.inside := hy
    have hlu : intervalDomainLift u y = intervalDomainLift U y :=
      Filter.EventuallyEq.eq_of_nhds
        (intervalDomainLift_eventuallyEq_of_pointwise_eq hu hy_inside)
    have hlv : intervalDomainLift v y = intervalDomainLift V y :=
      Filter.EventuallyEq.eq_of_nhds
        (intervalDomainLift_eventuallyEq_of_pointwise_eq hv hy_inside)
    have hdv : deriv (intervalDomainLift v) y = deriv (intervalDomainLift V) y :=
      Filter.EventuallyEq.deriv_eq
        (intervalDomainLift_eventuallyEq_of_pointwise_eq hv hy_inside)
    change intervalDomainLift u y ^ p.m * deriv (intervalDomainLift v) y /
        (1 + intervalDomainLift v y) ^ p.β =
      intervalDomainLift U y ^ p.m * deriv (intervalDomainLift V) y /
        (1 + intervalDomainLift V y) ^ p.β
    rw [hlu, hlv, hdv]
  exact Filter.EventuallyEq.deriv_eq
    (Set.EqOn.eventuallyEq_of_mem hEqOn (isOpen_Ioo.mem_nhds hx))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- `IsPaper2ClassicalSolution intervalDomainM` is local under pointwise
agreement on its open time slab. -/
theorem classicalSolutionLocalityUnderIooAgreement_intervalDomainM
    (p : CM2Params)
    {T : ℝ} {u v U V : ℝ → intervalDomainPoint → ℝ}
    (hT : 0 < T)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T U V)
    (hEq : ∀ t, 0 < t → t < T →
      ∀ x : intervalDomainPoint, u t x = U t x ∧ v t x = V t x) :
    IsPaper2ClassicalSolution intervalDomainM p T u v := by
  have huEq : ∀ t, 0 < t → t < T → u t = U t := by
    intro t ht0 htT
    funext x
    exact (hEq t ht0 htT x).1
  have hvEq : ∀ t, 0 < t → t < T → v t = V t := by
    intro t ht0 htT
    funext x
    exact (hEq t ht0 htT x).2
  refine IsPaper2ClassicalSolution.of_components hT ?_ ?_ ?_ ?_ ?_ ?_
  · change Chemotaxis.IntervalDomain.intervalDomainClassicalRegularity T u v
    exact intervalDomainClassicalRegularity_congr_Ioo
      hsol.regularity huEq hvEq
  · intro t x ht0 htT
    rw [huEq t ht0 htT]
    exact hsol.u_pos_prime ht0 htT
  · intro t x ht0 htT
    rw [hvEq t ht0 htT]
    exact hsol.v_nonneg ht0 htT
  · intro t x ht0 htT hx
    have htime := intervalDomainTimeDeriv_eq_of_Ioo_eq huEq ht0 htT x
    have htime' : deriv (fun s : ℝ => u s x) t =
        deriv (fun s : ℝ => U s x) t := by
      simpa [intervalDomain] using htime
    have hlap := intervalDomainLaplacian_eq_of_pointwise_eq
      (fun y => congrFun (huEq t ht0 htT) y) hx
    have hchem := intervalDomainChemotaxisDivM_eq_of_pointwise_eq p
      (fun y => congrFun (huEq t ht0 htT) y)
      (fun y => congrFun (hvEq t ht0 htT) y) hx
    have hpde := hsol.pde_u ht0 htT hx
    have huval : u t x = U t x := congrFun (huEq t ht0 htT) x
    change deriv (fun s : ℝ => u s x) t =
      intervalDomainLaplacian (u t) x -
        p.χ₀ * intervalDomainChemotaxisDivM p (u t) (v t) x +
          u t x * (p.a - p.b * (u t x) ^ p.α)
    change deriv (fun s : ℝ => U s x) t =
      intervalDomainLaplacian (U t) x -
        p.χ₀ * intervalDomainChemotaxisDivM p (U t) (V t) x +
          U t x * (p.a - p.b * (U t x) ^ p.α) at hpde
    rw [htime', hlap, hchem, huval]
    exact hpde
  · intro t x ht0 htT hx
    have hlap := intervalDomainLaplacian_eq_of_pointwise_eq
      (fun y => congrFun (hvEq t ht0 htT) y) hx
    have hpde := hsol.pde_v ht0 htT hx
    have huval : u t x = U t x := congrFun (huEq t ht0 htT) x
    have hvval : v t x = V t x := congrFun (hvEq t ht0 htT) x
    change (0 : ℝ) = intervalDomainLaplacian (v t) x -
      p.μ * v t x + p.ν * (u t x) ^ p.γ
    change (0 : ℝ) = intervalDomainLaplacian (V t) x -
      p.μ * V t x + p.ν * (U t x) ^ p.γ at hpde
    rw [hlap, hvval, huval]
    exact hpde
  · intro t x ht0 htT hx
    rw [huEq t ht0 htT, hvEq t ht0 htT]
    exact hsol.neumann ht0 htT hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The canonical glued branch agrees with every reachable witness on its
open lifespan. -/
theorem reachableArbitrarilyLongGluedM_eq_reachableData_of_overlapUnique
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (huniq : IntervalMClassicalSolutionOverlapUniqueAt p u₀)
    (hreach : ReachableArbitrarilyLongM p u₀)
    {T : ℝ} (d : ReachableClassicalSolutionDataM p u₀ T) :
    ∀ t, 0 < t → t < T → ∀ x : intervalDomainPoint,
      reachableArbitrarilyLongGluedUM hreach t x = d.u t x ∧
      reachableArbitrarilyLongGluedVM hreach t x = d.v t x := by
  intro t ht0 htT x
  let dshort : ReachableClassicalSolutionDataM p u₀ (t + 1) :=
    reachableClassicalSolutionDataMOfReach (hreach (t + 1) (by linarith))
  have ht_overlap : t < min (t + 1) T := lt_min (by linarith) htT
  have hsame := huniq dshort d t ht0 ht_overlap x
  constructor
  · simpa [reachableArbitrarilyLongGluedUM, ht0, dshort] using hsame.1
  · simpa [reachableArbitrarilyLongGluedVM, ht0, dshort] using hsame.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The canonical glued branch inherits the prescribed initial trace. -/
theorem reachableArbitrarilyLongGluedUM_initialTrace_of_overlapUnique
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (huniq : IntervalMClassicalSolutionOverlapUniqueAt p u₀)
    (hreach : ReachableArbitrarilyLongM p u₀) :
    InitialTrace intervalDomainM u₀ (reachableArbitrarilyLongGluedUM hreach) := by
  let d₁ : ReachableClassicalSolutionDataM p u₀ 1 :=
    reachableClassicalSolutionDataMOfReach (hreach 1 one_pos)
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := d₁.trace ε hε
  refine ⟨min δ 1, lt_min hδ_pos one_pos, ?_⟩
  intro t ht0 ht_lt
  have htδ : t < δ := lt_of_lt_of_le ht_lt (min_le_left _ _)
  have ht1 : t < (1 : ℝ) := lt_of_lt_of_le ht_lt (min_le_right _ _)
  have hsame := reachableArbitrarilyLongGluedM_eq_reachableData_of_overlapUnique
    huniq hreach d₁ t ht0 ht1
  have hfun :
      (fun x : intervalDomainPoint =>
        reachableArbitrarilyLongGluedUM hreach t x - u₀ x) =
      (fun x : intervalDomainPoint => d₁.u t x - u₀ x) := by
    funext x
    rw [(hsame x).1]
  change Chemotaxis.IntervalDomain.intervalDomainSupNorm
    (fun x : intervalDomainPoint =>
      reachableArbitrarilyLongGluedUM hreach t x - u₀ x) < ε
  rw [hfun]
  simpa [intervalDomainM] using hδ_bound t ht0 htδ
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Arbitrarily long faithful solutions glue to one genuine global classical
pair; no arbitrary post-horizon tail is reused. -/
theorem globalSolutionM_of_reachableArbitrarilyLong_of_overlapUniqueAt
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (huniq : IntervalMClassicalSolutionOverlapUniqueAt p u₀)
    (hreach : ReachableArbitrarilyLongM p u₀) :
    ∃ u v : ℝ → intervalDomainPoint → ℝ,
      IsPaper2GlobalClassicalSolution intervalDomainM p u v ∧
      InitialTrace intervalDomainM u₀ u := by
  let u := reachableArbitrarilyLongGluedUM hreach
  let v := reachableArbitrarilyLongGluedVM hreach
  refine ⟨u, v, ?_, ?_⟩
  · intro T hT
    let dT : ReachableClassicalSolutionDataM p u₀ T :=
      reachableClassicalSolutionDataMOfReach (hreach T hT)
    refine classicalSolutionLocalityUnderIooAgreement_intervalDomainM
      p hT dT.sol ?_
    intro t ht0 htT x
    exact reachableArbitrarilyLongGluedM_eq_reachableData_of_overlapUnique
      huniq hreach dT t ht0 htT x
  · exact reachableArbitrarilyLongGluedUM_initialTrace_of_overlapUnique
      huniq hreach
end Chemotaxis.Paper2.IntervalDomainMContinuation
end
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13StrictBoundedness
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral
open Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma strictEndpointExponent_gt_two (p : CM2Params) :
    2 < strictEndpointExponent p := by
  unfold strictEndpointExponent
  linarith [le_max_left (2 : ℝ) (max p.m p.γ)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma strictEndpointExponent_gt_m (p : CM2Params) :
    p.m < strictEndpointExponent p := by
  unfold strictEndpointExponent
  linarith [le_max_right (2 : ℝ) (max p.m p.γ),
    le_max_left p.m p.γ]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma strictEndpointExponent_ge_gamma (p : CM2Params) :
    p.γ ≤ strictEndpointExponent p := by
  unfold strictEndpointExponent
  linarith [le_max_right (2 : ℝ) (max p.m p.γ),
    le_max_right p.m p.γ]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 lemma boundedBefore_of_selected_power
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hLp : LpPowerBoundedBefore intervalDomainM
      (strictEndpointExponent p) T u) :
    IsPaper2BoundedBefore intervalDomainM T u := by
  let P := strictEndpointExponent p
  let Q := P / p.m
  have hP2 : 2 < P := strictEndpointExponent_gt_two p
  have hmP : p.m < P := strictEndpointExponent_gt_m p
  have hP : 1 < P := lt_trans one_lt_two hP2
  have hQ : 1 < Q := by
    dsimp [Q]
    exact (lt_div_iff₀ p.hm).2 (by simpa using hmP)
  have hmQ : p.m * Q = P := by
    dsimp [Q]
    field_simp [p.hm.ne']
  have hγP : p.γ ≤ P := strictEndpointExponent_ge_gamma p
  exact boundedBefore_of_lp_restarted_affine_general hu₀ hsol htrace
    hP hQ hmQ hγP hLp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Strict alternative (i), in the positive-sensitivity branch, gives
boundedness on the entire classical horizon.  The nonpositive-sensitivity
branch belongs to Theorem 1.1 and is intentionally not hidden here. -/
theorem boundedBefore_strict_case_i_positive_chi
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hb : 0 < p.b) (hchi : 0 < p.χ₀)
    (hgap : p.m + p.γ - 1 < p.α) :
    IsPaper2BoundedBefore intervalDomainM T u := by
  apply boundedBefore_of_selected_power hu₀ hsol htrace
  exact strong_case_i_lp_power_bounded_before hu₀ hsol htrace hb hchi.le
    (strictEndpointExponent_gt_two p) hgap
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Strict alternative (ii) gives boundedness on the entire classical
horizon.  Its energy proof uses the squared cross coefficient and therefore
does not require a sign assumption on `chi_0`. -/
theorem boundedBefore_strict_case_ii
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hb : 0 < p.b) (hbeta : (1 / 2 : ℝ) ≤ p.β)
    (hgap : 2 * p.m + p.γ - 2 < p.α) :
    IsPaper2BoundedBefore intervalDomainM T u := by
  apply boundedBefore_of_selected_power hu₀ hsol htrace
  exact strong_case_ii_lp_power_bounded_before hu₀ hsol htrace hb
    (strictEndpointExponent_gt_two p) hbeta hgap
end Chemotaxis.Paper2.IntervalDomainTheorem13StrictBoundedness
end
end

section
open Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainPoint intervalDomainLift intervalDomainM intervalDomainClassicalRegularity)
open Chemotaxis.IntervalDomainExistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful general-`m` classical predicate is likewise determined by
its strict positive subhorizons. -/
theorem isPaper2ClassicalSolution_intervalDomainM_of_strict_subhorizons
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hT : 0 < T)
    (hsub : ∀ S, 0 < S → S < T →
      IsPaper2ClassicalSolution intervalDomainM p S u v) :
    IsPaper2ClassicalSolution intervalDomainM p T u v := by
  refine IsPaper2ClassicalSolution.of_components hT
    (intervalDomainClassicalRegularity_of_strict_subhorizons hT
      (fun S hS0 hST => (hsub S hS0 hST).regularity)) ?_ ?_ ?_ ?_ ?_
  · intro t x ht0 htT
    let S : ℝ := (t + T) / 2
    exact (hsub S (by dsimp [S]; linarith) (by dsimp [S]; linarith)).u_pos_prime
      ht0 (by dsimp [S]; linarith)
  · intro t x ht0 htT
    let S : ℝ := (t + T) / 2
    exact (hsub S (by dsimp [S]; linarith) (by dsimp [S]; linarith)).v_nonneg
      ht0 (by dsimp [S]; linarith)
  · intro t x ht0 htT hx
    let S : ℝ := (t + T) / 2
    exact (hsub S (by dsimp [S]; linarith) (by dsimp [S]; linarith)).pde_u
      ht0 (by dsimp [S]; linarith) hx
  · intro t x ht0 htT hx
    let S : ℝ := (t + T) / 2
    exact (hsub S (by dsimp [S]; linarith) (by dsimp [S]; linarith)).pde_v
      ht0 (by dsimp [S]; linarith) hx
  · intro t x ht0 htT hx
    let S : ℝ := (t + T) / 2
    exact (hsub S (by dsimp [S]; linarith) (by dsimp [S]; linarith)).neumann
      ht0 (by dsimp [S]; linarith) hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem reachable_le_finiteMaximalReachableHorizonM
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀))
    {T : ℝ} (hreach : ReachableClassicalHorizonM p u₀ T) :
    T ≤ finiteMaximalReachableHorizonM p u₀ := by
  exact le_csSup hbdd hreach
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem finiteMaximalReachableHorizonM_pos
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀))
    (hne : (reachableClassicalHorizonSetM p u₀).Nonempty) :
    0 < finiteMaximalReachableHorizonM p u₀ := by
  obtain ⟨T, hT⟩ := hne
  exact lt_of_lt_of_le hT.1
    (reachable_le_finiteMaximalReachableHorizonM hbdd hT)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem not_reachablePast_finiteMaximalReachableHorizonM
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀)) :
    ¬ ReachablePastM p u₀ (finiteMaximalReachableHorizonM p u₀) := by
  rintro ⟨T', hlt, hreach⟩
  exact (not_lt_of_ge
    (reachable_le_finiteMaximalReachableHorizonM hbdd hreach)) hlt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem boundedReachableGluedM_eq_reachableData_of_overlapUnique
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (huniq : IntervalMClassicalSolutionOverlapUniqueAt p u₀)
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀))
    (hne : (reachableClassicalHorizonSetM p u₀).Nonempty)
    {T : ℝ} (d : ReachableClassicalSolutionDataM p u₀ T) :
    ∀ t, 0 < t → t < T → ∀ x : intervalDomainPoint,
      boundedReachableGluedUM hbdd hne t x = d.u t x ∧
      boundedReachableGluedVM hbdd hne t x = d.v t x := by
  intro t ht0 htT x
  have hTle : T ≤ finiteMaximalReachableHorizonM p u₀ :=
    reachable_le_finiteMaximalReachableHorizonM hbdd
      ⟨d.T_pos, d.u, d.v, d.sol, d.trace⟩
  have htmax : t < finiteMaximalReachableHorizonM p u₀ :=
    lt_of_lt_of_le htT hTle
  let dpick := pickReachableAboveDataM hbdd hne htmax
  have htpick : t < (pickReachableAboveM hbdd hne htmax).1 :=
    (pickReachableAboveM hbdd hne htmax).2.2
  have hsame := huniq dpick d t ht0 (lt_min htpick htT) x
  constructor
  · have hglue : boundedReachableGluedUM hbdd hne t x = dpick.u t x := by
      unfold boundedReachableGluedUM
      simp only [ht0, htmax, and_self, dite_true, dpick,
        pickReachableAboveDataM]
    rw [hglue]
    exact hsame.1
  · have hglue : boundedReachableGluedVM hbdd hne t x = dpick.v t x := by
      unfold boundedReachableGluedVM
      simp only [ht0, htmax, and_self, dite_true, dpick,
        pickReachableAboveDataM]
    rw [hglue]
    exact hsame.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem boundedReachableGluedM_isClassical_on_strict_subhorizon
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (huniq : IntervalMClassicalSolutionOverlapUniqueAt p u₀)
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀))
    (hne : (reachableClassicalHorizonSetM p u₀).Nonempty)
    {S : ℝ} (hS0 : 0 < S)
    (hSmax : S < finiteMaximalReachableHorizonM p u₀) :
    IsPaper2ClassicalSolution intervalDomainM p S
      (boundedReachableGluedUM hbdd hne)
      (boundedReachableGluedVM hbdd hne) := by
  let Tpick : ℝ := (pickReachableAboveM hbdd hne hSmax).1
  let d : ReachableClassicalSolutionDataM p u₀ Tpick :=
    pickReachableAboveDataM hbdd hne hSmax
  have hST : S < Tpick := (pickReachableAboveM hbdd hne hSmax).2.2
  refine classicalSolutionLocalityUnderIooAgreement_intervalDomainM p hS0
    (isPaper2ClassicalSolution_intervalDomainM_mono hS0 (le_of_lt hST) d.sol) ?_
  intro t ht0 htS x
  exact boundedReachableGluedM_eq_reachableData_of_overlapUnique
    huniq hbdd hne d t ht0 (lt_trans htS hST) x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem boundedReachableGluedM_initialTrace_of_overlapUnique
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (huniq : IntervalMClassicalSolutionOverlapUniqueAt p u₀)
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀))
    (hne : (reachableClassicalHorizonSetM p u₀).Nonempty) :
    InitialTrace intervalDomainM u₀ (boundedReachableGluedUM hbdd hne) := by
  obtain ⟨T, hreach⟩ := hne
  have hne_again : (reachableClassicalHorizonSetM p u₀).Nonempty :=
    ⟨T, hreach⟩
  let d : ReachableClassicalSolutionDataM p u₀ T :=
    reachableClassicalSolutionDataMOfReach hreach
  intro ε hε
  obtain ⟨δ, hδ, htr⟩ := d.trace ε hε
  refine ⟨min δ T, lt_min hδ d.T_pos, ?_⟩
  intro t ht0 htmin
  have htδ : t < δ := lt_of_lt_of_le htmin (min_le_left _ _)
  have htT : t < T := lt_of_lt_of_le htmin (min_le_right _ _)
  have hsame := boundedReachableGluedM_eq_reachableData_of_overlapUnique
    huniq hbdd hne_again d t ht0 htT
  have hfun :
      (fun x : intervalDomainPoint =>
        boundedReachableGluedUM hbdd hne_again t x - u₀ x) =
      (fun x : intervalDomainPoint => d.u t x - u₀ x) := by
    funext x
    rw [(hsame x).1]
  change Chemotaxis.IntervalDomain.intervalDomainSupNorm
    (fun x : intervalDomainPoint =>
      boundedReachableGluedUM hbdd hne_again t x - u₀ x) < ε
  rw [hfun]
  simpa [intervalDomainM] using htr t ht0 htδ
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The bounded reachable supremum itself is realized by a faithful classical
solution and the original trace. -/
theorem realize_at_finiteMaximalReachableHorizonM_of_overlapUnique
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (huniq : IntervalMClassicalSolutionOverlapUniqueAt p u₀)
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀))
    (hne : (reachableClassicalHorizonSetM p u₀).Nonempty) :
    ∃ u v : ℝ → intervalDomainPoint → ℝ,
      IsPaper2ClassicalSolution intervalDomainM p
        (finiteMaximalReachableHorizonM p u₀) u v ∧
      InitialTrace intervalDomainM u₀ u := by
  let u := boundedReachableGluedUM hbdd hne
  let v := boundedReachableGluedVM hbdd hne
  have hT := finiteMaximalReachableHorizonM_pos hbdd hne
  refine ⟨u, v, ?_, ?_⟩
  · exact isPaper2ClassicalSolution_intervalDomainM_of_strict_subhorizons hT
      (fun S hS0 hSmax =>
        boundedReachableGluedM_isClassical_on_strict_subhorizon
          huniq hbdd hne hS0 hSmax)
  · exact boundedReachableGluedM_initialTrace_of_overlapUnique
      huniq hbdd hne
end Chemotaxis.Paper2.IntervalDomainMContinuation
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_integrable_of_pos_slice chemFluxMLifted_continuousOn_Icc_of_pos_slice
  chemFluxMLifted_continuous_of_pos_slice chemFluxMLifted_endpoint_zero
  chemFluxMLifted_endpoint_one)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Open-interval corollary of the endpoint-closed chemotaxis Hessian theorem. -/
theorem conjugateMildM_chemDuhamel_secondDeriv_continuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContinuousOn
      (fun x ↦ ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
        (fun z ↦ intervalConjugateKernelOperator (t - s)
          (chemFluxMLifted p (D.u s)) z) y) x)
      (Set.Ioo (0 : ℝ) 1) :=
  (conjugateMildM_chemDuhamel_secondDeriv_continuousOn_Icc
    D hu₀ hu₀_meas ht htT).mono Set.Ioo_subset_Icc_self
end Chemotaxis.Paper2
end
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13CriticalBootstrap
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalThreshold
open Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
open Chemotaxis.Paper2.IntervalDomainTheorem13StrictBoundedness
open Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral
open Chemotaxis.IntervalDomainExistence
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Alternative (iv) at an arbitrary finite target.  Choosing any positive
Young parameter leaves part of the diffusion available for the fixed-target
interpolation. -/
theorem critical_case_iv_cross_bound
    {p : CM2Params} {T P eps : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hbeta : (1 / 2 : ℝ) ≤ p.β)
    (hcrit : p.α = 2 * p.m + p.γ - 2)
    (hP : 1 < P) (hvalid : 2 - 2 * p.m < P) (heps : 0 < eps) :
    ∀ t, 0 < t → t < T →
      p.χ₀ * (P - 1) * lpSignedCrossIntegralM p P u v t ≤
        eps * intervalDomainLpWeightedGradientDissipation P u t +
          ((|p.χ₀| * (P - 1)) ^ 2 / (4 * eps) *
            Theta_beta (2 * p.β - 1) * theorem13CriticalProfile p P) *
            intervalDomain.integral (fun x => (u t x) ^ (P + p.α)) := by
  let r0 : ℝ := P + p.m - 1
  let r2 : ℝ := P + 2 * p.m - 2
  let s : ℝ := P + p.α
  let q : ℝ := s / p.γ
  let beta' : ℝ := 2 * p.β - 1
  let Cmix : ℝ := |p.χ₀| * (P - 1)
  let Cj : ℝ := Cmix ^ 2 / (4 * eps)
  have hP0 : 0 < P := zero_lt_one.trans hP
  have hP1 : 0 < P - 1 := sub_pos.mpr hP
  have hr0 : 0 < r0 := by dsimp [r0]; linarith [p.hm]
  have hr2 : 0 < r2 := by dsimp [r2]; linarith
  have hs : 0 < s := by dsimp [s]; exact add_pos hP0 p.hα
  have hrs : s = r2 + p.γ := by dsimp [s, r2]; linarith
  have hq : 1 < q := by
    dsimp [q]
    rw [one_lt_div p.hγ, hrs]
    linarith
  have hbeta' : 0 ≤ beta' := by dsimp [beta']; linarith
  have hCmix : 0 ≤ Cmix := by dsimp [Cmix]; positivity
  have hCj : 0 ≤ Cj := by dsimp [Cj]; positivity
  intro t ht0 htT
  let G : ℝ := ∫ x in (0 : ℝ)..1,
    intervalDomainLift (u t) x ^ (P - 2) *
      |deriv (intervalDomainLift (u t)) x| ^ 2
  let Z : ℝ := ∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ s
  let J : ℝ := descentVGradient r2 (2 * p.β) u v t
  have hsigned := signedCross_abs_le_descentMixed
    (p := p) (T := T) (t := t) (pExp := P) (u := u) (v := v)
      hsol ht0 htT
  have hcross0 : p.χ₀ * (P - 1) * lpSignedCrossIntegralM p P u v t ≤
      Cmix * descentMixed r0 p.β u v t := by
    have habs : |p.χ₀ * (P - 1) * lpSignedCrossIntegralM p P u v t| ≤
        Cmix * descentMixed r0 p.β u v t := by
      rw [abs_mul, abs_mul, abs_of_pos hP1]
      dsimp [Cmix, r0]
      exact mul_le_mul_of_nonneg_left hsigned
        (mul_nonneg (abs_nonneg _) hP1.le)
    exact (le_abs_self _).trans habs
  have hyoung := descentMixed_young
    (pExp := P) (r := r0) (C := Cmix) (eps := eps)
      hsol ht0 htT heps
  have hrYoung : 2 * r0 - P = r2 := by dsimp [r0, r2]; ring
  rw [hrYoung] at hyoung
  have hcross1 : p.χ₀ * (P - 1) * lpSignedCrossIntegralM p P u v t ≤
      eps * G + Cj * J := by
    calc
      _ ≤ Cmix * descentMixed r0 p.β u v t := hcross0
      _ ≤ eps * G + Cj * J := by simpa [G, Cj, J] using hyoung
  have hJeq : J = ∫ x in (0 : ℝ)..1,
      intervalDomainLift (u t) x ^ r2 *
        (|deriv (intervalDomainLift (v t)) x| ^ 2 /
          (1 + intervalDomainLift (v t) x) ^ (1 + beta')) := by
    have hj := descentVGradient_eq_div
      (r := r2) (eta := 2 * p.β) hsol ht0 htT
    simpa [J, beta'] using hj
  have hJ := critical_weighted_gradient_moment_le_paperMstar
    (r := r2) (s := s) (beta := beta') hsol ht0 htT hbeta' hr2 hrs
  dsimp only at hJ
  rw [← hJeq] at hJ
  have hroot : intervalPaperMstar p q ^ (1 / q) =
      theorem13CriticalProfile p P := by
    unfold theorem13CriticalProfile
    rw [show (P + p.α) / p.γ = q by rfl]
    congr 1
    dsimp [q, s]
    field_simp [p.hγ.ne', (add_pos hP0 p.hα).ne']
  rw [hroot] at hJ
  have hCJ : Cj * J ≤
      (Cj * Theta_beta beta' * theorem13CriticalProfile p P) * Z := by
    have hmul := mul_le_mul_of_nonneg_left hJ hCj
    simpa [Z, mul_assoc] using hmul
  have hcross : p.χ₀ * (P - 1) * lpSignedCrossIntegralM p P u v t ≤
      eps * G +
        (Cj * Theta_beta beta' * theorem13CriticalProfile p P) * Z := by
    nlinarith
  have hGeq : intervalDomainLpWeightedGradientDissipation P u t = G :=
    weightedDissipation_eq_lift P u t
  have hZeq : Z = intervalDomain.integral
      (fun x => (u t x) ^ (P + p.α)) := by
    dsimp [Z, s]
    exact (intervalDomain_integral_power_lift
      (a := P + p.α) (f := u t)).symm
  rw [← hGeq, hZeq] at hcross
  simpa [Cj, Cmix, beta'] using hcross
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Existential wrapper retained for the finite-horizon boundedness chain. -/
theorem critical_target_lp_energy_damping_of_cross
    {p : CM2Params} {T p0 P epsCross Kcross : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hP : 1 < P) (hp0 : 0 < p0) (hp0P : p0 ≤ P)
    (halpha2 : p.α < 2 * p0)
    (hseed : LpPowerBoundedBefore intervalDomainM p0 T u)
    (hepsGap : epsCross < P - 1)
    (hKcross : 0 ≤ Kcross)
    (hcross : ∀ t, 0 < t → t < T →
      p.χ₀ * (P - 1) * lpSignedCrossIntegralM p P u v t ≤
        epsCross * intervalDomainLpWeightedGradientDissipation P u t +
          Kcross * intervalDomain.integral
            (fun x => (u t x) ^ (P + p.α))) :
    ∃ D ≥ 0, ∀ t, 0 < t → t < T →
      (1 / P) * deriv (fun τ => intervalDomainLpEnergy P u τ) t +
        intervalDomainLpEnergy P u t ≤ D := by
  obtain ⟨C0, hseed0⟩ := hseed
  refine ⟨criticalTargetDampingConstant p p0 P epsCross Kcross C0, ?_⟩
  exact critical_target_lp_energy_damping_of_bound hsol hP hp0 hp0P
    halpha2 hseed0 hepsGap hKcross hcross
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem critical_target_lp_power_bounded_before_of_cross
    {p : CM2Params} {T p0 P epsCross Kcross : ℝ}
    {u₀ : intervalDomain.Point → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hP : 1 < P) (hp0 : 0 < p0) (hp0P : p0 ≤ P)
    (halpha2 : p.α < 2 * p0)
    (hseed : LpPowerBoundedBefore intervalDomainM p0 T u)
    (hepsGap : epsCross < P - 1)
    (hKcross : 0 ≤ Kcross)
    (hcross : ∀ t, 0 < t → t < T →
      p.χ₀ * (P - 1) * lpSignedCrossIntegralM p P u v t ≤
        epsCross * intervalDomainLpWeightedGradientDissipation P u t +
          Kcross * intervalDomain.integral
            (fun x => (u t x) ^ (P + p.α))) :
    LpPowerBoundedBefore intervalDomainM P T u := by
  obtain ⟨D, _hD, hdamp⟩ := critical_target_lp_energy_damping_of_cross
    hsol hP hp0 hp0P halpha2 hseed hepsGap hKcross hcross
  exact lp_power_bounded_before_of_linear_damping hu₀ hsol htrace
    hP zero_lt_one (by simpa using hdamp)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma criticalEndpointExponent_gt_seed (p : CM2Params) (p0 : ℝ) :
    p0 < criticalEndpointExponent p p0 := by
  unfold criticalEndpointExponent
  linarith [le_max_right (strictEndpointExponent p) p0]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma criticalEndpointExponent_gt_two (p : CM2Params) (p0 : ℝ) :
    2 < criticalEndpointExponent p p0 := by
  unfold criticalEndpointExponent
  linarith [le_max_left (strictEndpointExponent p) p0,
    strictEndpointExponent_gt_two p]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma criticalEndpointExponent_gt_m (p : CM2Params) (p0 : ℝ) :
    p.m < criticalEndpointExponent p p0 :=
  (strictEndpointExponent_gt_m p).trans (by
    unfold criticalEndpointExponent
    linarith [le_max_left (strictEndpointExponent p) p0])
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma criticalEndpointExponent_ge_gamma (p : CM2Params) (p0 : ℝ) :
    p.γ ≤ criticalEndpointExponent p p0 :=
  (strictEndpointExponent_ge_gamma p).trans (by
    unfold criticalEndpointExponent
    linarith [le_max_left (strictEndpointExponent p) p0])
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem boundedBefore_of_critical_endpoint_power
    {p : CM2Params} {T p0 : ℝ}
    {u₀ : intervalDomain.Point → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hLp : LpPowerBoundedBefore intervalDomainM
      (criticalEndpointExponent p p0) T u) :
    IsPaper2BoundedBefore intervalDomainM T u := by
  let P := criticalEndpointExponent p p0
  let Q := P / p.m
  have hP : 1 < P := one_lt_two.trans (criticalEndpointExponent_gt_two p p0)
  have hmP : p.m < P := criticalEndpointExponent_gt_m p p0
  have hQ : 1 < Q := by
    dsimp [Q]
    exact (lt_div_iff₀ p.hm).2 (by simpa using hmP)
  have hmQ : p.m * Q = P := by
    dsimp [Q]
    field_simp [p.hm.ne']
  exact boundedBefore_of_lp_restarted_affine_general hu₀ hsol htrace
    hP hQ hmQ (criticalEndpointExponent_ge_gamma p p0) hLp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The original critical alternative (iii), with the literal paper constant,
closes on every finite classical horizon. -/
theorem boundedBefore_critical_case_iii
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomain.Point → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hN : p.N = 1) (hb : 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hchi : 0 < p.χ₀) (hbeta : 0 ≤ p.β)
    (hcrit : p.α = p.m + p.γ - 1)
    (hthreshold :
      positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
        p.χ₀ <
          ((positivePart ((p.N : ℝ) * p.α - 2) + 2 * p.m) * p.b) /
            (positivePart ((p.N : ℝ) * p.α - 2) *
              (p.ν + Psi_beta p.β * theorem13CriticalK p))) :
    IsPaper2BoundedBefore intervalDomainM T u := by
  obtain ⟨p0, hqp0, hseed⟩ := critical_case_iii_threshold_lp_seed
    hN hb hu₀ hsol htrace hchi hbeta hcrit hthreshold
  let P := criticalEndpointExponent p p0
  have hp0 : 0 < p0 :=
    (theorem13CriticalQStar_pos p).trans hqp0
  have hp0P : p0 ≤ P := (criticalEndpointExponent_gt_seed p p0).le
  have hP : 1 < P := one_lt_two.trans (criticalEndpointExponent_gt_two p p0)
  have hqeq := theorem13CriticalQStar_eq_interval p hN
  have halphaHalf : p.α / 2 ≤ theorem13CriticalQStar p := by
    rw [hqeq]
    exact le_max_right _ _
  have halpha2 : p.α < 2 * p0 := by linarith
  let Kcross := criticalCaseIIICoefficient p P
  have hsP : 1 < (P + p.α) / p.γ := by
    rw [one_lt_div p.hγ, hcrit]
    linarith [p.hm]
  have hKcross : 0 ≤ Kcross := by
    dsimp [Kcross, criticalCaseIIICoefficient]
    have hden : 0 < P - 1 + p.m := by linarith [p.hm]
    have hpsi := Psi_beta_nonneg hbeta
    have hprof := (theorem13CriticalProfile_pos p hsP).le
    exact mul_nonneg
      (div_nonneg (mul_nonneg hchi.le (sub_pos.mpr hP).le) hden.le)
      (add_nonneg p.hν.le (mul_nonneg hpsi hprof))
  have hcross := critical_case_iii_cross_bound
    hsol hchi hbeta hcrit hP
  have hLp : LpPowerBoundedBefore intervalDomainM P T u :=
    critical_target_lp_power_bounded_before_of_cross
      hu₀ hsol htrace hP hp0 hp0P halpha2 hseed
      (by linarith : (0 : ℝ) < P - 1) hKcross (by
        intro t ht0 htT
        simpa [Kcross] using hcross t ht0 htT)
  exact boundedBefore_of_critical_endpoint_power hu₀ hsol htrace hLp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Corrected critical alternative (iv).  The additional `q_* > 2-2m`
assumption is the missing Proposition-2.2 exponent-domain condition in the
printed proof. -/
theorem boundedBefore_critical_case_iv_corrected
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomain.Point → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hN : p.N = 1) (hb : 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hchi : 0 < p.χ₀) (hbeta : (1 / 2 : ℝ) ≤ p.β)
    (hcrit : p.α = 2 * p.m + p.γ - 2)
    (hvalid : 2 - 2 * p.m < theorem13CriticalQStar p)
    (hthreshold :
      positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
        p.χ₀ < Real.sqrt
          (8 * p.b /
            (positivePart ((p.N : ℝ) * p.α - 2) *
              Theta_beta (2 * p.β - 1) * theorem13CriticalK p))) :
    IsPaper2BoundedBefore intervalDomainM T u := by
  obtain ⟨p0, hqp0, hseed⟩ := critical_case_iv_threshold_lp_seed
    hN hb hu₀ hsol htrace hchi hbeta hcrit hvalid hthreshold
  let P := criticalEndpointExponent p p0
  have hp0 : 0 < p0 := (theorem13CriticalQStar_pos p).trans hqp0
  have hp0P : p0 ≤ P := (criticalEndpointExponent_gt_seed p p0).le
  have hP : 1 < P := one_lt_two.trans (criticalEndpointExponent_gt_two p p0)
  have hvalidP : 2 - 2 * p.m < P :=
    hvalid.trans (hqp0.trans (criticalEndpointExponent_gt_seed p p0))
  have hqeq := theorem13CriticalQStar_eq_interval p hN
  have halphaHalf : p.α / 2 ≤ theorem13CriticalQStar p := by
    rw [hqeq]
    exact le_max_right _ _
  have halpha2 : p.α < 2 * p0 := by linarith
  let epsCross : ℝ := (P - 1) / 2
  let Kcross : ℝ :=
    ((|p.χ₀| * (P - 1)) ^ 2 / (4 * epsCross) *
      Theta_beta (2 * p.β - 1) * theorem13CriticalProfile p P)
  have heps : 0 < epsCross := by dsimp [epsCross]; linarith
  have hepsGap : epsCross < P - 1 := by dsimp [epsCross]; linarith
  have hsP : 1 < (P + p.α) / p.γ := by
    rw [one_lt_div p.hγ, hcrit]
    linarith
  have hbeta' : 0 ≤ 2 * p.β - 1 := by linarith
  have hKcross : 0 ≤ Kcross := by
    dsimp [Kcross]
    exact mul_nonneg
      (mul_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) heps.le))
        (Theta_beta_nonneg hbeta'))
      (theorem13CriticalProfile_pos p hsP).le
  have hcross := critical_case_iv_cross_bound
    hsol hbeta hcrit hP hvalidP heps
  have hLp : LpPowerBoundedBefore intervalDomainM P T u :=
    critical_target_lp_power_bounded_before_of_cross
      hu₀ hsol htrace hP hp0 hp0P halpha2 hseed
      hepsGap hKcross (by
        intro t ht0 htT
        simpa [Kcross, epsCross] using hcross t ht0 htT)
  exact boundedBefore_of_critical_endpoint_power hu₀ hsol htrace hLp
end Chemotaxis.Paper2.IntervalDomainTheorem13CriticalBootstrap
end
end

section
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13StrictGlobalBoundedness
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral
open Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
open Chemotaxis.Paper2.IntervalDomainTheorem13StrictBoundedness
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A fixed autonomous damping inequality plus a finite initial-window bound
gives one power bound for every positive time. -/
theorem lp_power_bounded_global_of_linear_damping_and_initial_window
    {p : CM2Params} {P D : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (hP : 1 < P)
    (hdamp : ∀ t, 0 < t →
      (1 / P) * deriv (fun τ => intervalDomainLpEnergy P u τ) t +
        intervalDomainLpEnergy P u t ≤ D)
    (hearly : LpPowerBoundedBefore intervalDomainM P 2 u) :
    ∃ C, ∀ t, 0 < t →
      intervalDomainM.integral (fun x => (u t x) ^ P) ≤ C := by
  obtain ⟨Clate, hlate⟩ :=
    lp_power_bounded_global_after_one_of_linear_damping hglobal hP hdamp
  obtain ⟨Cearly, hearlyBound⟩ := hearly
  refine ⟨max Cearly Clate, ?_⟩
  intro t ht0
  by_cases ht2 : t < 2
  · exact (hearlyBound t ht0 ht2).trans (le_max_left _ _)
  · have ht1 : 1 ≤ t := by linarith
    exact (hlate t ht1).trans (le_max_right _ _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Strict alternative (i) has a horizon-independent global supremum bound. -/
theorem boundedGlobal_strict_case_i_positive_chi
    {p : CM2Params}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hb : 0 < p.b) (hchi : 0 < p.χ₀)
    (hgap : p.m + p.γ - 1 < p.α) :
    IsPaper2Bounded intervalDomainM u := by
  let P : ℝ := strictEndpointExponent p
  let Q : ℝ := P / p.m
  have hP2 : 2 < P := strictEndpointExponent_gt_two p
  have hP : 1 < P := one_lt_two.trans hP2
  have hmP : p.m < P := strictEndpointExponent_gt_m p
  have hQ : 1 < Q := by
    dsimp [Q]
    exact (lt_div_iff₀ p.hm).2 (by simpa using hmP)
  have hmQ : p.m * Q = P := by
    dsimp [Q]
    field_simp [p.hm.ne']
  have hdamp : ∀ t, 0 < t →
      (1 / P) * deriv (fun τ => intervalDomainLpEnergy P u τ) t +
        intervalDomainLpEnergy P u t ≤ strongCaseIDampingConstant p P := by
    intro t ht0
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t < T := by dsimp [T]; linarith
    exact (strong_case_i_lp_energy_damping
      (hglobal.classical hT) hb hchi.le hP2 hgap).2 t ht0 htT
  have hearly : LpPowerBoundedBefore intervalDomainM P 2 u :=
    strong_case_i_lp_power_bounded_before hu₀
      (hglobal.classical (by norm_num)) htrace hb hchi.le hP2 hgap
  obtain ⟨C, hpower⟩ :=
    lp_power_bounded_global_of_linear_damping_and_initial_window
      hglobal hP hdamp hearly
  exact boundedGlobal_of_lp_restarted_affine_general hglobal hP hQ hmQ
    (strictEndpointExponent_ge_gamma p) hpower
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Strict alternative (ii) has a horizon-independent global supremum bound. -/
theorem boundedGlobal_strict_case_ii
    {p : CM2Params}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hb : 0 < p.b) (hbeta : (1 / 2 : ℝ) ≤ p.β)
    (hgap : 2 * p.m + p.γ - 2 < p.α) :
    IsPaper2Bounded intervalDomainM u := by
  let P : ℝ := strictEndpointExponent p
  let Q : ℝ := P / p.m
  have hP2 : 2 < P := strictEndpointExponent_gt_two p
  have hP : 1 < P := one_lt_two.trans hP2
  have hmP : p.m < P := strictEndpointExponent_gt_m p
  have hQ : 1 < Q := by
    dsimp [Q]
    exact (lt_div_iff₀ p.hm).2 (by simpa using hmP)
  have hmQ : p.m * Q = P := by
    dsimp [Q]
    field_simp [p.hm.ne']
  have hdamp : ∀ t, 0 < t →
      (1 / P) * deriv (fun τ => intervalDomainLpEnergy P u τ) t +
        intervalDomainLpEnergy P u t ≤ strongCaseIIDampingConstant p P := by
    intro t ht0
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t < T := by dsimp [T]; linarith
    exact (strong_case_ii_lp_energy_damping
      (hglobal.classical hT) hb hP2 hbeta hgap).2 t ht0 htT
  have hearly : LpPowerBoundedBefore intervalDomainM P 2 u :=
    strong_case_ii_lp_power_bounded_before hu₀
      (hglobal.classical (by norm_num)) htrace hb hP2 hbeta hgap
  obtain ⟨C, hpower⟩ :=
    lp_power_bounded_global_of_linear_damping_and_initial_window
      hglobal hP hdamp hearly
  exact boundedGlobal_of_lp_restarted_affine_general hglobal hP hQ hmQ
    (strictEndpointExponent_ge_gamma p) hpower
end Chemotaxis.Paper2.IntervalDomainTheorem13StrictGlobalBoundedness
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Open-interval corollary of the endpoint-closed reaction Hessian theorem. -/
theorem conjugateMildM_logisticDuhamel_secondDeriv_continuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContinuousOn
      (fun x ↦ ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) y) x)
      (Set.Ioo (0 : ℝ) 1) :=
  (conjugateMildM_logisticDuhamel_secondDeriv_continuousOn_Icc
    D hu₀ hu₀_meas ht htT).mono Set.Ioo_subset_Icc_self
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Every positive-time faithful mild slice has a genuine second spatial
derivative at each interior point. -/
theorem conjugateMildM_intervalDomainLift_deriv_hasDerivAt_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ deriv (intervalDomainLift (D.u t)) y)
      ((∫ z, deriv (fun y ↦ deriv
          (fun w ↦ intervalNeumannFullKernel t w z) y) x *
            intervalDomainLift u₀ z ∂(intervalMeasure 1))
        + (-p.χ₀) * (∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
            (fun z ↦ intervalConjugateKernelOperator (t - s)
              (chemFluxMLifted p (D.u s)) z) y) x)
        + ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
            (fun z ↦ intervalFullSemigroupOperator (t - s)
              (logisticLifted p (D.u s)) z) y) x)
      x := by
  let I : ℝ → ℝ := fun y ↦
    deriv (fun z ↦ intervalFullSemigroupOperator t (intervalDomainLift u₀) z) y
  let Cleg : ℝ → ℝ := fun y ↦
    ∫ s in (0 : ℝ)..t, deriv
      (fun z ↦ intervalConjugateKernelOperator (t - s)
        (chemFluxMLifted p (D.u s)) z) y
  let Rleg : ℝ → ℝ := fun y ↦
    ∫ s in (0 : ℝ)..t, deriv
      (fun z ↦ intervalFullSemigroupOperator (t - s)
        (logisticLifted p (D.u s)) z) y
  let rhs : ℝ → ℝ := fun y ↦ I y + (-p.χ₀) * Cleg y + Rleg y
  have hinit :=
    Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_deriv_fst
      ht hu₀_meas hu₀ x
  have hchem := conjugateMildM_chemDuhamel_deriv_hasDerivAt_interior
    D hu₀ hu₀_meas ht htT hx
  have hreact := conjugateMildM_logisticDuhamel_deriv_hasDerivAt_interior
    D hu₀ hu₀_meas ht htT hx
  have hrhs : HasDerivAt rhs
      ((∫ z, deriv (fun y ↦ deriv
          (fun w ↦ intervalNeumannFullKernel t w z) y) x *
            intervalDomainLift u₀ z ∂(intervalMeasure 1))
        + (-p.χ₀) * (∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
            (fun z ↦ intervalConjugateKernelOperator (t - s)
              (chemFluxMLifted p (D.u s)) z) y) x)
        + ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
            (fun z ↦ intervalFullSemigroupOperator (t - s)
              (logisticLifted p (D.u s)) z) y) x) x := by
    dsimp [rhs, I, Cleg, Rleg]
    exact (hinit.add (hchem.const_mul (-p.χ₀))).add hreact
  have hev : (fun y ↦ deriv (intervalDomainLift (D.u t)) y) =ᶠ[nhds x] rhs := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hwhole := conjugateMildM_intervalDomainLift_hasDerivAt_interior
      D hu₀ hu₀_meas (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
        ht htT hy
    have hinit_first :=
      Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_fst
        ht hu₀_meas hu₀ y
    dsimp [rhs, I, Cleg, Rleg]
    rw [hwhole.deriv, hinit_first.deriv]
  exact hev.hasDerivAt_iff.mpr hrhs
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded) in
/-- The genuine second spatial derivative of every positive-time faithful
mild slice is continuous on the open physical interval. -/
theorem conjugateMildM_intervalDomainLift_secondDeriv_continuousOn_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContinuousOn
      (fun x ↦ deriv (fun y ↦ deriv (intervalDomainLift (D.u t)) y) x)
      (Set.Ioo (0 : ℝ) 1) := by
  let I₂ : ℝ → ℝ := fun x ↦ deriv (fun y ↦ deriv
    (fun z ↦ intervalFullSemigroupOperator t (intervalDomainLift u₀) z) y) x
  let C₂ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
    (fun z ↦ intervalConjugateKernelOperator (t - s)
      (chemFluxMLifted p (D.u s)) z) y) x
  let R₂ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
    (fun z ↦ intervalFullSemigroupOperator (t - s)
      (logisticLifted p (D.u s)) z) y) x
  let rhs : ℝ → ℝ := fun x ↦ I₂ x + (-p.χ₀) * C₂ x + R₂ x
  have hu₀_int : Integrable (intervalDomainLift u₀) (intervalMeasure 1) :=
    Chemotaxis.IntervalDomain.intervalMeasure_integrable_of_abs_bound hu₀_meas hu₀
  have hinit : ContinuousOn I₂ (Set.Ioo (0 : ℝ) 1) := by
    exact
      (intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded
        ht hu₀_int hu₀).mono Set.Ioo_subset_Icc_self
  have hchem : ContinuousOn C₂ (Set.Ioo (0 : ℝ) 1) := by
    exact conjugateMildM_chemDuhamel_secondDeriv_continuousOn
      D hu₀ hu₀_meas ht htT
  have hreact : ContinuousOn R₂ (Set.Ioo (0 : ℝ) 1) := by
    exact conjugateMildM_logisticDuhamel_secondDeriv_continuousOn
      D hu₀ hu₀_meas ht htT
  have hrhs : ContinuousOn rhs (Set.Ioo (0 : ℝ) 1) := by
    dsimp [rhs]
    exact (hinit.add (continuousOn_const.mul hchem)).add hreact
  have heq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun y ↦ deriv (intervalDomainLift (D.u t)) y) x = rhs x := by
    intro x hx
    have hwhole := conjugateMildM_intervalDomainLift_deriv_hasDerivAt_interior
      D hu₀ hu₀_meas ht htT hx
    have hinit_deriv :=
      Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_deriv_fst
        ht hu₀_meas hu₀ x
    dsimp [rhs, I₂, C₂, R₂]
    rw [hwhole.deriv, hinit_deriv.deriv]
  exact hrhs.congr (fun x hx ↦ heq x hx)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Every positive-time faithful mild slice is spatially `C²` on the open
physical interval, with no regularity premise beyond the mild-solution data
and the original bounded measurable datum. -/
theorem conjugateMildM_intervalDomainLift_contDiffOn_two_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContDiffOn ℝ 2 (intervalDomainLift (D.u t)) (Set.Ioo (0 : ℝ) 1) := by
  have hdiff : DifferentiableOn ℝ (intervalDomainLift (D.u t))
      (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    exact (conjugateMildM_intervalDomainLift_hasDerivAt_interior
      D hu₀ hu₀_meas (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
        ht htT hx).differentiableAt.differentiableWithinAt
  have hderiv_diff : DifferentiableOn ℝ
      (fun x ↦ deriv (intervalDomainLift (D.u t)) x)
      (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    exact (conjugateMildM_intervalDomainLift_deriv_hasDerivAt_interior
      D hu₀ hu₀_meas ht htT hx).differentiableAt.differentiableWithinAt
  have hsecond_cont :=
    conjugateMildM_intervalDomainLift_secondDeriv_continuousOn_interior
      D hu₀ hu₀_meas ht htT
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨hdiff, ?_, ?_⟩
  · norm_num
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨hderiv_diff, ?_, ?_⟩
  · norm_num
  exact contDiffOn_zero.mpr hsecond_cont
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Closed spatial `C²` together with the endpoint ordinary-derivative values
required by the classical-regularity record. -/
theorem conjugateMildM_intervalDomainLift_closedC2_endpointDerivs
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContDiffOn ℝ 2 (intervalDomainLift (D.u t)) (Set.Icc (0 : ℝ) 1) ∧
      deriv (intervalDomainLift (D.u t)) 0 = 0 ∧
      deriv (intervalDomainLift (D.u t)) 1 = 0 := by
  exact ⟨conjugateMildM_intervalDomainLift_contDiffOn_two_closed
      D hu₀ hu₀_meas ht htT,
    Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eq_zero_at_zero _,
    Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eq_zero_at_one _⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedBoundedness
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalBootstrap
open Chemotaxis.Paper2.IntervalDomainTheorem13StrictBoundedness
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every finite classical branch of the faithful general-`m` equation is
bounded under one of the four corrected strong-logistic alternatives and
positive sensitivity. -/
theorem boundedBefore_of_correctedStrongLogistic_positive_chi
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomain.Point → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hN : p.N = 1) (hb : 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hchi : 0 < p.χ₀)
    (hstrong : CorrectedStrongLogisticCondition p) :
    IsPaper2BoundedBefore intervalDomainM T u := by
  rcases hstrong with hI | hII | hIII | hIV
  · exact boundedBefore_strict_case_i_positive_chi
      hu₀ hsol htrace hb hchi hI.2
  · exact boundedBefore_strict_case_ii
      hu₀ hsol htrace hb hII.1 hII.2
  · exact boundedBefore_critical_case_iii
      hN hb hu₀ hsol htrace hchi hIII.1 hIII.2.1 hIII.2.2
  · exact boundedBefore_critical_case_iv_corrected
      hN hb hu₀ hsol htrace hchi hIV.1 hIV.2.1 hIV.2.2.1 hIV.2.2.2
end Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedBoundedness
end
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13CriticalGlobalBoundedness
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral
open Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
open Chemotaxis.Paper2.IntervalDomainTheorem13StrictBoundedness
open Chemotaxis.Paper2.IntervalDomainTheorem13StrictGlobalBoundedness
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalThreshold
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalBootstrap
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The critical (iii) threshold produces a single all-time seed bound. -/
theorem exists_case_iii_seed_power_global
    {p : CM2Params}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hN : p.N = 1) (hb : 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hchi : 0 < p.χ₀) (hbeta : 0 ≤ p.β)
    (hcrit : p.α = p.m + p.γ - 1)
    (hthreshold :
      positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
        p.χ₀ <
          ((positivePart ((p.N : ℝ) * p.α - 2) + 2 * p.m) * p.b) /
            (positivePart ((p.N : ℝ) * p.α - 2) *
              (p.ν + Psi_beta p.β * theorem13CriticalK p))) :
    ∃ p0, theorem13CriticalQStar p < p0 ∧
      ∃ C0, ∀ t, 0 < t →
        intervalDomainM.integral (fun x => (u t x) ^ p0) ≤ C0 := by
  obtain ⟨p0, hqp0, hcoef⟩ := exists_case_iii_seed_exponent
    p hN hb hchi hbeta hcrit hthreshold
  have hp0 : 1 < p0 :=
    lt_of_le_of_lt (one_le_theorem13CriticalQStar p) hqp0
  have hdamp : ∀ t, 0 < t →
      (1 / p0) * deriv (fun τ => intervalDomainLpEnergy p0 u τ) t +
        intervalDomainLpEnergy p0 u t ≤
          criticalCaseIIIDampingConstant p p0 := by
    intro t ht0
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t < T := by dsimp [T]; linarith
    exact (critical_case_iii_lp_energy_damping
      (hglobal.classical hT) hchi hbeta hcrit hp0 hcoef).2 t ht0 htT
  have hearly : LpPowerBoundedBefore intervalDomainM p0 2 u :=
    critical_case_iii_lp_power_bounded_before hu₀
      (hglobal.classical (by norm_num)) htrace hchi hbeta hcrit hp0 hcoef
  exact ⟨p0, hqp0,
    lp_power_bounded_global_of_linear_damping_and_initial_window
      hglobal hp0 hdamp hearly⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The corrected critical (iv) threshold produces a single all-time seed. -/
theorem exists_case_iv_seed_power_global
    {p : CM2Params}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hN : p.N = 1) (hb : 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hchi : 0 < p.χ₀) (hbeta : (1 / 2 : ℝ) ≤ p.β)
    (hcrit : p.α = 2 * p.m + p.γ - 2)
    (hvalid : 2 - 2 * p.m < theorem13CriticalQStar p)
    (hthreshold :
      positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
        p.χ₀ < Real.sqrt
          (8 * p.b /
            (positivePart ((p.N : ℝ) * p.α - 2) *
              Theta_beta (2 * p.β - 1) * theorem13CriticalK p))) :
    ∃ p0, theorem13CriticalQStar p < p0 ∧
      2 - 2 * p.m < p0 ∧
      ∃ C0, ∀ t, 0 < t →
        intervalDomainM.integral (fun x => (u t x) ^ p0) ≤ C0 := by
  obtain ⟨p0, hqp0, hvalid0, hcoef⟩ := exists_case_iv_seed_exponent
    p hN hb hchi hbeta hcrit hvalid hthreshold
  have hp0 : 1 < p0 :=
    lt_of_le_of_lt (one_le_theorem13CriticalQStar p) hqp0
  have hdamp : ∀ t, 0 < t →
      (1 / p0) * deriv (fun τ => intervalDomainLpEnergy p0 u τ) t +
        intervalDomainLpEnergy p0 u t ≤
          criticalCaseIVDampingConstant p p0 := by
    intro t ht0
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t < T := by dsimp [T]; linarith
    exact (critical_case_iv_lp_energy_damping
      (hglobal.classical hT) hbeta hcrit hp0 hvalid0 hcoef).2 t ht0 htT
  have hearly : LpPowerBoundedBefore intervalDomainM p0 2 u :=
    critical_case_iv_lp_power_bounded_before hu₀
      (hglobal.classical (by norm_num)) htrace hbeta hcrit hp0 hvalid0 hcoef
  exact ⟨p0, hqp0, hvalid0,
    lp_power_bounded_global_of_linear_damping_and_initial_window
      hglobal hp0 hdamp hearly⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Critical alternative (iii) has a horizon-independent global supremum
bound at the corrected interval constant. -/
theorem boundedGlobal_critical_case_iii
    {p : CM2Params}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hN : p.N = 1) (hb : 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hchi : 0 < p.χ₀) (hbeta : 0 ≤ p.β)
    (hcrit : p.α = p.m + p.γ - 1)
    (hthreshold :
      positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
        p.χ₀ <
          ((positivePart ((p.N : ℝ) * p.α - 2) + 2 * p.m) * p.b) /
            (positivePart ((p.N : ℝ) * p.α - 2) *
              (p.ν + Psi_beta p.β * theorem13CriticalK p))) :
    IsPaper2Bounded intervalDomainM u := by
  obtain ⟨p0, hqp0, C0, hseed⟩ := exists_case_iii_seed_power_global
    hN hb hu₀ hglobal htrace hchi hbeta hcrit hthreshold
  let P : ℝ := criticalEndpointExponent p p0
  let Q : ℝ := P / p.m
  let epsCross : ℝ := 0
  let Kcross : ℝ := criticalCaseIIICoefficient p P
  have hp0pos : 0 < p0 := (theorem13CriticalQStar_pos p).trans hqp0
  have hp0P : p0 ≤ P := (criticalEndpointExponent_gt_seed p p0).le
  have hP : 1 < P := one_lt_two.trans (criticalEndpointExponent_gt_two p p0)
  have halpha2 : p.α < 2 * p0 := by
    have hqeq := theorem13CriticalQStar_eq_interval p hN
    have halphaHalf : p.α / 2 ≤ theorem13CriticalQStar p := by
      rw [hqeq]
      exact le_max_right _ _
    linarith
  have hepsGap : epsCross < P - 1 := by dsimp [epsCross]; linarith
  have hsP : 1 < (P + p.α) / p.γ := by
    rw [one_lt_div p.hγ, hcrit]
    linarith [p.hm]
  have hKcross : 0 ≤ Kcross := by
    dsimp [Kcross, criticalCaseIIICoefficient]
    have hden : 0 < P - 1 + p.m := by linarith [p.hm]
    exact mul_nonneg
      (div_nonneg (mul_nonneg hchi.le (sub_pos.mpr hP).le) hden.le)
      (add_nonneg p.hν.le
        (mul_nonneg (Psi_beta_nonneg hbeta)
          (theorem13CriticalProfile_pos p hsP).le))
  have hdamp : ∀ t, 0 < t →
      (1 / P) * deriv (fun τ => intervalDomainLpEnergy P u τ) t +
        intervalDomainLpEnergy P u t ≤
          criticalTargetDampingConstant p p0 P epsCross Kcross C0 := by
    intro t ht0
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t < T := by dsimp [T]; linarith
    have hsol := hglobal.classical hT
    have hcross := critical_case_iii_cross_bound
      hsol hchi hbeta hcrit hP
    exact (critical_target_lp_energy_damping_of_bound hsol hP hp0pos hp0P
      halpha2 (fun s hs0 _ => hseed s hs0) hepsGap hKcross (by
        intro s hs0 hsT
        simpa [epsCross, Kcross] using hcross s hs0 hsT)).2 t ht0 htT
  have hsol2 := hglobal.classical (show (0 : ℝ) < 2 by norm_num)
  have hcross2 := critical_case_iii_cross_bound hsol2 hchi hbeta hcrit hP
  have hearly : LpPowerBoundedBefore intervalDomainM P 2 u :=
    critical_target_lp_power_bounded_before_of_cross hu₀ hsol2 htrace hP
      hp0pos hp0P halpha2 ⟨C0, fun s hs0 _ => hseed s hs0⟩ hepsGap
      hKcross (by
        intro s hs0 hs2
        simpa [epsCross, Kcross] using hcross2 s hs0 hs2)
  obtain ⟨C, hpower⟩ :=
    lp_power_bounded_global_of_linear_damping_and_initial_window
      hglobal hP hdamp hearly
  have hmP : p.m < P := criticalEndpointExponent_gt_m p p0
  have hQ : 1 < Q := by
    dsimp [Q]
    exact (lt_div_iff₀ p.hm).2 (by simpa using hmP)
  have hmQ : p.m * Q = P := by
    dsimp [Q]
    field_simp [p.hm.ne']
  exact boundedGlobal_of_lp_restarted_affine_general hglobal hP hQ hmQ
    (criticalEndpointExponent_ge_gamma p p0) hpower
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Corrected critical alternative (iv) has a horizon-independent global
supremum bound. -/
theorem boundedGlobal_critical_case_iv_corrected
    {p : CM2Params}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hN : p.N = 1) (hb : 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hchi : 0 < p.χ₀) (hbeta : (1 / 2 : ℝ) ≤ p.β)
    (hcrit : p.α = 2 * p.m + p.γ - 2)
    (hvalid : 2 - 2 * p.m < theorem13CriticalQStar p)
    (hthreshold :
      positivePart ((p.N : ℝ) * p.α - 2) = 0 ∨
        p.χ₀ < Real.sqrt
          (8 * p.b /
            (positivePart ((p.N : ℝ) * p.α - 2) *
              Theta_beta (2 * p.β - 1) * theorem13CriticalK p))) :
    IsPaper2Bounded intervalDomainM u := by
  obtain ⟨p0, hqp0, hvalid0, C0, hseed⟩ :=
    exists_case_iv_seed_power_global hN hb hu₀ hglobal htrace hchi hbeta
      hcrit hvalid hthreshold
  let P : ℝ := criticalEndpointExponent p p0
  let Q : ℝ := P / p.m
  let epsCross : ℝ := (P - 1) / 2
  let Kcross : ℝ :=
    ((|p.χ₀| * (P - 1)) ^ 2 / (4 * epsCross) *
      Theta_beta (2 * p.β - 1) * theorem13CriticalProfile p P)
  have hp0pos : 0 < p0 := (theorem13CriticalQStar_pos p).trans hqp0
  have hp0P : p0 ≤ P := (criticalEndpointExponent_gt_seed p p0).le
  have hP : 1 < P := one_lt_two.trans (criticalEndpointExponent_gt_two p p0)
  have hvalidP : 2 - 2 * p.m < P :=
    hvalid0.trans (criticalEndpointExponent_gt_seed p p0)
  have halpha2 : p.α < 2 * p0 := by
    have hqeq := theorem13CriticalQStar_eq_interval p hN
    have halphaHalf : p.α / 2 ≤ theorem13CriticalQStar p := by
      rw [hqeq]
      exact le_max_right _ _
    linarith
  have heps : 0 < epsCross := by dsimp [epsCross]; linarith
  have hepsGap : epsCross < P - 1 := by dsimp [epsCross]; linarith
  have hsP : 1 < (P + p.α) / p.γ := by
    rw [one_lt_div p.hγ, hcrit]
    linarith
  have hbeta' : 0 ≤ 2 * p.β - 1 := by linarith
  have hKcross : 0 ≤ Kcross := by
    dsimp [Kcross]
    exact mul_nonneg
      (mul_nonneg (div_nonneg (sq_nonneg _)
        (mul_nonneg (by norm_num) heps.le)) (Theta_beta_nonneg hbeta'))
      (theorem13CriticalProfile_pos p hsP).le
  have hdamp : ∀ t, 0 < t →
      (1 / P) * deriv (fun τ => intervalDomainLpEnergy P u τ) t +
        intervalDomainLpEnergy P u t ≤
          criticalTargetDampingConstant p p0 P epsCross Kcross C0 := by
    intro t ht0
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t < T := by dsimp [T]; linarith
    have hsol := hglobal.classical hT
    have hcross := critical_case_iv_cross_bound
      hsol hbeta hcrit hP hvalidP heps
    exact (critical_target_lp_energy_damping_of_bound hsol hP hp0pos hp0P
      halpha2 (fun s hs0 _ => hseed s hs0) hepsGap hKcross (by
        intro s hs0 hsT
        simpa [Kcross, epsCross] using hcross s hs0 hsT)).2 t ht0 htT
  have hsol2 := hglobal.classical (show (0 : ℝ) < 2 by norm_num)
  have hcross2 := critical_case_iv_cross_bound
    hsol2 hbeta hcrit hP hvalidP heps
  have hearly : LpPowerBoundedBefore intervalDomainM P 2 u :=
    critical_target_lp_power_bounded_before_of_cross hu₀ hsol2 htrace hP
      hp0pos hp0P halpha2 ⟨C0, fun s hs0 _ => hseed s hs0⟩ hepsGap
      hKcross (by
        intro s hs0 hs2
        simpa [Kcross, epsCross] using hcross2 s hs0 hs2)
  obtain ⟨C, hpower⟩ :=
    lp_power_bounded_global_of_linear_damping_and_initial_window
      hglobal hP hdamp hearly
  have hmP : p.m < P := criticalEndpointExponent_gt_m p p0
  have hQ : 1 < Q := by
    dsimp [Q]
    exact (lt_div_iff₀ p.hm).2 (by simpa using hmP)
  have hmQ : p.m * Q = P := by
    dsimp [Q]
    field_simp [p.hm.ne']
  exact boundedGlobal_of_lp_restarted_affine_general hglobal hP hQ hmQ
    (criticalEndpointExponent_ge_gamma p p0) hpower
end Chemotaxis.Paper2.IntervalDomainTheorem13CriticalGlobalBoundedness
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.PDE (intervalNeumannResolverCoeff intervalNeumannResolverR)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration sourceCoeffQuadraticDecay_of_closedC2_neumann_slice)
open Chemotaxis.IntervalResolverSpatialC2 (resolverR_contDiffOn_Icc resolverR_summability)
open Chemotaxis.IntervalCosineSliceRegularity (intervalDomainCosineSlice_contDiffOn_Ioo intervalDomainCosineSlice_neumann_limit_left
  intervalDomainCosineSlice_neumann_limit_right)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Interior spatial C2 regularity of the elliptically coupled chemical
concentration attached to every positive-time faithful mild slice. -/
theorem conjugateMildM_coupledChemical_contDiffOn_two_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContDiffOn ℝ 2
      (intervalDomainLift (coupledChemicalConcentration p D.u t))
      (Set.Ioo (0 : ℝ) 1) := by
  change ContDiffOn ℝ 2
    (intervalDomainLift (intervalNeumannResolverR p (D.u t)))
    (Set.Ioo (0 : ℝ) 1)
  have hdecay := conjugateMildM_sourceCoeffQuadraticDecay
    D hu₀ hu₀_meas ht htT
  exact intervalDomainCosineSlice_contDiffOn_Ioo
    (resolverR_summability hdecay)
    (intervalDomainLift_resolverR_eq_cosineSeries_on_Icc p (D.u t))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Genuine one-sided homogeneous Neumann limits for the elliptically coupled
chemical concentration. -/
theorem conjugateMildM_coupledChemical_neumannLimits
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    Tendsto
        (deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
      Tendsto
        (deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
  change Tendsto
        (deriv (intervalDomainLift (intervalNeumannResolverR p (D.u t))))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
      Tendsto
        (deriv (intervalDomainLift (intervalNeumannResolverR p (D.u t))))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)
  have hdecay := conjugateMildM_sourceCoeffQuadraticDecay
    D hu₀ hu₀_meas ht htT
  have hagree :=
    intervalDomainLift_resolverR_eq_cosineSeries_on_Icc p (D.u t)
  exact ⟨intervalDomainCosineSlice_neumann_limit_left
      (resolverR_summability hdecay) hagree,
    intervalDomainCosineSlice_neumann_limit_right
      (resolverR_summability hdecay) hagree⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Closed spatial C2 regularity and the ordinary endpoint derivative package
for the elliptically coupled chemical concentration.  The genuine boundary
content is supplied separately by `conjugateMildM_coupledChemical_neumannLimits`;
the two ordinary endpoint values use the repository's zero-extension
convention. -/
theorem conjugateMildM_coupledChemical_closedC2_endpointDerivs
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContDiffOn ℝ 2
        (intervalDomainLift (coupledChemicalConcentration p D.u t))
        (Set.Icc (0 : ℝ) 1) ∧
      deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)) 0 = 0 ∧
      deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)) 1 = 0 := by
  change ContDiffOn ℝ 2
        (intervalDomainLift (intervalNeumannResolverR p (D.u t)))
        (Set.Icc (0 : ℝ) 1) ∧
      deriv (intervalDomainLift (intervalNeumannResolverR p (D.u t))) 0 = 0 ∧
      deriv (intervalDomainLift (intervalNeumannResolverR p (D.u t))) 1 = 0
  have hdecay := conjugateMildM_sourceCoeffQuadraticDecay
    D hu₀ hu₀_meas ht htT
  refine ⟨(resolverR_contDiffOn_Icc hdecay).congr
      (intervalDomainLift_resolverR_eq_cosineSeries_on_Icc p (D.u t)),
    Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eq_zero_at_zero _,
    Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eq_zero_at_one _⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The faithful mild solution and its elliptic resolver jointly discharge the
interior spatial-C2 field of `IntervalClassicalRegularityAtoms`. -/
theorem conjugateMildM_coupled_interiorC2
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1)) :
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) D.T →
      ContDiffOn ℝ 2 (intervalDomainLift (D.u t)) (Set.Ioo (0 : ℝ) 1) ∧
        ContDiffOn ℝ 2
          (intervalDomainLift (coupledChemicalConcentration p D.u t))
          (Set.Ioo (0 : ℝ) 1) := by
  intro t ht
  exact ⟨conjugateMildM_intervalDomainLift_contDiffOn_two_interior
      D hu₀ hu₀_meas ht.1 ht.2.le,
    conjugateMildM_coupledChemical_contDiffOn_two_interior
      D hu₀ hu₀_meas ht.1 ht.2.le⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The faithful mild solution and its elliptic resolver jointly discharge the
genuine one-sided Neumann-limit field of `IntervalClassicalRegularityAtoms`. -/
theorem conjugateMildM_coupled_neumannLimits
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1)) :
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) D.T →
      (Tendsto (deriv (intervalDomainLift (D.u t)))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (deriv (intervalDomainLift (D.u t)))
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) ∧
      (Tendsto
          (deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
        Tendsto
          (deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)))
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) := by
  intro t ht
  exact ⟨conjugateMildM_intervalDomainLift_neumannLimits
      D hu₀ hu₀_meas ht.1 ht.2.le,
    conjugateMildM_coupledChemical_neumannLimits
      D hu₀ hu₀_meas ht.1 ht.2.le⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The faithful mild solution and its elliptic resolver jointly discharge the
closed spatial-C2 field of `IntervalClassicalRegularityAtoms`. -/
theorem conjugateMildM_coupled_closedC2
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1)) :
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) D.T →
      (ContDiffOn ℝ 2 (intervalDomainLift (D.u t)) (Set.Icc (0 : ℝ) 1) ∧
          deriv (intervalDomainLift (D.u t)) 0 = 0 ∧
          deriv (intervalDomainLift (D.u t)) 1 = 0) ∧
        (ContDiffOn ℝ 2
            (intervalDomainLift (coupledChemicalConcentration p D.u t))
            (Set.Icc (0 : ℝ) 1) ∧
          deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)) 0 = 0 ∧
          deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)) 1 = 0) := by
  intro t ht
  exact ⟨conjugateMildM_intervalDomainLift_closedC2_endpointDerivs
      D hu₀ hu₀_meas ht.1 ht.2.le,
    conjugateMildM_coupledChemical_closedC2_endpointDerivs
      D hu₀ hu₀_meas ht.1 ht.2.le⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure intervalDomainConstExtend
  constExtend_continuous constExtend_eq_lift_on_Icc semigroupOperator_constExtend_eq_lift)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem constExtend_eq_apply_unitClip_from_766c08f4b5
    (f : intervalDomainPoint → ℝ) (y : ℝ) :
    intervalDomainConstExtend f y = f (unitClip y) := by
  unfold intervalDomainConstExtend unitClip
  by_cases h0 : y ≤ 0
  · simp only [dif_pos h0]
    congr 1
    apply Subtype.ext
    simp [min_eq_left (h0.trans zero_le_one), max_eq_left h0]
  · simp only [dif_neg h0]
    by_cases h1 : 1 ≤ y
    · simp only [dif_pos h1]
      congr 1
      apply Subtype.ext
      simp [min_eq_right h1]
    · simp only [dif_neg h1]
      congr 1
      apply Subtype.ext
      simp [min_eq_left (le_of_not_ge h1), max_eq_right (le_of_not_ge h0)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The actual lifted logistic source is jointly continuous on the faithful
strict-positive-time closed spatial slab. -/
theorem conjugateMildM_logisticLifted_jointContinuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    ContinuousOn
      (Function.uncurry (fun t : ℝ => logisticLifted p (D.u t)))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hu := conjugateMildM_jointValue_u D hu₀_bound hu₀_meas
  have hpoly : ContinuousOn
      (fun q : ℝ × ℝ =>
        intervalDomainLift (D.u q.1) q.2 *
          (p.a - p.b * intervalDomainLift (D.u q.1) q.2 ^ p.α))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hu.mul (continuousOn_const.sub
      (continuousOn_const.mul
        (hu.rpow_const (fun _ _ => Or.inr p.hα.le))))
  refine hpoly.congr ?_
  intro q hq
  have hx := (Set.mem_prod.mp hq).2
  simp [Function.uncurry, logisticLifted, intervalLogisticSource,
    intervalDomainLift, hx]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The cutoff constant-extension source is jointly measurable on all of
space-time. -/
theorem conjugateMildMLogisticConstCutoff_measurable
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    Measurable (Function.uncurry (conjugateMildMLogisticConstCutoff D)) := by
  have hsource : Measurable
      (fun q : ℝ × ℝ => logisticLifted p (D.u q.1) q.2) :=
    logisticLifted_joint_measurable_of_hasJoint D.hmeas
  have hclipMap : Continuous
      (fun q : ℝ × ℝ => (q.1, (unitClip q.2).1)) :=
    continuous_fst.prodMk
      (continuous_subtype_val.comp (unitClip_continuous.comp continuous_snd))
  have hcomp : Measurable
      (fun q : ℝ × ℝ => logisticLifted p (D.u q.1) (unitClip q.2).1) :=
    hsource.comp hclipMap.measurable
  have htime : MeasurableSet {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ D.T} :=
    (isOpen_Ioi.preimage continuous_fst).measurableSet.inter
      (isClosed_Iic.preimage continuous_fst).measurableSet
  have hite : Measurable
      (fun q : ℝ × ℝ =>
        if 0 < q.1 ∧ q.1 ≤ D.T then
          logisticLifted p (D.u q.1) (unitClip q.2).1 else 0) :=
    Measurable.ite htime hcomp measurable_const
  convert hite using 1
  funext q
  by_cases hwin : 0 < q.1 ∧ q.1 ≤ D.T
  · change
      (if 0 < q.1 ∧ q.1 ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u q.1)) q.2
       else 0) =
      (if 0 < q.1 ∧ q.1 ≤ D.T then
        logisticLifted p (D.u q.1) (unitClip q.2).1 else 0)
    rw [if_pos hwin, if_pos hwin, _root_.Chemotaxis.Paper2.constExtend_eq_apply_unitClip_from_766c08f4b5]
    simp [logisticLifted, intervalDomainLift]
  · change
      (if 0 < q.1 ∧ q.1 ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u q.1)) q.2
       else 0) =
      (if 0 < q.1 ∧ q.1 ≤ D.T then
        logisticLifted p (D.u q.1) (unitClip q.2).1 else 0)
    simp [hwin]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every spatial slice of the cutoff representative is globally continuous. -/
theorem conjugateMildMLogisticConstCutoff_continuous
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s, Continuous (conjugateMildMLogisticConstCutoff D s) := by
  intro s
  by_cases hwin : 0 < s ∧ s ≤ D.T
  · change Continuous (fun y =>
      if 0 < s ∧ s ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) y else 0)
    simp only [hwin]
    apply constExtend_continuous
    have hu : Continuous (D.u s) := D.hcont s hwin.1 hwin.2
    unfold intervalLogisticSource
    exact hu.mul (continuous_const.sub
      (continuous_const.mul (hu.rpow_const (fun _ => Or.inr p.hα.le))))
  · change Continuous (fun y =>
      if 0 < s ∧ s ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) y else 0)
    simpa only [hwin, if_false] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Global uniform bound for the cutoff representative. -/
theorem conjugateMildMLogisticConstCutoff_bound
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s y, |conjugateMildMLogisticConstCutoff D s y| ≤
      D.M * (p.a + p.b * D.M ^ p.α) := by
  intro s y
  by_cases hwin : 0 < s ∧ s ≤ D.T
  · change
      |if 0 < s ∧ s ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) y else 0| ≤ _
    rw [if_pos hwin, _root_.Chemotaxis.Paper2.constExtend_eq_apply_unitClip_from_766c08f4b5]
    have hbound := Chemotaxis.IntervalDomainExistence.intervalLogisticSource_lift_abs_bound
      p D.hM (fun z => D.hbound s hwin.1 hwin.2 z) (unitClip y).1
    simpa [logisticLifted, intervalDomainLift, (unitClip y).2] using hbound
  · change
      |if 0 < s ∧ s ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) y else 0| ≤ _
    rw [if_neg hwin, abs_zero]
    exact logisticCutoffSource_boundConst_nonneg (p := p) D.hM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Integrability of every cutoff representative slice against the physical
interval measure. -/
theorem conjugateMildMLogisticConstCutoff_integrable
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s, Integrable (conjugateMildMLogisticConstCutoff D s)
      (intervalMeasure 1) := by
  intro s
  exact (conjugateMildMLogisticConstCutoff_continuous D s).continuousOn.integrableOn_Icc
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Topology Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalConjugatePicard (ConjugateMildSolutionData)
open Chemotaxis.IntervalCoupledRegularityBootstrap
noncomputable section
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The `u`-side time-slice regularity encoded by a genuine closed-space
joint time derivative. -/
theorem ResolverTimeFromJointUTData.u_timeSlices
    {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    (X : intervalDomainPoint) :
    (∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (fun s : ℝ => u s X) t) ∧
    ContinuousOn
      (fun t : ℝ => deriv (fun s : ℝ => u s X) t)
      (Set.Ioo (0 : ℝ) T) := by
  have hfun :
      (fun s : ℝ => intervalDomainLift (u s) X.1) =
        (fun s : ℝ => u s X) := by
    funext s
    simp [intervalDomainLift]
  have hut_cont : ContinuousOn (fun t : ℝ => ut t X.1)
      (Set.Ioo (0 : ℝ) T) := by
    exact H.jointTimeDeriv.comp
      (continuousOn_id.prodMk continuousOn_const)
      (fun t ht => Set.mem_prod.mpr ⟨ht, X.2⟩)
  refine ⟨?_, hut_cont.congr ?_⟩
  · intro t ht
    have hderiv := H.hasTimeDeriv t ht X.1 X.2
    rw [hfun] at hderiv
    exact hderiv.differentiableAt
  · intro t ht
    have hderiv := H.hasTimeDeriv t ht X.1 X.2
    rw [hfun] at hderiv
    exact hderiv.deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The literal lifted `u_t` field is jointly continuous up to both spatial
endpoints. -/
theorem ResolverTimeFromJointUTData.u_timeDeriv_jointContinuousOn_closed
    {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv (fun s : ℝ => intervalDomainLift (u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  refine H.jointTimeDeriv.congr ?_
  intro q hq
  obtain ⟨ht, hx⟩ := Set.mem_prod.mp hq
  simpa [Function.uncurry] using
    (H.hasTimeDeriv q.1 ht q.2 hx).deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Interior restriction of the genuine lifted `u_t` continuity theorem. -/
theorem ResolverTimeFromJointUTData.u_timeDeriv_jointContinuousOn_interior
    {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv (fun s : ℝ => intervalDomainLift (u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) 1) :=
  H.u_timeDeriv_jointContinuousOn_closed.mono
    (Set.prod_mono_right Set.Ioo_subset_Icc_self)
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (constExtend_eq_lift_on_Icc intervalDomainConstExtend intervalDomainLift intervalDomainPoint
  intervalMeasure semigroupOperator_constExtend_eq_lift)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalConjugatePicard (ConjugateMildSolutionData)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Away from zero lag, the literal Hessian of a fixed full-semigroup slice
is jointly continuous in lag and closed physical space. -/
theorem intervalFullSemigroupOperator_secondDeriv_jointContinuousOn_Ioi_Icc
    {h : ℝ → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs h n| ≤ M) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator q.1 h z) y) q.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hspec :=
    Chemotaxis.IntervalSemigroupNeumann.unitIntervalCosineHeatSecondValue_continuousOn_Ioi_prod
      hM
  refine (hspec.mono (Set.prod_mono (fun _ hq ↦ hq) (fun _ _ ↦ Set.mem_univ _))).congr ?_
  intro q hq
  exact intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc
    hq.1 hh hM hq.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint positive-lag continuity of the literal Hessian of a lifted subtype
datum.  The zero-extension is never treated as continuous: the semigroup is
first replaced by the continuous clipped extension, which agrees with it on
the whole support of the interval measure. -/
theorem intervalFullSemigroupOperator_lift_secondDeriv_jointContinuousOn_Ioi_Icc
    {u₀ : intervalDomainPoint → ℝ} (hu₀ : Continuous u₀) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator q.1
          (intervalDomainLift u₀) z) y) q.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) := by
  let f : ℝ → ℝ := fun y ↦ u₀ (unitClip y)
  have hf : Continuous f := hu₀.comp unitClip_continuous
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  let C : ℝ := max B 0
  have hC : 0 ≤ C := le_max_right B 0
  have hf_bound : ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ C := by
    intro y hy
    have hyB := hB y hy
    rw [Real.norm_eq_abs] at hyB
    exact hyB.trans (le_max_left B 0)
  have hcoeff : ∀ n, |cosineCoeffs f n| ≤ 2 * C :=
    Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_abs_le_of_continuous_bounded
      hf.continuousOn hC hf_bound
  have hbase :=
    intervalFullSemigroupOperator_secondDeriv_jointContinuousOn_Ioi_Icc
      hf hcoeff
  have hlift_eq : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift u₀ y = f y := by
    intro y hy
    simp [f, intervalDomainLift, hy, unitClip_of_mem hy]
  have hsemigroup : ∀ r z,
      intervalFullSemigroupOperator r (intervalDomainLift u₀) z =
        intervalFullSemigroupOperator r f z := by
    intro r z
    exact intervalFullSemigroupOperator_congr_on_Icc hlift_eq z
  refine hbase.congr ?_
  intro q _hq
  have hspace :
      (fun z : ℝ ↦ intervalFullSemigroupOperator q.1
        (intervalDomainLift u₀) z) =
      (fun z : ℝ ↦ intervalFullSemigroupOperator q.1 f z) := by
    funext z
    exact hsemigroup q.1 z
  change deriv (fun y : ℝ ↦ deriv
      (fun z : ℝ ↦ intervalFullSemigroupOperator q.1
        (intervalDomainLift u₀) z) y) q.2 =
    deriv (fun y : ℝ ↦ deriv
      (fun z : ℝ ↦ intervalFullSemigroupOperator q.1 f z) y) q.2
  rw [hspace]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- An arbitrary positive full-semigroup step composed after a positive
conjugate step agrees with the summed conjugate step on a genuine
neighbourhood of every physical endpoint. -/
theorem intervalFullSemigroup_comp_conjugate_eventuallyEq_Icc_of_add
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (fun z ↦ intervalFullSemigroupOperator a
        (fun w ↦ intervalConjugateKernelOperator b Q w) z) =ᶠ[nhds x]
      (fun z ↦ intervalConjugateKernelOperator (a + b) Q z) := by
  let B : ℝ → ℝ := fun z ↦ intervalConjugateKernelOperator b Q z
  let F : ℝ → ℝ := fun z ↦ intervalFullSemigroupOperator a B z
  let J : ℝ → ℝ := fun z ↦ intervalConjugateKernelOperator (a + b) Q z
  have hEqOn : Set.EqOn F J (Set.Icc (0 : ℝ) 1) := by
    intro z hz
    dsimp [F, J, B]
    exact intervalFullSemigroupOperator_comp_conjugateKernel
      ha hb hQcont hQint hQbound hz
  have hEqOpen : Set.EqOn F J (Set.Ioo (-1 : ℝ) 2) := by
    intro z hz
    by_cases hz0 : z < 0
    · have hnz : -z ∈ Set.Icc (0 : ℝ) 1 := by
        constructor <;> linarith [hz.1, hz.2]
      calc
        F z = F (-z) := by
          dsimp [F]
          exact (Chemotaxis.intervalFullSemigroupOperator_even_zero a B z).symm
        _ = J (-z) := hEqOn hnz
        _ = J z := by
          dsimp [J]
          exact
            Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_even_zero
              (a + b) Q z
    · by_cases hz1 : z ≤ 1
      · exact hEqOn ⟨le_of_not_gt hz0, hz1⟩
      · have htwoz : 2 - z ∈ Set.Icc (0 : ℝ) 1 := by
          constructor <;> linarith [hz.1, hz.2]
        calc
          F z = F (2 - z) := by
            dsimp [F]
            exact (Chemotaxis.intervalFullSemigroupOperator_even_one a B z).symm
          _ = J (2 - z) := hEqOn htwoz
          _ = J z := by
            dsimp [J]
            exact
              Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_even_one
                (a + b) Q z
  have hxOpen : x ∈ Set.Ioo (-1 : ℝ) 2 := by
    constructor <;> linarith [hx.1, hx.2]
  filter_upwards [isOpen_Ioo.mem_nhds hxOpen] with z hz
  simpa [F, J, B] using hEqOpen hz
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Away from zero lag, the literal Hessian of a fixed conjugate-kernel
slice is jointly continuous in lag and closed physical space. -/
theorem intervalConjugateKernelOperator_secondDeriv_jointContinuousOn_Ioi_Icc
    {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator q.1 Q z) y) q.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) := by
  intro q hq
  rcases q with ⟨r, x⟩
  have hr : 0 < r := hq.1
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := hq.2
  let b : ℝ := r / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbr : b < r := by dsimp [b]; linarith
  let B : ℝ → ℝ := fun z ↦ intervalConjugateKernelOperator b Q z
  have hBdiff : Differentiable ℝ B := fun z ↦
    (Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_hasDerivAt
      hb hQint hQbound z).differentiableAt
  have hBcont : Continuous B := hBdiff.continuous
  obtain ⟨MB, hMB⟩ :=
    intervalConjugateKernelOperator_cosineCoeff_bounded hb hQcont
  let G : ℝ × ℝ → ℝ := fun w ↦
    unitIntervalCosineHeatSecondValue (w.1 - b) (cosineCoeffs B) w.2
  have hGAt : ContinuousAt G (r, x) := by
    have hspec :=
      Chemotaxis.IntervalSemigroupNeumann.unitIntervalCosineHeatSecondValue_continuousOn_Ioi_prod
        hMB
    have hmem : (r - b, x) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
      ⟨sub_pos.mpr hbr, Set.mem_univ x⟩
    have hspecAt := hspec.continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem)
    have hmap : ContinuousAt (fun w : ℝ × ℝ ↦ (w.1 - b, w.2)) (r, x) := by
      fun_prop
    have hcomp := ContinuousAt.comp (x := (r, x)) hspecAt hmap
    exact hcomp
  let S : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1
  have hagree : ∀ w ∈ S, b < w.1 →
      (fun w : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator w.1 Q z) y) w.2)
      w = G w := by
    intro w hw hbw
    have hlag : 0 < w.1 - b := sub_pos.mpr hbw
    have hev := intervalFullSemigroup_comp_conjugate_eventuallyEq_Icc_of_add
      hlag hb hQcont hQint hQbound hw.2
    calc
      deriv (fun y : ℝ ↦ deriv
          (fun z : ℝ ↦ intervalConjugateKernelOperator w.1 Q z) y) w.2 =
          deriv (fun y : ℝ ↦ deriv
            (fun z : ℝ ↦ intervalFullSemigroupOperator (w.1 - b) B z) y) w.2 := by
        have heqLag : w.1 - b + b = w.1 := by ring
        simpa [B, heqLag] using hev.deriv.deriv_eq.symm
      _ = G w := intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc
        hlag hBcont hMB hw.2
  have hb_event : ∀ᶠ w in nhds (r, x), b < w.1 := by
    filter_upwards [prod_mem_nhds (Ioi_mem_nhds hbr) univ_mem] with w hw
    exact hw.1
  have heq :
      (fun w : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator w.1 Q z) y) w.2)
        =ᶠ[nhdsWithin (r, x) S] G := by
    filter_upwards [self_mem_nhdsWithin,
      hb_event.filter_mono nhdsWithin_le_nhds] with w hwS hbw
    exact hagree w hwS hbw
  exact (hGAt.continuousWithinAt.congr_of_eventuallyEq heq
    (hagree (r, x) hq hbr))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A conjugate-kernel Hessian history cut off strictly before the target
time is jointly continuous in target time and interior space. -/
theorem intervalConjugateDuhamel_fixedHistory_secondDeriv_continuousWithinAt_joint
    {a t x CQ : ℝ} (ha0 : 0 ≤ a) (hat : a < t)
    {Q : ℝ → ℝ → ℝ}
    (hQ_meas : Measurable (Function.uncurry Q))
    (hQ_cont : ∀ s, Continuous (Q s))
    (hQ_int : ∀ s, Integrable (Q s) (intervalMeasure 1))
    (hQ_bound : ∀ s y, |Q s y| ≤ CQ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousWithinAt
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..a, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator (q.1 - s) (Q s) z) y) q.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1)
      (t, x) := by
  let d : ℝ := (t - a) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let c : ℝ := a + d
  have hct : c < t := by dsimp [c, d]; linarith
  let B : ℝ :=
    (5 * Real.sqrt 2 / 2) * (d / 2) ^ (-(1 : ℝ)) *
      (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
        (d / 2) ^ (-(1 / 2) : ℝ) * CQ)
  let S : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1
  have hnear0 : Set.Ioi c ×ˢ Set.univ ∈ nhds (t, x) :=
    prod_mem_nhds (Ioi_mem_nhds hct) univ_mem
  have hnear : Set.Ioi c ×ˢ Set.univ ∈ nhdsWithin (t, x) S :=
    Filter.mem_inf_of_left hnear0
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (s := S)
    (bound := fun _ : ℝ ↦ B) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hnear, self_mem_nhdsWithin] with q hq hqS
    have hqc : c < q.1 := hq.1
    have hqa : a < q.1 := by
      dsimp [c] at hqc
      linarith [hd]
    have hq0 : 0 < q.1 := lt_of_le_of_lt ha0 hqa
    have hsecond : ∀ s ∈ Set.Ioo (0 : ℝ) q.1,
        DifferentiableAt ℝ
          (fun z ↦ deriv
            (fun w ↦ intervalConjugateKernelOperator (q.1 - s) (Q s) w) z) q.2 := by
      intro s hs
      exact intervalConjugateKernelOperator_hasDerivAt_deriv_of_split_Icc
        (sub_pos.mpr hs.2) (hQ_cont s) (hQ_int s) (hQ_bound s) hqS.2
    have hm :=
      intervalConjugateKernelOperator_s_dependent_secondDeriv_aestronglyMeasurable_x
        hq0 hQ_meas hQ_int hQ_bound hsecond
    have hsub : Set.uIoc (0 : ℝ) a ⊆ Set.uIoc (0 : ℝ) q.1 := by
      rw [Set.uIoc_of_le ha0, Set.uIoc_of_le hq0.le]
      exact Set.Ioc_subset_Ioc le_rfl hqa.le
    exact hm.mono_measure (Measure.restrict_mono hsub le_rfl)
  · filter_upwards [hnear, self_mem_nhdsWithin] with q hq hqS
    filter_upwards with s hs
    rw [Set.uIoc_of_le ha0] at hs
    have hqc : c < q.1 := hq.1
    dsimp [c] at hqc
    have hlag : 0 < q.1 - s := by linarith [hd, hs.2, hqc]
    have hdlag : d ≤ q.1 - s := by linarith [hs.2, hqc]
    have hraw := intervalConjugateKernelOperator_timeDeriv_abs_le_of_lower
      hd hdlag (hQ_cont s) (hQ_int s) (hQ_bound s)
        hqS.2
    rw [(intervalConjugateKernelOperator_hasDerivAt_time_secondDeriv_Icc
      hlag (hQ_cont s) (hQ_int s) (hQ_bound s)
        hqS.2).deriv] at hraw
    simpa [B, Real.norm_eq_abs] using hraw
  · filter_upwards with s hs
    rw [Set.uIoc_of_le ha0] at hs
    have hlag : 0 < t - s := by linarith [hs.2, hat]
    have hbase :=
      intervalConjugateKernelOperator_secondDeriv_jointContinuousOn_Ioi_Icc
        (hQ_cont s) (hQ_int s) (hQ_bound s)
    let L : Set (ℝ × ℝ) := Set.Ioi s ×ˢ Set.Icc (0 : ℝ) 1
    have hcomp : ContinuousOn
        (fun q : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
          (fun z : ℝ ↦ intervalConjugateKernelOperator (q.1 - s) (Q s) z) y) q.2)
        L := by
      apply hbase.comp
        (by fun_prop : Continuous (fun q : ℝ × ℝ ↦ (q.1 - s, q.2))).continuousOn
      intro q hq
      have hmapmem : (q.1 - s, q.2) ∈
          Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1 := by
        change 0 < q.1 - s ∧ q.2 ∈ Set.Icc (0 : ℝ) 1
        exact ⟨sub_pos.mpr hq.1, hq.2⟩
      exact hmapmem
    have hst : s < t := hs.2.trans_lt hat
    have hmemL : (t, x) ∈ L := by
      change s < t ∧ x ∈ Set.Icc (0 : ℝ) 1
      exact ⟨hst, hx⟩
    have hopen : Set.Ioi s ×ˢ Set.univ ∈ nhds (t, x) :=
      prod_mem_nhds (Ioi_mem_nhds hst) univ_mem
    have hlocal : L ∈ nhdsWithin (t, x) S := by
      have hinter := Filter.inter_mem (Filter.mem_inf_of_left hopen)
        (self_mem_nhdsWithin (a := (t, x)) (s := S))
      refine Filter.mem_of_superset hinter ?_
      intro q hq
      exact ⟨hq.1.1, hq.2.2⟩
    exact (hcomp.continuousWithinAt hmemL).mono_of_mem_nhdsWithin hlocal
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainChemotaxisDivM intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted)
open Chemotaxis.IntervalResolverWeakBounds (intervalNeumannResolverGradHolderWeight
  intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
  resolverGradReal_holder_Icc_of_bounded_smallTheta)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the whole physical closed interval, the ordinary derivative of the
actual coupled resolver value agrees with the weak resolver-gradient series.
The interior is the weak continuous-source derivative bridge; at the two
endpoints both sides are zero. -/
theorem conjugateMildM_coupledChemical_deriv_eq_resolverGradReal_Icc
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)) x =
      resolverGradReal p (D.u t) x := by
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · subst x
    rw [(conjugateMildM_coupledChemical_closedC2_endpointDerivs
      D hu₀_bound hu₀_meas ht htT).2.1, resolverGradReal_zero]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · subst x
      rw [(conjugateMildM_coupledChemical_closedC2_endpointDerivs
        D hu₀_bound hu₀_meas ht htT).2.2, resolverGradReal_one]
    · have hUcont : ContinuousOn (intervalDomainLift (D.u t))
          (Set.Icc (0 : ℝ) 1) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : Set.domRestrict (Set.Icc (0 : ℝ) 1)
            (intervalDomainLift (D.u t)) = D.u t := by
          ext ⟨z, hz⟩
          simp [Set.domRestrict, intervalDomainLift, hz]
        rw [heq]
        exact D.hcont t ht htT
      have hraw :=
        intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
          p hUcont ⟨hx0, hx1⟩
      simpa [coupledChemicalConcentration] using hraw.deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- At every positive-time interior point, the representative is exactly the
ordinary derivative of the actual weak chemotaxis flux. -/
theorem deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (chemFluxMLifted p (D.u t)) x =
      conjugateMildMChemDivJointRep p D.u t x := by
  have hcomponents := conjugateMildM_chemFlux_deriv_eq_components
    D hu₀_bound hu₀_meas ht htT hx
  dsimp only at hcomponents
  rw [hcomponents,
    conjugateMildM_resolverGrad_deriv_eq_physical D ht htT hx]
  have hvx := conjugateMildM_coupledChemical_deriv_eq_resolverGradReal_Icc
    D hu₀_bound hu₀_meas ht htT (Set.Ioo_subset_Icc_self hx)
  rw [← hvx]
  simp only [conjugateMildMChemDivJointRep, coupledChemicalConcentration]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The literal physical divergence source agrees on the open spatial
interval with the jointly continuous representative. -/
theorem intervalDomainMChemotaxisDiv_eq_conjugateMildMChemDivJointRep_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainChemotaxisDivM p (D.u t)
        (coupledChemicalConcentration p D.u t)
        ⟨x, Set.Ioo_subset_Icc_self hx⟩ =
      conjugateMildMChemDivJointRep p D.u t x := by
  have heq :
      (fun y : ℝ => intervalDomainLift (D.u t) y ^ p.m *
          deriv (intervalDomainLift
            (coupledChemicalConcentration p D.u t)) y /
          (1 + intervalDomainLift
            (coupledChemicalConcentration p D.u t) y) ^ p.β)
        =ᶠ[𝓝 x] chemFluxMLifted p (D.u t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [conjugateMildM_coupledChemical_deriv_eq_resolverGradReal_Icc
      D hu₀_bound hu₀_meas ht htT (Set.Ioo_subset_Icc_self hy)]
    rfl
  unfold intervalDomainChemotaxisDivM
  rw [heq.deriv_eq]
  exact deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
    D hu₀_bound hu₀_meas ht htT hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On every positive-time late strip, the representative has exactly the
interior spatial Holder control consumed by the generic Duhamel theorem.  No
uniform bound as the lower cutoff tends to zero is asserted. -/
theorem conjugateMildMChemDivJointRep_positiveTime_holder_uniform
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ eta H : ℝ, 0 < eta ∧ eta < 1 ∧ 0 ≤ H ∧
      ∀ t, τ ≤ t → t ≤ D.T →
        ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
          |conjugateMildMChemDivJointRep p D.u t x -
            conjugateMildMChemDivJointRep p D.u t y| ≤
              H * |x - y| ^ eta := by
  obtain ⟨eta, H, heta0, heta1, hH, hholder⟩ :=
    conjugateMildM_chemFlux_deriv_positiveTime_holder_uniform
      D hu₀_bound hu₀_meas hτ
  refine ⟨eta, H, heta0, heta1, hH, ?_⟩
  intro t hτt htT x hx y hy
  have ht : 0 < t := hτ.trans_le hτt
  rw [← deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
      D hu₀_bound hu₀_meas ht htT hx,
    ← deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
      D hu₀_bound hu₀_meas ht htT hy]
  exact hholder t hτt htT x hx y hy
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainM intervalDomainChemotaxisDivM intervalDomainLaplacian intervalDomainLift
  intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM chemFluxMLifted)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration)
open Chemotaxis.IntervalNeumannFullKernel (intervalNeumannFullKernel intervalFullSemigroupOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Direct target-time differentiation of all three faithful mild-equation
legs at a positive interior time and spatial point. -/
theorem conjugateMildM_intervalDomainLift_hasDerivAt_time_expanded
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t < D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun tau : ℝ => intervalDomainLift (D.u tau) x)
      (deriv (fun y : ℝ => deriv
          (fun z : ℝ =>
            intervalFullSemigroupOperator t (intervalDomainLift u₀) z) y) x
        + (-p.χ₀) *
          ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
              (fun z : ℝ => intervalConjugateKernelOperator (t - s)
                (chemFluxMLifted p (D.u s)) z) y) x)
            + deriv (chemFluxMLifted p (D.u t)) x)
        + ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
              (fun z : ℝ => intervalFullSemigroupOperator (t - s)
                (logisticLifted p (D.u s)) z) y) x)
            + logisticLifted p (D.u t) x))
      t := by
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  have hinit :=
    intervalFullSemigroupOperator_lift_hasDerivAt_time_secondDeriv_Icc
      hu₀_cont ht hxIcc
  have hchem := conjugateMildM_chemDuhamel_hasDerivAt_time
    D hu₀_bound hu₀_meas ht htT hx
  have hlog := conjugateMildM_logisticDuhamel_hasDerivAt_time
    D hu₀_bound hu₀_meas ht htT hxIcc
  let rhs : ℝ → ℝ := fun tau =>
    intervalFullSemigroupOperator tau (intervalDomainLift u₀) x
      + (-p.χ₀) * (∫ s in (0 : ℝ)..tau,
          intervalConjugateKernelOperator (tau - s)
            (chemFluxMLifted p (D.u s)) x)
      + ∫ s in (0 : ℝ)..tau,
          intervalFullSemigroupOperator (tau - s)
            (logisticLifted p (D.u s)) x
  have hrhs : HasDerivAt rhs
      (deriv (fun y : ℝ => deriv
          (fun z : ℝ =>
            intervalFullSemigroupOperator t (intervalDomainLift u₀) z) y) x
        + (-p.χ₀) *
          ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
              (fun z : ℝ => intervalConjugateKernelOperator (t - s)
                (chemFluxMLifted p (D.u s)) z) y) x)
            + deriv (chemFluxMLifted p (D.u t)) x)
        + ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
              (fun z : ℝ => intervalFullSemigroupOperator (t - s)
                (logisticLifted p (D.u s)) z) y) x)
            + logisticLifted p (D.u t) x)) t := by
    dsimp [rhs]
    exact (hinit.add (hchem.const_mul (-p.χ₀))).add hlog
  have hev :
      (fun tau : ℝ => intervalDomainLift (D.u tau) x) =ᶠ[nhds t] rhs := by
    filter_upwards [Ioo_mem_nhds ht htT] with tau htau
    have hm := D.hmild tau htau.1 htau.2.le ⟨x, hxIcc⟩
    simpa [rhs, intervalDomainLift, hxIcc, intervalConjugateDuhamelMapM] using hm
  exact hev.hasDerivAt_iff.mpr hrhs
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful mild solution satisfies the literal parabolic `u` equation
at every positive interior space-time point. -/
theorem conjugateMildM_intervalDomainLift_hasDerivAt_time_pde
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t < D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun tau : ℝ => intervalDomainLift (D.u tau) x)
      (intervalDomainLaplacian (D.u t)
          ⟨x, Set.Ioo_subset_Icc_self hx⟩
        - p.χ₀ * intervalDomainChemotaxisDivM p (D.u t)
          (coupledChemicalConcentration p D.u t)
          ⟨x, Set.Ioo_subset_Icc_self hx⟩
        + D.u t ⟨x, Set.Ioo_subset_Icc_self hx⟩ *
          (p.a - p.b * (D.u t ⟨x, Set.Ioo_subset_Icc_self hx⟩) ^ p.α))
      t := by
  have htime := conjugateMildM_intervalDomainLift_hasDerivAt_time_expanded
    D hu₀_cont hu₀_bound hu₀_meas ht htT hx
  let I₂ : ℝ := deriv (fun y : ℝ => deriv
    (fun z : ℝ => intervalFullSemigroupOperator t
      (intervalDomainLift u₀) z) y) x
  let Iker : ℝ := ∫ z, deriv (fun y : ℝ => deriv
    (fun w : ℝ => intervalNeumannFullKernel t w z) y) x *
      intervalDomainLift u₀ z ∂(intervalMeasure 1)
  let C₂ : ℝ := ∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
    (fun z : ℝ => intervalConjugateKernelOperator (t - s)
      (chemFluxMLifted p (D.u s)) z) y) x
  let R₂ : ℝ := ∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
    (fun z : ℝ => intervalFullSemigroupOperator (t - s)
      (logisticLifted p (D.u s)) z) y) x
  let Qx : ℝ := deriv (chemFluxMLifted p (D.u t)) x
  let Lx : ℝ := logisticLifted p (D.u t) x
  let U₂ : ℝ := deriv
    (fun y : ℝ => deriv (intervalDomainLift (D.u t)) y) x
  change HasDerivAt _ (I₂ + (-p.χ₀) * (C₂ + Qx) + (R₂ + Lx)) t at htime
  have hinit₂ :=
    Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_deriv_fst
      ht hu₀_meas hu₀_bound x
  have hI₂ : I₂ = Iker := by
    simpa [I₂, Iker] using hinit₂.deriv
  have hspace := conjugateMildM_intervalDomainLift_deriv_hasDerivAt_interior
    D hu₀_bound hu₀_meas ht htT.le hx
  have hU₂ : U₂ = Iker + (-p.χ₀) * C₂ + R₂ := by
    simpa [U₂, Iker, C₂, R₂] using hspace.deriv
  have hQx : Qx = intervalDomainChemotaxisDivM p (D.u t)
      (coupledChemicalConcentration p D.u t)
      ⟨x, Set.Ioo_subset_Icc_self hx⟩ := by
    dsimp [Qx]
    calc
      deriv (chemFluxMLifted p (D.u t)) x =
          conjugateMildMChemDivJointRep p D.u t x :=
        deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
          D hu₀_bound hu₀_meas ht htT.le hx
      _ = intervalDomainChemotaxisDivM p (D.u t)
          (coupledChemicalConcentration p D.u t)
          ⟨x, Set.Ioo_subset_Icc_self hx⟩ :=
        (intervalDomainMChemotaxisDiv_eq_conjugateMildMChemDivJointRep_interior
          D hu₀_bound hu₀_meas ht htT.le hx).symm
  have hLx : Lx = D.u t ⟨x, Set.Ioo_subset_Icc_self hx⟩ *
      (p.a - p.b * (D.u t ⟨x, Set.Ioo_subset_Icc_self hx⟩) ^ p.α) := by
    simp [Lx, logisticLifted, intervalLogisticSource,
      intervalDomainLift, Set.Ioo_subset_Icc_self hx]
  have hUlap : U₂ = intervalDomainLaplacian (D.u t)
      ⟨x, Set.Ioo_subset_Icc_self hx⟩ := by
    rfl
  have hcoef :
      I₂ + (-p.χ₀) * (C₂ + Qx) + (R₂ + Lx) =
        intervalDomainLaplacian (D.u t)
            ⟨x, Set.Ioo_subset_Icc_self hx⟩
          - p.χ₀ * intervalDomainChemotaxisDivM p (D.u t)
            (coupledChemicalConcentration p D.u t)
            ⟨x, Set.Ioo_subset_Icc_self hx⟩
          + D.u t ⟨x, Set.Ioo_subset_Icc_self hx⟩ *
            (p.a - p.b *
              (D.u t ⟨x, Set.Ioo_subset_Icc_self hx⟩) ^ p.α) := by
    rw [hI₂]
    calc
      Iker + (-p.χ₀) * (C₂ + Qx) + (R₂ + Lx) =
          (Iker + (-p.χ₀) * C₂ + R₂) +
            (-p.χ₀) * Qx + Lx := by ring
      _ = U₂ + (-p.χ₀) * Qx + Lx := by rw [← hU₂]
      _ = _ := by rw [hUlap, hQx, hLx]; ring
  exact htime.congr_deriv hcoef
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise derivative form of the literal `u` equation on the subtype
domain. -/
theorem conjugateMildM_timeDeriv_eq_pde_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t < D.T)
    {X : intervalDomainPoint} (hX : X.1 ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun tau : ℝ => D.u tau X) t =
      intervalDomainLaplacian (D.u t) X
        - p.χ₀ * intervalDomainChemotaxisDivM p (D.u t)
          (coupledChemicalConcentration p D.u t) X
        + D.u t X * (p.a - p.b * (D.u t X) ^ p.α) := by
  have hmain := conjugateMildM_intervalDomainLift_hasDerivAt_time_pde
    D hu₀_cont hu₀_bound hu₀_meas ht htT hX
  have hfun : (fun tau : ℝ => D.u tau X) =
      fun tau : ℝ => intervalDomainLift (D.u tau) X.1 := by
    funext tau
    simp [intervalDomainLift]
  rw [hfun]
  simpa using hmain.deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- `BoundedDomainData.timeDeriv` form consumed by the classical-solution
assembly. -/
theorem conjugateMildM_intervalDomainM_pde_u
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t < D.T)
    {X : intervalDomainPoint} (hX : X ∈ intervalDomainM.inside) :
    intervalDomainM.timeDeriv D.u t X =
      intervalDomainM.laplacian (D.u t) X
        - p.χ₀ * intervalDomainM.chemotaxisDiv p (D.u t)
          (coupledChemicalConcentration p D.u t) X
        + D.u t X * (p.a - p.b * (D.u t X) ^ p.α) := by
  change deriv (fun tau : ℝ => D.u tau X) t = _
  exact conjugateMildM_timeDeriv_eq_pde_interior
    D hu₀_cont hu₀_bound hu₀_meas ht htT hX
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM chemFluxMLifted)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Direct target-time differentiation of all three faithful mild-equation
legs at every point of the closed physical interval. -/
theorem conjugateMildM_intervalDomainLift_hasDerivAt_time_Icc
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t < D.T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun tau : ℝ ↦ intervalDomainLift (D.u tau) x)
      (conjugateMildMTimeDerivJointRep D t x) t := by
  have hinit :=
    intervalFullSemigroupOperator_lift_hasDerivAt_time_secondDeriv_Icc
      hu₀_cont ht hx
  have hchem := conjugateMildM_chemDuhamel_hasDerivAt_time_Icc
    D hu₀_bound hu₀_meas ht htT hx
  have hlog := conjugateMildM_logisticDuhamel_hasDerivAt_time
    D hu₀_bound hu₀_meas ht htT hx
  let rhs : ℝ → ℝ := fun tau ↦
    intervalFullSemigroupOperator tau (intervalDomainLift u₀) x
      + (-p.χ₀) * (∫ s in (0 : ℝ)..tau,
          intervalConjugateKernelOperator (tau - s)
            (chemFluxMLifted p (D.u s)) x)
      + ∫ s in (0 : ℝ)..tau,
          intervalFullSemigroupOperator (tau - s)
            (logisticLifted p (D.u s)) x
  have hrhs : HasDerivAt rhs (conjugateMildMTimeDerivJointRep D t x) t := by
    dsimp [rhs, conjugateMildMTimeDerivJointRep]
    exact (hinit.add (hchem.const_mul (-p.χ₀))).add hlog
  have hev :
      (fun tau : ℝ ↦ intervalDomainLift (D.u tau) x) =ᶠ[nhds t] rhs := by
    filter_upwards [Ioo_mem_nhds ht htT] with tau htau
    have hm := D.hmild tau htau.1 htau.2.le ⟨x, hx⟩
    simpa [rhs, intervalDomainLift, hx, intervalConjugateDuhamelMapM] using hm
  exact hev.hasDerivAt_iff.mpr hrhs
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (constExtend_eq_lift_on_Icc intervalDomainConstExtend intervalDomainLift intervalDomainPoint
  intervalMeasure semigroupOperator_constExtend_eq_lift)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_continuous_of_pos_slice)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 def jointChemFluxBoundConst_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) : ℝ :=
  D.M ^ p.m * (Real.sqrt (∑' k : ℕ,
    (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
      (2 * (p.ν * D.M ^ p.γ)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemFluxBoundConst_nonneg_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    0 ≤ _root_.Chemotaxis.Paper2.jointChemFluxBoundConst_from_bdcf17761b D := by
  unfold _root_.Chemotaxis.Paper2.jointChemFluxBoundConst_from_bdcf17761b
  exact mul_nonneg (Real.rpow_nonneg D.hM.le _)
    (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg D.hM.le _))))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemFluxWindowCutoff_measurable_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    Measurable (Function.uncurry (_root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b D)) := by
  have hbase := chemFluxMLifted_uncurry_measurable
    (p := p) (u := D.u) D.hmeas
  unfold _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b
  refine Measurable.ite ?_ hbase measurable_const
  exact ((isOpen_Ioi.preimage continuous_fst).measurableSet).inter
    ((isClosed_Iic.preimage continuous_fst).measurableSet)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemFluxWindowCutoff_bound_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s y, |_root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b D s y| ≤ _root_.Chemotaxis.Paper2.jointChemFluxBoundConst_from_bdcf17761b D := by
  intro s y
  unfold _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b
  split_ifs with hs
  · exact chemFluxMLifted_abs_le_of_pos_slice p D.hc D.floor_le_bound
      (D.hbound s hs.1 hs.2) (D.hfloor s hs.1 hs.2)
        (D.hcont s hs.1 hs.2) y
  · simpa using _root_.Chemotaxis.Paper2.jointChemFluxBoundConst_nonneg_from_bdcf17761b D
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemFluxWindowCutoff_continuous_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s, Continuous (_root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b D s) := by
  intro s
  unfold _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b
  split_ifs with hs
  · exact chemFluxMLifted_continuous_of_pos_slice p D.hc D.floor_le_bound
      (D.hbound s hs.1 hs.2) (D.hfloor s hs.1 hs.2)
        (D.hcont s hs.1 hs.2)
  · exact continuous_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemFluxWindowCutoff_integrable_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s, Integrable (_root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b D s) (intervalMeasure 1) := by
  intro s
  simp only [intervalMeasure, Chemotaxis.IntervalDomain.intervalSet]
  exact (_root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_continuous_from_bdcf17761b D s).continuousOn.integrableOn_Icc
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointConstExtend_eq_apply_unitClip_from_bdcf17761b
    (f : intervalDomainPoint → ℝ) (y : ℝ) :
    intervalDomainConstExtend f y = f (unitClip y) := by
  unfold intervalDomainConstExtend unitClip
  by_cases h0 : y ≤ 0
  · simp only [dif_pos h0]
    congr 1
    apply Subtype.ext
    simp [min_eq_left (h0.trans zero_le_one), max_eq_left h0]
  · simp only [dif_neg h0]
    by_cases h1 : 1 ≤ y
    · simp only [dif_pos h1]
      congr 1
      apply Subtype.ext
      simp [min_eq_right h1]
    · simp only [dif_neg h1]
      congr 1
      apply Subtype.ext
      simp [min_eq_left (le_of_not_ge h1), max_eq_right (le_of_not_ge h0)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemDivLateConstCutoff_measurable_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 ≤ a) :
    Measurable (Function.uncurry (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a)) := by
  let A : Set (ℝ × ℝ) := {q | a < q.1 ∧ q.1 < D.T}
  let R : ℝ × ℝ → ℝ := fun q =>
    conjugateMildMChemDivJointRep p D.u q.1 (unitClip q.2).1
  have hmap : Continuous
      (fun q : ℝ × ℝ => (q.1, (unitClip q.2).1)) :=
    continuous_fst.prodMk
      (continuous_subtype_val.comp (unitClip_continuous.comp continuous_snd))
  have hR : ContinuousOn R A := by
    apply (conjugateMildMChemDivJointRep_jointContinuousOn
      D hu₀_bound hu₀_meas).comp hmap.continuousOn
    intro q hq
    exact Set.mem_prod.mpr
      ⟨⟨ha.trans_lt hq.1, hq.2⟩, (unitClip q.2).2⟩
  have hA : MeasurableSet A :=
    ((isOpen_Ioi.preimage continuous_fst).measurableSet).inter
      ((isOpen_Iio.preimage continuous_fst).measurableSet)
  have hpiece : Function.uncurry (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a) =
      A.piecewise R (fun _ => 0) := by
    funext q
    by_cases hq : q ∈ A
    · rw [Set.piecewise_eq_of_mem _ _ _ hq]
      have hq' : a < q.1 ∧ q.1 < D.T := by simpa [A] using hq
      change (if a < q.1 ∧ q.1 < D.T then
          intervalDomainConstExtend
            (fun x : intervalDomainPoint =>
              conjugateMildMChemDivJointRep p D.u q.1 x.1) q.2 else 0) = _
      rw [if_pos hq', _root_.Chemotaxis.Paper2.jointConstExtend_eq_apply_unitClip_from_bdcf17761b]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hq]
      have hq' : ¬ (a < q.1 ∧ q.1 < D.T) := by simpa [A] using hq
      change (if a < q.1 ∧ q.1 < D.T then
          intervalDomainConstExtend
            (fun x : intervalDomainPoint =>
              conjugateMildMChemDivJointRep p D.u q.1 x.1) q.2 else 0) = 0
      rw [if_neg hq']
  rw [hpiece]
  exact ContinuousOn.measurable_piecewise hR continuousOn_const hA
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemDivLateConstCutoff_continuous_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 ≤ a) :
    ∀ s, Continuous (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s) := by
  intro s
  by_cases hs : a < s ∧ s < D.T
  · rw [show _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s =
        intervalDomainConstExtend
          (fun x : intervalDomainPoint =>
            conjugateMildMChemDivJointRep p D.u s x.1) by
      funext y
      simp [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, hs]]
    apply Chemotaxis.IntervalDomain.constExtend_continuous
    have hslice : ContinuousOn
        (fun x : intervalDomainPoint =>
          conjugateMildMChemDivJointRep p D.u s x.1) Set.univ := by
      apply (conjugateMildMChemDivJointRep_jointContinuousOn
        D hu₀_bound hu₀_meas).comp
        (continuous_const.prodMk continuous_subtype_val).continuousOn
      intro x _hx
      exact Set.mem_prod.mpr ⟨⟨ha.trans_lt hs.1, hs.2⟩, x.2⟩
    simpa only [continuousOn_univ] using hslice
  · rw [show _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s = fun _ : ℝ => 0 by
      funext y
      simp [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, hs]]
    exact continuous_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemDivLateConstCutoff_integrable_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 ≤ a) :
    ∀ s, Integrable (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s) (intervalMeasure 1) := by
  intro s
  simp only [intervalMeasure, Chemotaxis.IntervalDomain.intervalSet]
  exact (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_continuous_from_bdcf17761b
    D hu₀_bound hu₀_meas ha s).continuousOn.integrableOn_Icc
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemDivLateConstCutoff_bounded_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s y, |_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s y| ≤ C := by
  obtain ⟨C, hC, hraw⟩ :=
    conjugateMildM_chemFlux_deriv_positiveTime_uniformBound
      D hu₀_bound hu₀_meas ha
  refine ⟨C, hC, ?_⟩
  intro s y
  by_cases hs : a < s ∧ s < D.T
  · rw [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, if_pos hs,
      _root_.Chemotaxis.Paper2.jointConstExtend_eq_apply_unitClip_from_bdcf17761b]
    let R : ℝ → ℝ := conjugateMildMChemDivJointRep p D.u s
    have hRcont : ContinuousOn R (Set.Icc (0 : ℝ) 1) := by
      apply (conjugateMildMChemDivJointRep_jointContinuousOn
        D hu₀_bound hu₀_meas).comp
        (continuous_const.prodMk continuous_id).continuousOn
      intro z hz
      exact Set.mem_prod.mpr ⟨⟨ha.trans hs.1, hs.2⟩, hz⟩
    have hRIoo : ∀ z ∈ Set.Ioo (0 : ℝ) 1, |R z| ≤ C := by
      intro z hz
      rw [show R z = deriv (chemFluxMLifted p (D.u s)) z by
        symm
        exact deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
          D hu₀_bound hu₀_meas (ha.trans hs.1) hs.2.le hz]
      exact hraw s hs.1.le hs.2.le z hz
    have hcl : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 :=
      closure_Ioo (by norm_num)
    have hzcl : (unitClip y).1 ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [hcl]
      exact (unitClip y).2
    exact le_on_closure (s := Set.Ioo (0 : ℝ) 1)
      (f := fun z => |R z|) (g := fun _ => C) hRIoo
      (by simpa [hcl] using hRcont.abs) continuousOn_const hzcl
  · rw [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, if_neg hs, abs_zero]
    exact hC
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemDivLateConstCutoff_positiveStripHolder_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    (a : ℝ) :
    ∀ tau, 0 < tau →
      ∃ theta HQ : ℝ, 0 < theta ∧ theta < 1 ∧ 0 ≤ HQ ∧
        ∀ s, tau ≤ s → s ≤ D.T →
          ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
            |_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s x -
              _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s y| ≤
                HQ * |x - y| ^ theta := by
  intro tau htau
  obtain ⟨theta, HQ, htheta0, htheta1, hHQ, hraw⟩ :=
    conjugateMildMChemDivJointRep_positiveTime_holder_uniform
      D hu₀_bound hu₀_meas htau
  refine ⟨theta, HQ, htheta0, htheta1, hHQ, ?_⟩
  intro s htaus hsT x hx y hy
  by_cases hs : a < s ∧ s < D.T
  · have hLx : _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s x =
        conjugateMildMChemDivJointRep p D.u s x := by
      rw [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, if_pos hs,
        constExtend_eq_lift_on_Icc (Set.Ioo_subset_Icc_self hx)]
      simp [intervalDomainLift, Set.Ioo_subset_Icc_self hx]
    have hLy : _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s y =
        conjugateMildMChemDivJointRep p D.u s y := by
      rw [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, if_pos hs,
        constExtend_eq_lift_on_Icc (Set.Ioo_subset_Icc_self hy)]
      simp [intervalDomainLift, Set.Ioo_subset_Icc_self hy]
    rw [hLx, hLy]
    exact hraw s htaus hsT x hx y hy
  · simp only [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, if_neg hs, sub_self, abs_zero]
    exact mul_nonneg hHQ (Real.rpow_nonneg (abs_nonneg _) _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of the actual chemotaxis Hessian on any strip whose
lower endpoint is strictly positive. -/
 theorem conjugateMildM_chemDuhamel_secondDeriv_jointContinuousOn_after
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 < a) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator (q.1 - s)
          (chemFluxMLifted p (D.u s)) z) y) q.2)
      (Set.Ioo a D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  let Qc : ℝ → ℝ → ℝ := _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b D
  let L : ℝ → ℝ → ℝ := _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a
  let S : Set (ℝ × ℝ) := Set.Ioo a D.T ×ˢ Set.Icc (0 : ℝ) 1
  have hQc_meas : Measurable (Function.uncurry Qc) := by
    simpa [Qc] using _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_measurable_from_bdcf17761b D
  have hQc_cont : ∀ s, Continuous (Qc s) := by
    simpa [Qc] using _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_continuous_from_bdcf17761b D
  have hQc_int : ∀ s, Integrable (Qc s) (intervalMeasure 1) := by
    simpa [Qc] using _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_integrable_from_bdcf17761b D
  have hQc_bound : ∀ s y, |Qc s y| ≤ _root_.Chemotaxis.Paper2.jointChemFluxBoundConst_from_bdcf17761b D := by
    simpa [Qc] using _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_bound_from_bdcf17761b D
  have hOldCont : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..a, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator (q.1 - s) (Qc s) z) y) q.2)
      S := by
    intro q hq
    have hbase :=
      intervalConjugateDuhamel_fixedHistory_secondDeriv_continuousWithinAt_joint
        ha.le hq.1.1 hQc_meas hQc_cont hQc_int hQc_bound hq.2
    exact hbase.mono (by
      intro z hz
      exact Set.mem_prod.mpr ⟨ha.trans hz.1.1, hz.2⟩)
  obtain ⟨CL, hCL, hLbound⟩ :=
    _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_bounded_from_bdcf17761b D hu₀_bound hu₀_meas ha
  have hLmeas : Measurable (Function.uncurry L) := by
    simpa [L] using _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_measurable_from_bdcf17761b
      D hu₀_bound hu₀_meas ha.le
  have hLcont : ∀ s, Continuous (L s) := by
    simpa [L] using _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_continuous_from_bdcf17761b
      D hu₀_bound hu₀_meas ha.le
  have hLint : ∀ s, Integrable (L s) (intervalMeasure 1) := by
    simpa [L] using _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_integrable_from_bdcf17761b
      D hu₀_bound hu₀_meas ha.le
  have hLholder : ∀ tau, 0 < tau →
      ∃ theta HQ : ℝ, 0 < theta ∧ theta < 1 ∧ 0 ≤ HQ ∧
        ∀ s, tau ≤ s → s ≤ D.T →
          ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
            |L s x - L s y| ≤ HQ * |x - y| ^ theta := by
    simpa [L] using
      (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_positiveStripHolder_from_bdcf17761b
        D hu₀_bound hu₀_meas a)
  have hLateBase :=
    intervalFullDuhamel_secondDeriv_jointContinuousOn_of_positiveStripHolder
      D.hT hLmeas hLcont hLint hLbound hLholder
  have hLateCont : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (q.1 - s) (L s) z) y) q.2)
      S :=
    hLateBase.mono (by
      intro q hq
      exact Set.mem_prod.mpr ⟨⟨ha.trans hq.1.1, hq.1.2⟩, hq.2⟩)
  have hsum := hOldCont.add hLateCont
  refine hsum.congr ?_
  intro q hq
  simpa [Qc, L, S] using
    (conjugateMildM_chemHessian_decomposition_after
      D hu₀_bound hu₀_meas ha hq.1.1 hq.1.2 hq.2).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The Hessian history of the faithful chemotaxis Duhamel leg is jointly
continuous at strict positive times, including both physical endpoints. -/
theorem conjugateMildM_chemDuhamel_secondDeriv_jointContinuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator (q.1 - s)
          (chemFluxMLifted p (D.u s)) z) y) q.2)
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1
  intro q hq
  let a : ℝ := q.1 / 2
  have ha : 0 < a := by dsimp [a]; linarith [hq.1.1]
  have haq : a < q.1 := by dsimp [a]; linarith [hq.1.1]
  have hstrip := conjugateMildM_chemDuhamel_secondDeriv_jointContinuousOn_after
    D hu₀_bound hu₀_meas ha
  have hqstrip : q ∈ Set.Ioo a D.T ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.mem_prod.mpr ⟨⟨haq, hq.1.2⟩, hq.2⟩
  have hwithin := hstrip q hqstrip
  have hnear0 : Set.Ioi a ×ˢ Set.univ ∈ nhds q :=
    prod_mem_nhds (Ioi_mem_nhds haq) univ_mem
  have hlocal : Set.Ioo a D.T ×ˢ Set.Icc (0 : ℝ) 1 ∈
      nhdsWithin q S := by
    have hinter := Filter.inter_mem (Filter.mem_inf_of_left hnear0)
      (self_mem_nhdsWithin (a := q) (s := S))
    refine Filter.mem_of_superset hinter ?_
    intro z hz
    exact Set.mem_prod.mpr ⟨⟨hz.1.1, hz.2.1.2⟩, hz.2.2⟩
  exact hwithin.mono_of_mem_nhdsWithin hlocal
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The Hessian history of the faithful logistic Duhamel leg is jointly
continuous at strict positive times, including both physical endpoints. -/
theorem conjugateMildM_logisticDuhamel_secondDeriv_jointContinuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (q.1 - s)
          (logisticLifted p (D.u s)) z) y) q.2)
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  let F : ℝ → ℝ → ℝ := conjugateMildMLogisticConstCutoff D
  let CL : ℝ := D.M * (p.a + p.b * D.M ^ p.α)
  have hF_meas : Measurable (Function.uncurry F) := by
    simpa [F] using conjugateMildMLogisticConstCutoff_measurable D
  have hF_cont : ∀ s, Continuous (F s) := by
    simpa [F] using conjugateMildMLogisticConstCutoff_continuous D
  have hF_int : ∀ s, Integrable (F s) (intervalMeasure 1) := by
    simpa [F] using conjugateMildMLogisticConstCutoff_integrable D
  have hF_bound : ∀ s y, |F s y| ≤ CL := by
    simpa [F, CL] using conjugateMildMLogisticConstCutoff_bound D
  have hF_holder : ∀ tau, 0 < tau →
      ∃ theta HQ : ℝ, 0 < theta ∧ theta < 1 ∧ 0 ≤ HQ ∧
        ∀ s, tau ≤ s → s ≤ D.T →
          ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
            |F s x - F s y| ≤ HQ * |x - y| ^ theta := by
    intro tau htau
    obtain ⟨HQ, hHQ, hraw⟩ :=
      conjugateMildM_logisticLifted_positiveTime_holder_uniform
        D hu₀_bound hu₀_meas htau
    refine ⟨(1 / 4 : ℝ), HQ, by norm_num, by norm_num, hHQ, ?_⟩
    intro s htaus hsT x hx y hy
    have hs0 : 0 < s := htau.trans_le htaus
    have hxIcc := Set.Ioo_subset_Icc_self hx
    have hyIcc := Set.Ioo_subset_Icc_self hy
    have hFx : F s x = logisticLifted p (D.u s) x := by
      dsimp [F, conjugateMildMLogisticConstCutoff]
      rw [if_pos ⟨hs0, hsT⟩, constExtend_eq_lift_on_Icc hxIcc]
      rfl
    have hFy : F s y = logisticLifted p (D.u s) y := by
      dsimp [F, conjugateMildMLogisticConstCutoff]
      rw [if_pos ⟨hs0, hsT⟩, constExtend_eq_lift_on_Icc hyIcc]
      rfl
    rw [hFx, hFy]
    exact hraw s htaus hsT x hx y hy
  have hbase :=
    intervalFullDuhamel_secondDeriv_jointContinuousOn_of_positiveStripHolder
      D.hT hF_meas hF_cont hF_int hF_bound hF_holder
  refine hbase.congr ?_
  intro q hq
  apply intervalIntegral.integral_congr_ae
  rw [Set.uIoc_of_le hq.1.1.le]
  filter_upwards with s hs
  have hsT : s ≤ D.T := hs.2.trans hq.1.2.le
  have hspace :
      (fun z : ℝ ↦ intervalFullSemigroupOperator (q.1 - s) (F s) z) =
      (fun z : ℝ ↦ intervalFullSemigroupOperator (q.1 - s)
        (logisticLifted p (D.u s)) z) := by
    funext z
    have hFs : F s =
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) := by
      funext y
      dsimp [F, conjugateMildMLogisticConstCutoff]
      rw [if_pos ⟨hs.1, hsT⟩]
    rw [hFs]
    exact semigroupOperator_constExtend_eq_lift
  rw [hspace]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful positive-time derivative representative is jointly
continuous in time and closed physical space.  Its construction uses only
the mild-solution data and the original datum's continuity, bound, and
measurability. -/
theorem conjugateMildMTimeDerivJointRep_jointContinuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    ContinuousOn
      (Function.uncurry (conjugateMildMTimeDerivJointRep D))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) :=
    Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1
  have hinit : ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator q.1
          (intervalDomainLift u₀) z) y) q.2) S := by
    apply (intervalFullSemigroupOperator_lift_secondDeriv_jointContinuousOn_Ioi_Icc
      hu₀_cont).mono
    intro q hq
    exact Set.mem_prod.mpr ⟨hq.1.1, hq.2⟩
  have hchemH :=
    conjugateMildM_chemDuhamel_secondDeriv_jointContinuousOn
      D hu₀_bound hu₀_meas
  have hchemTrace :=
    conjugateMildMChemDivJointRep_jointContinuousOn
      D hu₀_bound hu₀_meas
  have hlogH :=
    conjugateMildM_logisticDuhamel_secondDeriv_jointContinuousOn
      D hu₀_bound hu₀_meas
  have hlogTrace :=
    conjugateMildM_logisticLifted_jointContinuousOn
      D hu₀_bound hu₀_meas
  have hchi : ContinuousOn (fun _ : ℝ × ℝ ↦ (-p.χ₀)) S :=
    continuousOn_const
  have hsum :=
    (hinit.add (hchi.mul (hchemH.add hchemTrace))).add
      (hlogH.add hlogTrace)
  exact hsum
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalDomainM intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalCoupledRegularityBootstrap
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The direct general-m mild derivative and its closed-space continuity form
the exact resolver-time datum needed by the elliptic series argument. -/
theorem conjugateMildM_resolverTimeFromJointUTData
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    ResolverTimeFromJointUTData D.T D.u
      (conjugateMildMTimeDerivJointRep D) := by
  refine
    { jointValue := conjugateMildM_jointValue_u D hu₀_bound hu₀_meas
      jointTimeDeriv :=
        conjugateMildMTimeDerivJointRep_jointContinuousOn
          D hu₀_cont hu₀_bound hu₀_meas
      positive := ?_
      hasTimeDeriv := ?_ }
  · intro t ht x hx
    simp only [intervalDomainLift, hx, dif_pos]
    exact D.hc.trans_le (D.hfloor t ht.1 ht.2.le ⟨x, hx⟩)
  · intro t ht x hx
    exact conjugateMildM_intervalDomainLift_hasDerivAt_time_Icc
      D hu₀_cont hu₀_bound hu₀_meas ht.1 ht.2 hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Assemble all seven classical-regularity atoms for the faithful general-m
mild solution. -/
theorem conjugateMildM_classicalRegularityAtoms
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    IntervalClassicalRegularityAtoms D.T D.u
      (coupledChemicalConcentration p D.u) := by
  let H := conjugateMildM_resolverTimeFromJointUTData
    D hu₀_cont hu₀_bound hu₀_meas
  have hvTime := H.coupledChemical_timeRegularity (p := p)
  refine
    { interiorC2 := conjugateMildM_coupled_interiorC2 D hu₀_bound hu₀_meas
      timeC1 := ?_
      jointTimeDeriv :=
        ⟨H.u_timeDeriv_jointContinuousOn_interior, hvTime.2.1⟩
      neumannLimits :=
        conjugateMildM_coupled_neumannLimits D hu₀_bound hu₀_meas
      closedC2 := conjugateMildM_coupled_closedC2 D hu₀_bound hu₀_meas
      closedJointTimeDeriv :=
        ⟨H.u_timeDeriv_jointContinuousOn_closed, hvTime.2.2⟩
      jointValue := conjugateMildM_coupled_jointValue D hu₀_bound hu₀_meas }
  intro X t ht
  have huTime := H.u_timeSlices X
  have hvTimeX := hvTime.1 X
  exact ⟨⟨huTime.1 t ht, hvTimeX.1 t ht⟩, ⟨huTime.2, hvTimeX.2⟩⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful positive-strip mild fixed point is a classical solution of
the published general-m parabolic-elliptic system. -/
theorem conjugateMildM_isPaper2ClassicalSolution
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    IsPaper2ClassicalSolution intervalDomainM p D.T D.u
      (coupledChemicalConcentration p D.u) := by
  let A := conjugateMildM_classicalRegularityAtoms
    D hu₀_cont hu₀_bound hu₀_meas
  have hpos : ∀ t x, 0 < t → t < D.T → 0 < D.u t x := by
    intro t x ht htT
    exact D.hc.trans_le (D.hfloor t ht htT.le x)
  refine IsPaper2ClassicalSolution.of_components D.hT
    (intervalDomainClassicalRegularity_of_atoms A) hpos ?_ ?_ ?_ ?_
  · intro t x ht htT
    exact coupledChemical_nonneg p
      (fun s hs hsT y ↦ (hpos s y hs hsT).le)
      (fun s hs hsT ↦ D.hcont s hs hsT.le) ht htT x
  · intro t x ht htT hx
    exact conjugateMildM_intervalDomainM_pde_u
      D hu₀_cont hu₀_bound hu₀_meas ht htT hx
  · intro t x ht htT hx
    exact coupledChemical_ellipticPDE_of_closedC2_neumann p hpos
      (fun s hs hsT ↦ (A.closedC2 s ⟨hs, hsT⟩).1.1)
      (fun s hs hsT ↦ (A.neumannLimits s ⟨hs, hsT⟩).1.1)
      (fun s hs hsT ↦ (A.neumannLimits s ⟨hs, hsT⟩).1.2)
      t x ht htT hx
  · intro t x ht htT hx
    exact coupledChemical_neumannBC_of_closedC2_neumann p hpos
      (fun s hs hsT ↦ (A.closedC2 s ⟨hs, hsT⟩).1.1)
      (fun s hs hsT ↦ (A.neumannLimits s ⟨hs, hsT⟩).1.1)
      (fun s hs hsT ↦ (A.neumannLimits s ⟨hs, hsT⟩).1.2)
      t x ht htT hx
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalDomainM intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM conjugateMildSolutionDataM_exists_paperPositive
  positiveFloorPicardDataM_exists_uniform conjugateMildSolutionDataM_of_picardData)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The datum bound stored by the faithful positive-strip fixed point extends
to its zero extension on the real line. -/
theorem ConjugateMildSolutionDataM.lift_datum_bound
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ y, |intervalDomainLift u₀ y| ≤ D.M := by
  intro y
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · simpa [intervalDomainLift, hy] using D.datum_bound ⟨y, hy⟩
  · simp [intervalDomainLift, hy, D.hM.le]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every faithful general-m mild datum produces its concrete classical
solution and initial trace. -/
theorem intervalDomainM_classicalSolution_of_mildData
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    (hu₀_cont : Continuous u₀)
    (D : ConjugateMildSolutionDataM p u₀) :
    IsPaper2ClassicalSolution intervalDomainM p D.T D.u
        (Chemotaxis.IntervalCoupledRegularityBootstrap.coupledChemicalConcentration p D.u) ∧
      InitialTrace intervalDomainM u₀ D.u := by
  have hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1) :=
    Chemotaxis.IntervalDuhamelIntegrability.intervalDomainLift_aestronglyMeasurable_of_continuous
      hu₀_cont
  exact ⟨conjugateMildM_isPaper2ClassicalSolution
      D hu₀_cont
        (Chemotaxis.Paper2.ConjugateMildSolutionDataM.lift_datum_bound D) hu₀_meas,
    conjugateMildSolutionDataM_initialTrace p hu₀_cont D⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Faithful local classical existence on `intervalDomainM` for arbitrary
paper-positive data and all positive exponents. -/
theorem intervalDomainM_localExistence_paperPositive_allExponents
    (p : CM2Params) :
    ∀ u₀ : intervalDomainPoint → ℝ,
      PaperPositiveInitialDatum intervalDomainM u₀ →
        ∃ T > 0, ∃ u v : ℝ → intervalDomainPoint → ℝ,
          IsPaper2ClassicalSolution intervalDomainM p T u v ∧
          InitialTrace intervalDomainM u₀ u := by
  intro u₀ hu₀
  let D := (conjugateMildSolutionDataM_exists_paperPositive p hu₀).some
  have H := intervalDomainM_classicalSolution_of_mildData p hu₀.admissible.2 D
  exact ⟨D.T, D.hT, D.u,
    Chemotaxis.IntervalCoupledRegularityBootstrap.coupledChemicalConcentration p D.u,
    H⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open Set
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedContinuation
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedBoundedness
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Under the corrected strong-logistic condition, the faithful positive-
sensitivity Cauchy problem reaches every finite horizon when `m >= 1`.

This is a constructive maximal-continuation argument.  If the reachable set
had a finite supremum, the canonical branch at that supremum would be bounded
by the direct Theorem 1.3 estimate and hence restart strictly past it. -/
theorem reachableArbitrarilyLong_of_correctedStrongLogistic_positive_chi
    {p : CM2Params}
    (hN : p.N = 1) (hb : 0 < p.b) (hm : 1 <= p.m)
    (hchi : 0 < p.χ₀) (hstrong : CorrectedStrongLogisticCondition p)
    (u₀ : intervalDomainPoint -> ℝ)
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀) :
    ReachableArbitrarilyLongM p u₀ := by
  obtain ⟨T, hT, u, v, hsol, htrace⟩ :=
    intervalDomainM_localExistence_paperPositive_allExponents p u₀ hu₀
  have hne : (reachableClassicalHorizonSetM p u₀).Nonempty :=
    ⟨T, hT, u, v, hsol, htrace⟩
  have huniq : IntervalMClassicalSolutionOverlapUniqueAt p u₀ :=
    intervalMClassicalSolutionOverlapUniqueAt_of_paperPositive hu₀
  by_cases hbdd : BddAbove (reachableClassicalHorizonSetM p u₀)
  · let Tmax := finiteMaximalReachableHorizonM p u₀
    have hTmax : 0 < Tmax := finiteMaximalReachableHorizonM_pos hbdd hne
    obtain ⟨U, V, hsolMax, htraceMax⟩ :=
      realize_at_finiteMaximalReachableHorizonM_of_overlapUnique
        huniq hbdd hne
    have hbounded : IsPaper2BoundedBefore intervalDomainM Tmax U :=
      boundedBefore_of_correctedStrongLogistic_positive_chi
        hN hb hu₀.toPositive hsolMax htraceMax hchi hstrong
    have hpast : ReachablePastM p u₀ Tmax :=
      reachablePastM_of_bounded p hm hu₀ hTmax hsolMax htraceMax hbounded
    exact False.elim
      ((not_reachablePast_finiteMaximalReachableHorizonM hbdd) hpast)
  · exact reachableArbitrarilyLongM_of_not_bddAbove hbdd
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The arbitrarily-long result glues to one canonical global classical pair
with the prescribed initial trace; arbitrary values outside a local lifespan
are never reused. -/
theorem globalSolution_of_correctedStrongLogistic_positive_chi
    {p : CM2Params}
    (hN : p.N = 1) (hb : 0 < p.b) (hm : 1 <= p.m)
    (hchi : 0 < p.χ₀) (hstrong : CorrectedStrongLogisticCondition p)
    (u₀ : intervalDomainPoint -> ℝ)
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀) :
    ∃ u v : ℝ -> intervalDomainPoint -> ℝ,
      IsPaper2GlobalClassicalSolution intervalDomainM p u v ∧
      InitialTrace intervalDomainM u₀ u := by
  have hreach :=
    reachableArbitrarilyLong_of_correctedStrongLogistic_positive_chi
      hN hb hm hchi hstrong u₀ hu₀
  exact globalSolutionM_of_reachableArbitrarilyLong_of_overlapUniqueAt
    (intervalMClassicalSolutionOverlapUniqueAt_of_paperPositive hu₀) hreach
end Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedContinuation
end
end

section
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedBoundedness
open Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedContinuation
open Chemotaxis.Paper2.IntervalDomainTheorem13StrictGlobalBoundedness
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalGlobalBoundedness
open Chemotaxis.IntervalDomainExistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Closed spatial regularity gives bounded absolute-value range for every
interior slice of a faithful general-`m` classical solution. -/
theorem classicalSolutionM_u_range_bddAbove
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    BddAbove (Set.range (fun x : intervalDomainPoint => |u t x|)) := by
  classical
  have hcont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont.abs).bddAbove
  refine ⟨B, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hBx : |intervalDomainLift (u t) x.1| ≤ B :=
    hB ⟨x.1, x.2, rfl⟩
  have hlift : intervalDomainLift (u t) x.1 = u t x :=
    intervalDomainLift_coe_apply (u t) x
  simpa only [hlift] using hBx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The four corrected alternatives give one horizon-independent bound for
every global classical solution. -/
theorem boundedGlobal_of_correctedStrongLogistic_positive_chi
    {p : CM2Params}
    {u₀ : intervalDomainPoint -> ℝ}
    {u v : ℝ -> intervalDomainPoint -> ℝ}
    (hN : p.N = 1) (hb : 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hchi : 0 < p.χ₀)
    (hstrong : CorrectedStrongLogisticCondition p) :
    IsPaper2Bounded intervalDomainM u := by
  rcases hstrong with hI | hII | hIII | hIV
  · exact boundedGlobal_strict_case_i_positive_chi
      hu₀ hglobal htrace hb hchi hI.2
  · exact boundedGlobal_strict_case_ii
      hu₀ hglobal htrace hb hII.1 hII.2
  · exact boundedGlobal_critical_case_iii
      hN hb hu₀ hglobal htrace hchi hIII.1 hIII.2.1 hIII.2.2
  · exact boundedGlobal_critical_case_iv_corrected
      hN hb hu₀ hglobal htrace hchi hIV.1 hIV.2.1 hIV.2.2.1 hIV.2.2.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- In the global regime, every maximal-continuation carrier is global and
bounded.  A finite carrier would carry the `m >= 1` upper-blowup alternative,
contradicting the direct finite-horizon bound. -/
theorem every_maximalContinuation_global_bounded_of_correctedStrongLogistic
    {p : CM2Params}
    (hN : p.N = 1) (hb : 0 < p.b) (hm : 1 <= p.m)
    (hchi : 0 < p.χ₀) (hstrong : CorrectedStrongLogisticCondition p)
    (u₀ : intervalDomainPoint -> ℝ)
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀) :
    Nonempty (Paper2MaximalContinuation intervalDomainM p u₀) ∧
      forall branch : Paper2MaximalContinuation intervalDomainM p u₀,
        branch.IsGlobal ∧ branch.IsBounded := by
  obtain ⟨u, v, hglobal, htrace⟩ :=
    globalSolution_of_correctedStrongLogistic_positive_chi
      hN hb hm hchi hstrong u₀ hu₀
  constructor
  · exact ⟨Paper2MaximalContinuation.global u v hglobal htrace⟩
  · intro branch
    cases branch with
    | global U V hglob htr =>
        exact ⟨True.intro,
          boundedGlobal_of_correctedStrongLogistic_positive_chi
            hN hb hu₀.toPositive hglob htr hchi hstrong⟩
    | finite T U V hT hsol htr _halt hmge =>
        have hbdd : IsPaper2BoundedBefore intervalDomainM T U :=
          boundedBefore_of_correctedStrongLogistic_positive_chi
            hN hb hu₀.toPositive hsol htr hchi hstrong
        obtain ⟨M, hM⟩ := hbdd
        obtain ⟨t, x, ht0, htT, _hx, hlt⟩ := hmge hm M
        have hrange :
            BddAbove (Set.range (fun y : intervalDomainPoint => |U t y|)) :=
          classicalSolutionM_u_range_bddAbove hsol ⟨ht0, htT⟩
        have habs_le : |U t x| ≤ intervalDomainM.supNorm (U t) := by
          change |U t x| ≤ intervalDomainSupNorm (U t)
          unfold intervalDomainSupNorm
          exact le_csSup hrange ⟨x, rfl⟩
        have hUxM : U t x ≤ M :=
          (le_abs_self (U t x)).trans (habs_le.trans (hM t ht0 htT))
        exact False.elim (not_lt_of_ge hUxM hlt)
end Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds
end
end

open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedGlobalBounds
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedBoundedness
open Chemotaxis.Paper2.IntervalDomainTheorem13CorrectedContinuation
open Chemotaxis.Paper2.IntervalDomainTheorem13StrictGlobalBoundedness
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalGlobalBoundedness
open Chemotaxis.IntervalDomainExistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) (hN : p.N = 1) :
    CorrectedTheorem_1_3_OneDimensional p := by
  intro _ha hb hchi hstrong
  constructor
  · intro u₀ hu₀
    constructor
    · obtain ⟨T, hT, u, v, hsol, htrace⟩ :=
        intervalDomainM_localExistence_paperPositive_allExponents p u₀ hu₀
      exact ⟨T, hT, u, v, hsol, htrace,
        boundedBefore_of_correctedStrongLogistic_positive_chi
          hN hb hu₀.toPositive hsol htrace hchi hstrong⟩
    · intro T u v hsol htrace
      exact boundedBefore_of_correctedStrongLogistic_positive_chi
        hN hb hu₀.toPositive hsol htrace hchi hstrong
  · intro hm u₀ hu₀
    exact every_maximalContinuation_global_bounded_of_correctedStrongLogistic
      hN hb hm hchi hstrong u₀ hu₀
