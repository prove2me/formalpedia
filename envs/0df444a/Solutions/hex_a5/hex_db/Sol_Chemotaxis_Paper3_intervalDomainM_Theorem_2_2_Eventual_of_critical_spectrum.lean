-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_Theorem_2_2_Eventual_of_critical_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:19:16.609258+00:00
-- url     : https://prove2.me/submissions/ae1822e4-6873-4873-9f1d-82518371e623

import Definitions.hex_7a.hex_6d.Def_Chemotaxis_PDE_Interval_CoupledClassicalRegularity
import Definitions.hex_4b.hex_94.Def_Chemotaxis_PDE_Interval_FractionalPowerInterpolation
import Definitions.hex_e8.hex_46.Def_Chemotaxis_PDE_Interval_IntervalSemigroupNeumann
import Definitions.hex_dc.hex_7c.Def_Chemotaxis_Paper2_IntervalChiNegTruncatedRestartStrictPos
import Definitions.hex_cd.hex_99.Def_Chemotaxis_Paper2_IntervalDomainLpTimeLeibniz
import Definitions.hex_f4.hex_e6.Def_Chemotaxis_Paper2_IntervalDomainMBoundedReachability
import Definitions.hex_4b.hex_6b.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildClosedSpatial
import Definitions.hex_73.hex_97.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildLogisticTimeDerivative
import Definitions.hex_51.hex_5b.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildTimeDerivativeClosed
import Definitions.hex_57.hex_db.Def_Chemotaxis_Paper2_IntervalDomainMLpEnergy
import Definitions.hex_ba.hex_8b.Def_Chemotaxis_Paper2_IntervalDomainMPhysicalRestart
import Definitions.hex_1f.hex_4c.Def_Chemotaxis_Paper2_IntervalDomainPositiveWindowK1OnEndpoint
import Definitions.hex_e7.hex_14.Def_Chemotaxis_Paper2_IntervalMildRegularityFromSpectrum
import Definitions.hex_23.hex_58.Def_Chemotaxis_Paper2_IntervalResolverTimeFromJointUT
import Definitions.hex_38.hex_ab.Def_Chemotaxis_Paper3_IntervalDomainMWeakSupBasinEntry
import Definitions.hex_25.hex_56.Def_Chemotaxis_Paper3_IntervalDomainNonlinearStrongEstimate
import Definitions.hex_01.hex_ee.Def_Chemotaxis_Paper3_IntervalDomainStrongSliceMembershipGeneralM
import Mathlib
import Theorems.hex_5f.hex_63.Thm_Chemotaxis_IntervalDomainExistence_intervalDomainClassicalRegularity_congr_Ioo
import Theorems.hex_48.hex_81.Thm_Chemotaxis_Paper2_IntervalDomainMConjugatePicardFloorInhabit_positiveFloorPicardDataM_exists_uniform
import Theorems.hex_4d.hex_31.Thm_Chemotaxis_Paper2_IntervalDomainMContinuation_intervalDomainClassicalRegularity_of_strict_subhorizons
import Theorems.hex_fe.hex_ce.Thm_Chemotaxis_Paper2_IntervalDomainMContinuation_timeShiftInitialTraceM
import Theorems.hex_2d.hex_d0.Thm_Chemotaxis_Paper2_IntervalDomainMPiecewiseClassical_splice_isClassical
import Theorems.hex_6d.hex_ba.Thm_Chemotaxis_Paper2_IntervalDomainM_intervalDomainM_classicalSolution_overlap_unique
import Theorems.hex_66.hex_55.Thm_Chemotaxis_Paper2_TimeShift_regularityTimeShiftWorks
import Theorems.hex_d9.hex_2d.Thm_Chemotaxis_Paper2_conjugateMildMChemDivJointRep_jointContinuousOn
import Theorems.hex_bb.hex_91.Thm_Chemotaxis_Paper2_conjugateMildM_chemDuhamel_hasDerivAt_time
import Theorems.hex_5d.hex_fc.Thm_Chemotaxis_Paper2_conjugateMildM_chemDuhamel_hasDerivAt_time_Icc
import Theorems.hex_7a.hex_b1.Thm_Chemotaxis_Paper2_conjugateMildM_chemHessian_decomposition_after
import Theorems.hex_78.hex_77.Thm_Chemotaxis_Paper2_conjugateMildM_logisticDuhamel_hasDerivAt_time
import Theorems.hex_4a.hex_79.Thm_Chemotaxis_Paper2_conjugateMildM_timeSlice_continuousOn_Ioc
import Theorems.hex_8d.hex_66.Thm_Chemotaxis_Paper2_intervalConjugateDuhamelMapM_initialApproach
import Theorems.hex_4f.hex_60.Thm_Chemotaxis_Paper2_intervalFullDuhamel_secondDeriv_jointContinuousOn_of_positiveStripHolder
import Theorems.hex_14.hex_3b.Thm_Chemotaxis_Paper3_intervalDomainMSupToStrongBasinEntry
import Theorems.hex_f2.hex_72.Thm_Chemotaxis_Paper3_intervalDomainMWeakSupRestartWindowData_of_contraction_of_solution
import Theorems.hex_35.hex_ed.Thm_Chemotaxis_Paper3_intervalDomainM_massConstrainedSmallDataGlobalExistence_of_linearlyStable
import Theorems.hex_5b.hex_5e.Thm_Chemotaxis_Paper3_intervalDomainM_minimal_eventualC1_of_X2Sigma_restart_of_massGap
import Theorems.hex_5a.hex_00.Thm_Chemotaxis_Paper3_intervalDomainM_weakSupEventualSpectralSemigroupOrbitBound_of_basinEntry
import Theorems.hex_e8.hex_a8.Thm_Chemotaxis_Paper3_intervalDomainX2SigmaDistance_restart_exponential_bound_before_of_small_generalM
import Theorems.hex_a3.hex_d1.Thm_Chemotaxis_Paper3_intervalDomainX2SigmaRealizationBounds_of_continuous
import Theorems.hex_33.hex_bf.Thm_Chemotaxis_Paper3_weakRestartM_target_uniform_X2Rho_of_solution
import Theorems.hex_b2.hex_09.Thm_Chemotaxis_Paper3_weakRestartM_target_uniform_mass_X2Rho_of_solution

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
lemma PaperPositiveInitialDatum.admissible
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {u₀ : D.Point → ℝ}
    (h : PaperPositiveInitialDatum D u₀) :
    D.initialAdmissible u₀ :=
  h.1
end
end Chemotaxis.Paper2
end

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma positiveEquilibrium_fst_pos
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    0 < (positiveEquilibrium p hab).1 := by
  change 0 < (p.a / p.b) ^ (1 / p.α)
  exact Real.rpow_pos_of_pos (div_pos hab.1 hab.2) _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma positiveEquilibrium_snd_pos
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    0 < (positiveEquilibrium p hab).2 := by
  change 0 < p.ν / p.μ * ((p.a / p.b) ^ (1 / p.α)) ^ p.γ
  exact mul_pos (div_pos p.hν p.hμ)
    (Real.rpow_pos_of_pos
      (Real.rpow_pos_of_pos (div_pos hab.1 hab.2) _) _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma positiveEquilibrium_fst_rpow_alpha
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    (positiveEquilibrium p hab).1 ^ p.α = p.a / p.b := by
  change ((p.a / p.b) ^ (1 / p.α)) ^ p.α = p.a / p.b
  rw [← Real.rpow_mul (div_pos hab.1 hab.2).le]
  have hα_ne : p.α ≠ 0 := ne_of_gt p.hα
  field_simp [hα_ne]
  rw [Real.rpow_one]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma positiveEquilibrium_logistic_zero
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    p.a - p.b * (positiveEquilibrium p hab).1 ^ p.α = 0 := by
  rw [positiveEquilibrium_fst_rpow_alpha p hab]
  field_simp [ne_of_gt hab.2]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma positiveEquilibrium_reaction_zero
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    (positiveEquilibrium p hab).1 *
      (p.a - p.b * (positiveEquilibrium p hab).1 ^ p.α) = 0 := by
  rw [positiveEquilibrium_logistic_zero p hab]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma positiveEquilibrium_elliptic_relation
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    p.μ * (positiveEquilibrium p hab).2 =
      p.ν * (positiveEquilibrium p hab).1 ^ p.γ := by
  change p.μ * (p.ν / p.μ * ((p.a / p.b) ^ (1 / p.α)) ^ p.γ) =
    p.ν * ((p.a / p.b) ^ (1 / p.α)) ^ p.γ
  field_simp [ne_of_gt p.hμ]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma minimalEquilibrium_snd_pos
    (p : CM2Params) {uStar : ℝ} (huStar : 0 < uStar) :
    0 < (minimalEquilibrium p uStar).2 := by
  change 0 < p.ν / p.μ * uStar ^ p.γ
  exact mul_pos (div_pos p.hν p.hμ) (Real.rpow_pos_of_pos huStar _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma minimalEquilibrium_elliptic_relation
    (p : CM2Params) (uStar : ℝ) :
    p.μ * (minimalEquilibrium p uStar).2 =
      p.ν * (minimalEquilibrium p uStar).1 ^ p.γ := by
  change p.μ * (p.ν / p.μ * uStar ^ p.γ) = p.ν * uStar ^ p.γ
  field_simp [ne_of_gt p.hμ]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma minimalEquilibrium_reaction_zero_of_a_b_zero
    (p : CM2Params) (uStar : ℝ) (ha : p.a = 0) (hb : p.b = 0) :
    (minimalEquilibrium p uStar).1 *
      (p.a - p.b * (minimalEquilibrium p uStar).1 ^ p.α) = 0 := by
  simp [minimalEquilibrium, ha, hb]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma paperCriticalSensitivitySet_nonempty
    (S : SpectralData) (p : CM2Params) (uStar vStar : ℝ) :
    (paperCriticalSensitivitySet S p uStar vStar).Nonempty := by
  refine ⟨sigmaCriticalChiPaperFormula p uStar vStar (S.eigenvalue 1), ?_⟩
  exact ⟨1, by norm_num, rfl⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma sigma_eq_base_add_chi_coeff
    (p : CM2Params) (uStar vStar lambdaN : ℝ) :
    sigma p uStar vStar lambdaN =
      sigmaBase p lambdaN +
        p.χ₀ * sigmaChemCoefficient p uStar vStar lambdaN := by
  unfold sigma sigmaBase sigmaChemCoefficient
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma sigmaCriticalChiPaperFormula_pos
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) (hlambda : 0 < lambdaN) :
    0 < sigmaCriticalChiPaperFormula p uStar vStar lambdaN := by
  rw [← sigmaCriticalChi_eq_paperFormula p huStar hvStar hlambda]
  exact sigmaCriticalChi_pos p huStar hvStar hlambda
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma paperCriticalSensitivitySet_bddBelow
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    {uStar vStar : ℝ} (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) :
    BddBelow (paperCriticalSensitivitySet S p uStar vStar) := by
  refine ⟨0, ?_⟩
  rintro χ ⟨n, hn, rfl⟩
  exact (sigmaCriticalChiPaperFormula_pos p huStar hvStar
    (H.eigenvalue_pos_of_ne_zero n hn)).le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma sigma_pos_of_sigmaCriticalChi_lt_chi
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (hcoeff : 0 < sigmaChemCoefficient p uStar vStar lambdaN)
    (hχ : sigmaCriticalChi p uStar vStar lambdaN < p.χ₀) :
    0 < sigma p uStar vStar lambdaN := by
  rw [sigma_eq_chi_sub_critical_mul_coeff p uStar vStar lambdaN
    (ne_of_gt hcoeff)]
  exact mul_pos (sub_pos.mpr hχ) hcoeff
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma sigma_neg_of_chi_lt_sigmaCriticalChi
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (hcoeff : 0 < sigmaChemCoefficient p uStar vStar lambdaN)
    (hχ : p.χ₀ < sigmaCriticalChi p uStar vStar lambdaN) :
    sigma p uStar vStar lambdaN < 0 := by
  rw [sigma_eq_chi_sub_critical_mul_coeff p uStar vStar lambdaN
    (ne_of_gt hcoeff)]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hχ) hcoeff
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma AboveSomeLinearCriticalThreshold_of_paperCriticalSensitivity_lt_chi
    (S : SpectralData) (p : CM2Params) (H : HasNeumannSpectrum S)
    {uStar vStar : ℝ}
    (hχ : paperCriticalSensitivity S p uStar vStar < p.χ₀)
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) :
    AboveSomeLinearCriticalThreshold S p uStar vStar := by
  have hbdd :
      BddBelow (paperCriticalSensitivitySet S p uStar vStar) :=
    paperCriticalSensitivitySet_bddBelow S p H huStar hvStar
  have hne :
      (paperCriticalSensitivitySet S p uStar vStar).Nonempty :=
    paperCriticalSensitivitySet_nonempty S p uStar vStar
  unfold paperCriticalSensitivity at hχ
  rcases (csInf_lt_iff hbdd hne).mp hχ with
    ⟨χmode, ⟨n, hn, hχmode_eq⟩, hχmode_lt⟩
  refine ⟨n, hn, ?_⟩
  rw [sigmaCriticalChi_eq_paperFormula p huStar hvStar
    (H.eigenvalue_pos_of_ne_zero n hn)]
  rwa [hχmode_eq] at hχmode_lt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma LinearlyUnstable_of_sigmaCriticalChi_lt_chi
    (S : SpectralData) (p : CM2Params) {uStar vStar : ℝ}
    (H : HasNeumannSpectrum S)
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar)
    {n : ℕ} (hn : n ≠ 0)
    (hχ : sigmaCriticalChi p uStar vStar (S.eigenvalue n) < p.χ₀) :
    LinearlyUnstable S p uStar vStar := by
  have hcoeff :
      0 < sigmaChemCoefficient p uStar vStar (S.eigenvalue n) :=
    sigmaChemCoefficient_pos p huStar hvStar
      (H.eigenvalue_pos_of_ne_zero n hn)
  exact ⟨n, hn, sigma_pos_of_sigmaCriticalChi_lt_chi p hcoeff hχ⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma AboveSomeLinearCriticalThreshold.linearlyUnstable
    {S : SpectralData} {p : CM2Params} {uStar vStar : ℝ}
    (habove : AboveSomeLinearCriticalThreshold S p uStar vStar)
    (H : HasNeumannSpectrum S)
    (huStar : 0 < uStar) (hvStar : 0 ≤ vStar) :
    LinearlyUnstable S p uStar vStar := by
  rcases habove with ⟨n, hn, hχ⟩
  exact LinearlyUnstable_of_sigmaCriticalChi_lt_chi S p H huStar hvStar hn hχ
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma positiveEquilibrium_linearlyUnstable_of_aboveSome_neumann
    (S : SpectralData) (p : CM2Params)
    (H : HasNeumannSpectrum S) (ha : 0 < p.a) (hb : 0 < p.b)
    (hχ :
      AboveSomeLinearCriticalThreshold S p
        (positiveEquilibrium p ⟨ha, hb⟩).1
        (positiveEquilibrium p ⟨ha, hb⟩).2) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    LinearlyUnstable S p eq.1 eq.2 := by
  dsimp
  exact hχ.linearlyUnstable H
    (positiveEquilibrium_fst_pos p ⟨ha, hb⟩)
    (positiveEquilibrium_snd_pos p ⟨ha, hb⟩).le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma positiveEquilibrium_linearlyUnstable_of_paperCriticalSensitivity_lt_chi_neumann
    (S : SpectralData) (p : CM2Params)
    (H : HasNeumannSpectrum S) (ha : 0 < p.a) (hb : 0 < p.b)
    (hχ :
      paperCriticalSensitivity S p
        (positiveEquilibrium p ⟨ha, hb⟩).1
        (positiveEquilibrium p ⟨ha, hb⟩).2 < p.χ₀) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    LinearlyUnstable S p eq.1 eq.2 := by
  have habove :
      AboveSomeLinearCriticalThreshold S p
        (positiveEquilibrium p ⟨ha, hb⟩).1
        (positiveEquilibrium p ⟨ha, hb⟩).2 :=
    AboveSomeLinearCriticalThreshold_of_paperCriticalSensitivity_lt_chi
      S p H hχ
      (positiveEquilibrium_fst_pos p ⟨ha, hb⟩)
      (positiveEquilibrium_snd_pos p ⟨ha, hb⟩).le
  exact positiveEquilibrium_linearlyUnstable_of_aboveSome_neumann
    S p H ha hb habove
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma minimalEquilibrium_linearlyStable_of_chi_lt_sigmaCriticalChi_neumann
    (S : SpectralData) (p : CM2Params) {uStar : ℝ}
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ :
      ∀ n : ℕ, n ≠ 0 →
        p.χ₀ <
          sigmaCriticalChi p
            (minimalEquilibrium p uStar).1
            (minimalEquilibrium p uStar).2
            (S.eigenvalue n)) :
    let eq := minimalEquilibrium p uStar
    LinearlyStable S p eq.1 eq.2 := by
  dsimp
  exact LinearlyStable_of_chi_lt_sigmaCriticalChi S p H
    huStar
    (minimalEquilibrium_snd_pos p huStar).le
    hχ
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma minimalEquilibrium_linearlyStable_of_belowAll_neumann
    (S : SpectralData) (p : CM2Params) {uStar : ℝ}
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ :
      BelowAllLinearCriticalThresholds S p
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2) :
    let eq := minimalEquilibrium p uStar
    LinearlyStable S p eq.1 eq.2 := by
  exact minimalEquilibrium_linearlyStable_of_chi_lt_sigmaCriticalChi_neumann
    S p H huStar hχ
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma minimalEquilibrium_belowAllLinearCriticalThresholds_of_chi_lt_paperCriticalSensitivity
    (S : SpectralData) (p : CM2Params) {uStar : ℝ}
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ :
      p.χ₀ <
        paperCriticalSensitivity S p
          (minimalEquilibrium p uStar).1
          (minimalEquilibrium p uStar).2) :
    let eq := minimalEquilibrium p uStar
    BelowAllLinearCriticalThresholds S p eq.1 eq.2 := by
  dsimp
  exact BelowAllLinearCriticalThresholds_of_chi_lt_paperCriticalSensitivity
    S p H hχ huStar
    (minimalEquilibrium_snd_pos p huStar).le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma minimalEquilibrium_linearlyStable_of_chi_lt_paperCriticalSensitivity_neumann
    (S : SpectralData) (p : CM2Params) {uStar : ℝ}
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ :
      p.χ₀ <
        paperCriticalSensitivity S p
          (minimalEquilibrium p uStar).1
          (minimalEquilibrium p uStar).2) :
    let eq := minimalEquilibrium p uStar
    LinearlyStable S p eq.1 eq.2 := by
  exact minimalEquilibrium_linearlyStable_of_belowAll_neumann S p H huStar
    (minimalEquilibrium_belowAllLinearCriticalThresholds_of_chi_lt_paperCriticalSensitivity
      S p H huStar hχ)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma minimalEquilibrium_linearlyUnstable_of_aboveSome_neumann
    (S : SpectralData) (p : CM2Params) {uStar : ℝ}
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ :
      AboveSomeLinearCriticalThreshold S p
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2) :
    let eq := minimalEquilibrium p uStar
    LinearlyUnstable S p eq.1 eq.2 := by
  dsimp
  exact hχ.linearlyUnstable H huStar
    (minimalEquilibrium_snd_pos p huStar).le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma minimalEquilibrium_linearlyUnstable_of_paperCriticalSensitivity_lt_chi_neumann
    (S : SpectralData) (p : CM2Params) {uStar : ℝ}
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ :
      paperCriticalSensitivity S p
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2 < p.χ₀) :
    let eq := minimalEquilibrium p uStar
    LinearlyUnstable S p eq.1 eq.2 := by
  have habove :
      AboveSomeLinearCriticalThreshold S p
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2 :=
    AboveSomeLinearCriticalThreshold_of_paperCriticalSensitivity_lt_chi
      S p H hχ huStar
      (minimalEquilibrium_snd_pos p huStar).le
  exact minimalEquilibrium_linearlyUnstable_of_aboveSome_neumann
    S p H huStar habove
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma Paper3ConstantsUsesCriticalSpectrum.chiCritical_positiveEquilibrium
    {D : BoundedDomainData} {S : SpectralData} {p : CM2Params}
    {C : Paper3Constants D p}
    (hC : Paper3ConstantsUsesCriticalSpectrum S p C)
    (ha : 0 < p.a) (hb : 0 < p.b) :
    C.chiCritical (positiveEquilibrium p ⟨ha, hb⟩).1 =
      paperCriticalSensitivity S p
        (positiveEquilibrium p ⟨ha, hb⟩).1
        (positiveEquilibrium p ⟨ha, hb⟩).2 := by
  dsimp [positiveEquilibrium]
  exact hC ((p.a / p.b) ^ (1 / p.α))
    (positiveEquilibrium_fst_pos p ⟨ha, hb⟩)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma Paper3ConstantsUsesCriticalSpectrum.chiCritical_minimalEquilibrium
    {D : BoundedDomainData} {S : SpectralData} {p : CM2Params}
    {C : Paper3Constants D p} {uStar : ℝ}
    (hC : Paper3ConstantsUsesCriticalSpectrum S p C)
    (huStar : 0 < uStar) :
    C.chiCritical uStar =
      paperCriticalSensitivity S p
        (minimalEquilibrium p uStar).1
        (minimalEquilibrium p uStar).2 := by
  dsimp [minimalEquilibrium]
  exact hC uStar huStar
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma Paper3ConstantsUsesCriticalSpectrum.positiveEquilibrium_linearlyStable
    {D : BoundedDomainData} {S : SpectralData} {p : CM2Params}
    {C : Paper3Constants D p}
    (hC : Paper3ConstantsUsesCriticalSpectrum S p C)
    (H : HasNeumannSpectrum S) (ha : 0 < p.a) (hb : 0 < p.b)
    (hχ : p.χ₀ < C.chiCritical (positiveEquilibrium p ⟨ha, hb⟩).1) :
    LinearlyStable S p
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2 := by
  exact
    positiveEquilibrium_linearlyStable_of_chi_lt_paperCriticalSensitivity_neumann
      S p H ha hb
      (by
        simpa [hC.chiCritical_positiveEquilibrium ha hb] using hχ)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma Paper3ConstantsUsesCriticalSpectrum.positiveEquilibrium_linearlyUnstable
    {D : BoundedDomainData} {S : SpectralData} {p : CM2Params}
    {C : Paper3Constants D p}
    (hC : Paper3ConstantsUsesCriticalSpectrum S p C)
    (H : HasNeumannSpectrum S) (ha : 0 < p.a) (hb : 0 < p.b)
    (hχ : C.chiCritical (positiveEquilibrium p ⟨ha, hb⟩).1 < p.χ₀) :
    LinearlyUnstable S p
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2 := by
  exact
    positiveEquilibrium_linearlyUnstable_of_paperCriticalSensitivity_lt_chi_neumann
      S p H ha hb
      (by
        simpa [hC.chiCritical_positiveEquilibrium ha hb] using hχ)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma Paper3ConstantsUsesCriticalSpectrum.minimalEquilibrium_linearlyStable
    {D : BoundedDomainData} {S : SpectralData} {p : CM2Params}
    {C : Paper3Constants D p} {uStar : ℝ}
    (hC : Paper3ConstantsUsesCriticalSpectrum S p C)
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ : p.χ₀ < C.chiCritical uStar) :
    LinearlyStable S p
      (minimalEquilibrium p uStar).1
      (minimalEquilibrium p uStar).2 := by
  exact
    minimalEquilibrium_linearlyStable_of_chi_lt_paperCriticalSensitivity_neumann
      S p H huStar
      (by
        simpa [hC.chiCritical_minimalEquilibrium huStar] using hχ)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma Paper3ConstantsUsesCriticalSpectrum.minimalEquilibrium_linearlyUnstable
    {D : BoundedDomainData} {S : SpectralData} {p : CM2Params}
    {C : Paper3Constants D p} {uStar : ℝ}
    (hC : Paper3ConstantsUsesCriticalSpectrum S p C)
    (H : HasNeumannSpectrum S) (huStar : 0 < uStar)
    (hχ : C.chiCritical uStar < p.χ₀) :
    LinearlyUnstable S p
      (minimalEquilibrium p uStar).1
      (minimalEquilibrium p uStar).2 := by
  exact
    minimalEquilibrium_linearlyUnstable_of_paperCriticalSensitivity_lt_chi_neumann
      S p H huStar
      (by
        simpa [hC.chiCritical_minimalEquilibrium huStar] using hχ)
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The mass-parametrized equilibrium is a constant PDE equilibrium when the
reaction coefficients vanish. -/
theorem paper3ConstantEquilibrium_minimal
    (p : CM2Params) (ha : p.a = 0) (hb : p.b = 0)
    (uStar : ℝ) (huStar : 0 < uStar) :
    Paper3ConstantEquilibrium p
      (minimalEquilibrium p uStar).1
      (minimalEquilibrium p uStar).2 := by
  exact
    { u_pos := by simpa [minimalEquilibrium] using huStar
      v_nonneg := (minimalEquilibrium_snd_pos p huStar).le
      reaction_eq_zero :=
        minimalEquilibrium_reaction_zero_of_a_b_zero p uStar ha hb
      elliptic_relation := minimalEquilibrium_elliptic_relation p uStar }
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Constructor for the four branches of the eventual Theorem 2.2 variant. -/
theorem Theorem_2_2_EventualExponentialStability.of_parts
    {D : BoundedDomainData} {p : CM2Params} {S : SpectralData}
    {N : StabilityNorms D} {C : Paper3Constants D p}
    (hpos_stable : ∀ (ha : 0 < p.a) (hb : 0 < p.b),
      let eq := positiveEquilibrium p ⟨ha, hb⟩
      p.χ₀ < C.chiCritical eq.1 →
        LinearlyStable S p eq.1 eq.2 ∧
        ∃ δ > 0, ∃ A > 0, ∃ rate > 0, ∃ t₀ > 0,
          ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
            SupCloseToConstant D u₀ eq.1 δ →
              ∃ u v : ℝ → D.Point → ℝ,
                IsPaper2GlobalClassicalSolution D p u v ∧
                InitialTrace D u₀ u ∧
                EventualExponentialC1ConvergenceWith
                  D N u v eq.1 eq.2 A rate t₀)
    (hpos_unstable : ∀ (ha : 0 < p.a) (hb : 0 < p.b),
      let eq := positiveEquilibrium p ⟨ha, hb⟩
      C.chiCritical eq.1 < p.χ₀ →
        LinearlyUnstable S p eq.1 eq.2)
    (hmin_stable : p.a = 0 → p.b = 0 →
      ∀ uStar > 0,
        let eq := minimalEquilibrium p uStar
        p.χ₀ < C.chiCritical uStar →
          LinearlyStable S p eq.1 eq.2 ∧
          ∃ δ > 0, ∃ A > 0, ∃ rate > 0, ∃ t₀ > 0,
            ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
              SupCloseToConstant D u₀ eq.1 δ →
              D.integral u₀ = D.volume * uStar →
                ∃ u v : ℝ → D.Point → ℝ,
                  IsPaper2GlobalClassicalSolution D p u v ∧
                  InitialTrace D u₀ u ∧
                  EventualExponentialC1ConvergenceWith
                    D N u v eq.1 eq.2 A rate t₀)
    (hmin_unstable : p.a = 0 → p.b = 0 →
      ∀ uStar > 0,
        let eq := minimalEquilibrium p uStar
        C.chiCritical uStar < p.χ₀ →
          LinearlyUnstable S p eq.1 eq.2) :
    Theorem_2_2_EventualExponentialStability D p S N C :=
  ⟨hpos_stable, hpos_unstable, hmin_stable, hmin_unstable⟩
end
end Chemotaxis.Paper3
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
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The Neumann endpoint contribution vanishes when `f` genuinely satisfies the
Neumann boundary condition (one-sided derivative `0` at both endpoints). -/
theorem intervalDomain_neumannBoundaryTerm_eq_zero
    (test f : intervalDomain.Point → ℝ)
    (hNeuR : intervalDomain.normalDeriv f intervalDomainRightEndpoint = 0)
    (hNeuL : intervalDomain.normalDeriv f intervalDomainLeftEndpoint = 0) :
    intervalDomainNeumannBoundaryTerm test f = 0 := by
  unfold intervalDomainNeumannBoundaryTerm
  rw [hNeuR, hNeuL]
  ring
end Chemotaxis.Paper2.IntervalDomainEnergyStep
end
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A finite family of strictly negative nonzero modes admits a uniform
positive gap. -/
 theorem finite_nonzero_uniform_gap
    (f : ℕ → ℝ) (hneg : ∀ n : ℕ, n ≠ 0 → f n < 0) :
    ∀ N : ℕ, ∃ rate > 0, ∀ n : ℕ, n < N → n ≠ 0 → f n ≤ -rate := by
  intro N
  induction N with
  | zero =>
      exact ⟨1, one_pos, by intro n hn; omega⟩
  | succ N ih =>
      rcases ih with ⟨rate, hrate, hfinite⟩
      by_cases hN0 : N = 0
      · refine ⟨rate, hrate, ?_⟩
        intro n hn hne
        have hn0 : n = 0 := by omega
        exact False.elim (hne hn0)
      · let nextRate : ℝ := min rate (-f N)
        have hnext : 0 < nextRate := by
          exact lt_min hrate (neg_pos.mpr (hneg N hN0))
        refine ⟨nextRate, hnext, ?_⟩
        intro n hn hne
        have hnle : n ≤ N := Nat.lt_succ_iff.mp hn
        rcases eq_or_lt_of_le hnle with hEq | hlt
        · subst n
          have hle : nextRate ≤ -f N := min_le_right _ _
          linarith
        · have hmode := hfinite n hlt hne
          have hle : nextRate ≤ rate := min_le_left _ _
          linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Modewise stability on the unit interval yields a positive uniform gap on
all nonzero modes.  This is the new linear extraction needed by the nonlinear
Duhamel argument. -/
theorem unitIntervalLinearMassSpectralGap_of_linearlyStable
    (p : CM2Params) {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hstable : LinearlyStable unitIntervalNeumannSpectrum p uStar vStar) :
    ∃ rate > 0,
      UnitIntervalLinearMassSpectralGap p uStar vStar rate := by
  let A : ℝ :=
    p.χ₀ * p.ν * p.γ * uStar ^ (p.m + p.γ - 1) /
      (1 + vStar) ^ p.β
  have hpiSqPos : 0 < Real.pi ^ 2 :=
    sq_pos_of_ne_zero (ne_of_gt Real.pi_pos)
  obtain ⟨N, hN⟩ := exists_nat_gt ((|A| + 1) / (Real.pi ^ 2))
  have hAN : |A| + 1 < (N : ℝ) * Real.pi ^ 2 := by
    exact (div_lt_iff₀ hpiSqPos).mp hN
  have hNpos : 0 < N := by
    by_contra hnot
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos hnot
    subst N
    norm_num at hAN
    linarith [abs_nonneg A]
  have htail :
      ∀ n : ℕ, N ≤ n →
        unitIntervalLinearizedGrowth p uStar vStar n ≤ -1 := by
    intro n hn
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hNnMul :
        (N : ℝ) * Real.pi ^ 2 ≤ (n : ℝ) * Real.pi ^ 2 :=
      mul_le_mul_of_nonneg_right hNn hpiSqPos.le
    have hAn : |A| + 1 < (n : ℝ) * Real.pi ^ 2 :=
      lt_of_lt_of_le hAN hNnMul
    have hn1 : (1 : ℝ) ≤ n := by
      exact_mod_cast (Nat.succ_le_of_lt (lt_of_lt_of_le hNpos hn))
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hsqpi :
        (n : ℝ) * Real.pi ^ 2 ≤ (n : ℝ) ^ 2 * Real.pi ^ 2 :=
      mul_le_mul_of_nonneg_right hnsq hpiSqPos.le
    have hlambda : |A| + 1 ≤ unitIntervalNeumannSpectrum.eigenvalue n := by
      dsimp [unitIntervalNeumannSpectrum]
      exact (le_of_lt hAn).trans hsqpi
    have hsigma :=
      sigma_le_neg_lambda_add_abs_chemMultiplier p (uStar := uStar) heq.v_nonneg
        (unitIntervalNeumannSpectrum_hasNeumannSpectrum.eigenvalue_nonneg n)
    change unitIntervalLinearizedGrowth p uStar vStar n ≤ -1
    change sigma p uStar vStar
      (unitIntervalNeumannSpectrum.eigenvalue n) ≤ -1
    change |A| + 1 ≤ unitIntervalNeumannSpectrum.eigenvalue n at hlambda
    change sigma p uStar vStar
      (unitIntervalNeumannSpectrum.eigenvalue n) ≤
        -unitIntervalNeumannSpectrum.eigenvalue n + |A| at hsigma
    linarith
  rcases finite_nonzero_uniform_gap
      (unitIntervalLinearizedGrowth p uStar vStar) hstable N with
    ⟨finiteRate, hfiniteRate, hfinite⟩
  let rate : ℝ := min finiteRate 1
  have hrate : 0 < rate := lt_min hfiniteRate one_pos
  refine ⟨rate, hrate, hrate, ?_⟩
  intro n hn0
  by_cases hnN : n < N
  · have hmode := hfinite n hnN hn0
    have hrle : rate ≤ finiteRate := min_le_left _ _
    linarith
  · have hmode := htail n (Nat.le_of_not_gt hnN)
    have hrle : rate ≤ 1 := min_le_right _ _
    linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- In the positive-logistic branch, adding the zero-mode damping `a*alpha`
to the extracted nonzero gap yields a full spectral gap. -/
theorem unitIntervalLinearSpectralGap_of_linearlyStable_of_a_pos
    (p : CM2Params) {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hstable : LinearlyStable unitIntervalNeumannSpectrum p uStar vStar)
    (ha : 0 < p.a) :
    ∃ rate > 0, UnitIntervalLinearSpectralGap p uStar vStar rate := by
  rcases unitIntervalLinearMassSpectralGap_of_linearlyStable p heq hstable with
    ⟨nonzeroRate, hnonzeroRate, hnonzeroGap⟩
  let rate : ℝ := min nonzeroRate (p.a * p.α)
  have hdamp : 0 < p.a * p.α := mul_pos ha p.hα
  have hrate : 0 < rate := lt_min hnonzeroRate hdamp
  refine ⟨rate, hrate, hrate, ?_⟩
  intro n
  by_cases hn0 : n = 0
  · subst n
    have hrle : rate ≤ p.a * p.α := min_le_right _ _
    simpa [unitIntervalLinearizedGrowth, unitIntervalNeumannSpectrum, sigma]
      using (neg_le_neg hrle)
  · have hmode := hnonzeroGap.2 n hn0
    have hrle : rate ≤ nonzeroRate := min_le_left _ _
    linarith
end
end Chemotaxis.Paper3
end

section
open MeasureTheory Set
open scoped Topology Interval
namespace Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalDomain
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Genuine spatial Neumann integration by parts** discharging the `hIBP`
frontier.  Given the `C²`-up-to-boundary regularity of the lifted interval
functions (right-derivatives in the interior, continuity of `lift test` and of
`deriv (lift f)` on `[0,1]`, interval-integrable derivatives) and the boundary
identification of `deriv (lift f)` at the endpoints with the genuine one-sided
`intervalDomainNormalDeriv`, the spatial integration-by-parts identity holds:

  `∫₀¹ test·Δf = intervalDomainNeumannBoundaryTerm test f − ∫₀¹ test'·f'`. -/
theorem intervalDomain_spatial_integrationByParts_identity
    (test f : intervalDomain.Point → ℝ)
    (htest_cont : ContinuousOn (intervalDomainLift test) (Set.Icc 0 1))
    (hf1_cont : ContinuousOn (deriv (intervalDomainLift f)) (Set.Icc 0 1))
    (htest_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (intervalDomainLift test)
        (deriv (intervalDomainLift test) x) (Set.Ioi x) x)
    (hf_deriv2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (deriv (intervalDomainLift f))
        (deriv (deriv (intervalDomainLift f)) x) (Set.Ioi x) x)
    (htest1_int :
      IntervalIntegrable (deriv (intervalDomainLift test)) volume 0 1)
    (hf2_int :
      IntervalIntegrable (deriv (deriv (intervalDomainLift f))) volume 0 1)
    (hbdryR :
      deriv (intervalDomainLift f) 1 =
        intervalDomain.normalDeriv f intervalDomainRightEndpoint)
    (hbdryL :
      deriv (intervalDomainLift f) 0 =
        intervalDomain.normalDeriv f intervalDomainLeftEndpoint) :
    intervalDomain.integral (fun x => test x * intervalDomain.laplacian f x) =
      intervalDomainNeumannBoundaryTerm test f -
        intervalDomainDerivativePairIntegral test f := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le h01
  -- Mathlib integration by parts (right-derivative form).
  have hIBP :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
      (u := intervalDomainLift test) (v := deriv (intervalDomainLift f))
      (u' := deriv (intervalDomainLift test))
      (v' := deriv (deriv (intervalDomainLift f)))
      (a := 0) (b := 1)
      (by rw [huIcc]; exact htest_cont)
      (by rw [huIcc]; exact hf1_cont)
      (by rw [min_eq_left h01, max_eq_right h01]; exact htest_deriv)
      (by rw [min_eq_left h01, max_eq_right h01]; exact hf_deriv2)
      htest1_int hf2_int
  -- LHS bridge: the domain integral of `test·Δf` is the parametric integral.
  have hLHS :
      intervalDomain.integral (fun x => test x * intervalDomain.laplacian f x) =
        ∫ y in (0 : ℝ)..1,
          intervalDomainLift test y * deriv (deriv (intervalDomainLift f)) y := by
    change intervalDomainIntegral (fun x => test x * intervalDomainLaplacian f x) = _
    unfold intervalDomainIntegral
    refine intervalIntegral.integral_congr ?_
    intro y hy
    have hy' : y ∈ Set.Icc (0 : ℝ) 1 := huIcc ▸ hy
    simp only [intervalDomainLift, intervalDomainLaplacian, dif_pos hy']
  -- Boundary bridge: the IBP boundary term is `intervalDomainNeumannBoundaryTerm`.
  have e1 : intervalDomainLift test 1 = test intervalDomainRightEndpoint := by
    simp only [intervalDomainLift,
      dif_pos (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)]
    rfl
  have e0 : intervalDomainLift test 0 = test intervalDomainLeftEndpoint := by
    simp only [intervalDomainLift,
      dif_pos (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)]
    rfl
  have hbdry :
      intervalDomainLift test 1 * deriv (intervalDomainLift f) 1 -
          intervalDomainLift test 0 * deriv (intervalDomainLift f) 0 =
        intervalDomainNeumannBoundaryTerm test f := by
    unfold intervalDomainNeumannBoundaryTerm
    rw [hbdryR, hbdryL, e1, e0]
  -- Pair bridge: the remaining integral is the derivative-pair dissipation.
  have hPair :
      (∫ x in (0 : ℝ)..1,
          deriv (intervalDomainLift test) x * deriv (intervalDomainLift f) x) =
        intervalDomainDerivativePairIntegral test f := rfl
  rw [hLHS, hIBP, hbdry, hPair]
end Chemotaxis.Paper2.IntervalDomainEnergyStep
end

section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
@[simp] theorem intervalDomainMSectorialStabilityNorms_c1Distance
    (f g : intervalDomainM.Point → ℝ) :
    intervalDomainMSectorialStabilityNorms.c1Distance f g =
      intervalDomainSectorialC1Distance f g := rfl
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalFullKernelRegularity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The lift of a pointwise product is the product of the lifts (everywhere on
`ℝ`). -/
theorem intervalDomainLift_mul (f g : intervalDomain.Point → ℝ) (y : ℝ) :
    intervalDomainLift (fun x => f x * g x) y
      = intervalDomainLift f y * intervalDomainLift g y := by
  unfold intervalDomainLift
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [hy]
end
end Chemotaxis.Paper2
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
theorem intervalDomainPowerDeriv_integral_eq_timeTerm
    (q : ℝ) (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) :
    (∫ y in (0 : ℝ)..1, intervalDomainPowerDeriv q u t y) =
      intervalDomain.integral
        (fun x => q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x) := by
  change _ = intervalDomainIntegral _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le (zero_le_one)] at hy
  have hlift : ∀ r : ℝ, intervalDomainLift (u r) y = u r ⟨y, hy⟩ := by
    intro r; simp [intervalDomainLift, hy]
  unfold intervalDomainPowerDeriv
  rw [hlift t, show (fun r : ℝ => intervalDomainLift (u r) y) =
      (fun r : ℝ => u r ⟨y, hy⟩) from funext hlift]
  simp [intervalDomain, intervalDomainLift, hy]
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainPowerTimeTerm_eq_scaled_weighted
    (q t : ℝ) (u : ℝ → intervalDomain.Point → ℝ)
    (hpos : ∀ x : intervalDomain.Point, 0 < u t x) :
    intervalDomain.integral
        (fun x => q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x) =
      q * intervalDomain.integral (intervalDomainLpEnergyWeightedTimeTerm q u t) := by
  change intervalDomainIntegral _ = q * intervalDomainIntegral _
  unfold intervalDomainIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le (zero_le_one)] at hy
  let x : intervalDomain.Point := ⟨y, hy⟩
  have hL : intervalDomainLift
      (fun z => q * (u t z) ^ (q - 1) * intervalDomain.timeDeriv u t z) y =
      q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x := by
    simp [intervalDomainLift, hy, x]
  have hR : intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm q u t) y =
      intervalDomainLpEnergyWeightedTimeTerm q u t x := by
    simp [intervalDomainLift, hy, x]
  have hpow : (u t x) ^ (q - 2) * u t x = (u t x) ^ (q - 1) := by
    calc
      (u t x) ^ (q - 2) * u t x
          = (u t x) ^ (q - 2) * (u t x) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
      _ = (u t x) ^ ((q - 2) + 1) := by
            rw [← Real.rpow_add (hpos x)]
      _ = (u t x) ^ (q - 1) := by ring_nf
  calc
    intervalDomainLift
        (fun z => q * (u t z) ^ (q - 1) * intervalDomain.timeDeriv u t z) y
        = q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x := hL
    _ = q * intervalDomainLpEnergyWeightedTimeTerm q u t x := by
        unfold intervalDomainLpEnergyWeightedTimeTerm
        rw [abs_of_pos (hpos x), ← hpow]
        ring
    _ = q * intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm q u t) y := by
        rw [hR]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalResolverGradientTransfer
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Open-interior flux integration-by-parts** (the chemotaxis cousin of
`intervalEnergyByParts_open`).  Requires only continuity of `φ, F` on `[0,1]`,
interior `HasDerivAt`, integrability, and the flux endpoint vanishing
`F 0 = F 1 = 0`.  `∫₀¹ φ·F' = − ∫₀¹ φ'·F`. -/
theorem intervalFluxByParts_open
    {φ φ' F F' : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.uIcc (0 : ℝ) 1))
    (hF_cont : ContinuousOn F (Set.uIcc (0 : ℝ) 1))
    (hφ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hF : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x)
    (hφ'int : IntervalIntegrable φ' MeasureTheory.volume 0 1)
    (hF'int : IntervalIntegrable F' MeasureTheory.volume 0 1)
    (hbc0 : F 0 = 0) (hbc1 : F 1 = 0) :
    (∫ x in (0 : ℝ)..1, φ x * F' x) = - ∫ x in (0 : ℝ)..1, φ' x * F x := by
  classical
  have hmm : Set.Ioo (min (0:ℝ) 1) (max 0 1) = Set.Ioo (0:ℝ) 1 := by
    rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1), max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  have hφ_io : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt φ (φ' x) x := by
    rw [hmm]; exact hφ
  have hF_io : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt F (F' x) x := by
    rw [hmm]; exact hF
  have hIBP :
      (∫ x in (0:ℝ)..1, φ x * F' x) =
        φ 1 * F 1 - φ 0 * F 0 - ∫ x in (0:ℝ)..1, φ' x * F x :=
    integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hφ_cont hF_cont hφ_io hF_io hφ'int hF'int
  rw [hIBP, hbc0, hbc1]; ring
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The Lp time chain rule for a faithful `u ^ m` classical solution. -/
theorem lp_energy_hLpTime
    {p : CM2Params} {T q t : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    deriv (fun τ => intervalDomainLpEnergy q u τ) t =
      q * intervalDomain.integral
        (intervalDomainLpEnergyWeightedTimeTerm q u t) := by
  have hplain0 := powerEnergy_hasDerivAt (q := q) hsol ⟨ht0, htT⟩
  have hplain : HasDerivAt (fun s => intervalDomainPowerEnergy q u s)
      (intervalDomain.integral
        (fun x => q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x)) t :=
    hplain0.congr_deriv (intervalDomainPowerDeriv_integral_eq_timeTerm q u t)
  have heq : (fun s => intervalDomainLpEnergy q u s) =ᶠ[𝓝 t]
      fun s => intervalDomainPowerEnergy q u s := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, htT⟩] with s hs
    exact intervalDomainLpEnergy_eq_powerEnergy_of_pos
      (q := q) (u := u) (t := s)
      (fun x => _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol hs.1 hs.2 x)
  have habs := heq.hasDerivAt_iff.mpr hplain
  rw [habs.deriv]
  exact intervalDomainPowerTimeTerm_eq_scaled_weighted q t u
    (fun x => _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT x)
end
end Chemotaxis.Paper2.IntervalDomainM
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
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainLift_laplacian_intervalIntegrable_of_contDiffOn
    {f : intervalDomain.Point → ℝ}
    (hf : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable
      (intervalDomainLift (fun x => intervalDomain.laplacian f x))
      volume 0 1 := by
  have hderiv2 :
      IntervalIntegrable (deriv (deriv (intervalDomainLift f))) volume 0 1 :=
    intervalIntegrable_deriv_deriv_of_contDiffOn_two hf
  refine hderiv2.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  have hne1 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by
    have heq : {y : ℝ | ¬ y ≠ 1} = {(1 : ℝ)} := by
      ext y
      simp
    rw [ae_iff, heq]
    exact Real.volume_singleton
  filter_upwards [hne1] with y hyne hymem
  rw [Set.uIoc_of_le zero_le_one] at hymem
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hymem.1, lt_of_le_of_ne hymem.2 hyne⟩
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hyIoo
  simp only [intervalDomainLift, hyIcc, dif_pos]
  change deriv (fun y => deriv (intervalDomainLift f) y) y =
    intervalDomainLaplacian f ⟨y, hyIcc⟩
  rfl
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomain_integral_abs_sub_le_supNorm
    (f g : intervalDomain.Point → ℝ)
    (hf : IntervalIntegrable (intervalDomainLift f) volume 0 1)
    (hg : IntervalIntegrable (intervalDomainLift g) volume 0 1)
    (hbdd : BddAbove (Set.range (fun x : intervalDomain.Point => |f x - g x|))) :
    |intervalDomain.integral f - intervalDomain.integral g| ≤
      intervalDomain.supNorm (fun x => f x - g x) := by
  classical
  change |intervalDomainIntegral f - intervalDomainIntegral g| ≤
    intervalDomainSupNorm (fun x => f x - g x)
  have hsub :
      intervalDomainIntegral f - intervalDomainIntegral g =
        ∫ y in (0 : ℝ)..1, (intervalDomainLift f y - intervalDomainLift g y) := by
    unfold intervalDomainIntegral
    rw [intervalIntegral.integral_sub hf hg]
  rw [hsub]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1)
    (C := intervalDomainSupNorm (fun x => f x - g x))
    (f := fun y => intervalDomainLift f y - intervalDomainLift g y) (by
      intro y hyu
      rw [Set.uIoc_of_le (zero_le_one)] at hyu
      have hy : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hyu.1, hyu.2⟩
      have hle :
          |f ⟨y, hy⟩ - g ⟨y, hy⟩| ≤
            intervalDomainSupNorm (fun x => f x - g x) := by
        unfold intervalDomainSupNorm
        exact le_csSup hbdd ⟨⟨y, hy⟩, rfl⟩
      simpa [intervalDomainLift, hy, Real.norm_eq_abs] using hle)
  simpa using hnorm
end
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
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem diffusionTest_lift_eq_on_Icc
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    Set.EqOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (fun y => (intervalDomainLift (u t) y) ^ (pExp - 2) *
        intervalDomainLift (u t) y)
      (Set.Icc (0 : ℝ) 1) := by
  intro y hy
  have hpos : 0 < u t (⟨y, hy⟩ : intervalDomain.Point) :=
    _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT ⟨y, hy⟩
  simp [intervalDomainLift, intervalDomainLpDiffusionTest, hy, abs_of_pos hpos]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem diffusionTest_contDiffOn_two
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContDiffOn ℝ 2
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.Icc (0 : ℝ) 1) := by
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have hne : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) y ≠ 0 :=
    fun y hy => ne_of_gt (lift_u_pos_Icc hsol ht0 htT y hy)
  have hpow : ContDiffOn ℝ 2
      (fun y => (intervalDomainLift (u t) y) ^ (pExp - 2)) (Set.Icc 0 1) :=
    hCu.rpow_const_of_ne hne
  exact (hpow.mul hCu).congr (diffusionTest_lift_eq_on_Icc hsol ht0 htT)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem lift_lp_diffusion_intervalIntegrable
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (fun x =>
        intervalDomainLpDiffusionTest pExp u t x *
          intervalDomain.laplacian (u t) x)) volume 0 1 := by
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have htest : ContinuousOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (diffusionTest_contDiffOn_two hsol ht0 htT).continuousOn
  have hlap := intervalDomainLift_laplacian_intervalIntegrable_of_contDiffOn hCu
  rw [show intervalDomainLift (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        intervalDomain.laplacian (u t) x) =
      fun y => intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
        intervalDomainLift (fun x => intervalDomain.laplacian (u t) x) y by
    funext y
    exact intervalDomainLift_mul _ _ y]
  exact hlap.continuousOn_mul htest
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem lift_chemDivM_intervalIntegrable
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (intervalDomainChemotaxisDivM p (u t) (v t)))
      volume 0 1 := by
  have hderiv := deriv_fluxM_intervalIntegrable hsol ht0 htT
  refine hderiv.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  exact Filter.Eventually.of_forall fun y hy => by
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hy.1, hy.2⟩
    simp only [intervalDomainLift, hyIcc, dif_pos]
    rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem lift_lp_chemotaxisM_intervalIntegrable
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (fun x =>
        intervalDomainLpDiffusionTest pExp u t x *
          intervalDomainChemotaxisDivM p (u t) (v t) x)) volume 0 1 := by
  have htest : ContinuousOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (diffusionTest_contDiffOn_two hsol ht0 htT).continuousOn
  have hchem := lift_chemDivM_intervalIntegrable hsol ht0 htT
  rw [show intervalDomainLift (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        intervalDomainChemotaxisDivM p (u t) (v t) x) =
      fun y => intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
        intervalDomainLift (intervalDomainChemotaxisDivM p (u t) (v t)) y by
    funext y
    exact intervalDomainLift_mul _ _ y]
  exact hchem.continuousOn_mul htest
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem lift_reaction_continuousOn
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn
      (intervalDomainLift (fun x =>
        u t x * (p.a - p.b * (u t x) ^ p.α)))
      (Set.uIcc (0 : ℝ) 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have hne : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) y ≠ 0 :=
    fun y hy => ne_of_gt (lift_u_pos_Icc hsol ht0 htT y hy)
  have hpow := hCu.continuousOn.rpow_const
    (p := p.α) (fun y hy => Or.inl (hne y hy))
  have hca : ContinuousOn (fun _ : ℝ => p.a) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const
  have hcb : ContinuousOn (fun _ : ℝ => p.b) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const
  have hcomp : ContinuousOn
      (fun y => intervalDomainLift (u t) y *
        (p.a - p.b * (intervalDomainLift (u t) y) ^ p.α))
      (Set.Icc (0 : ℝ) 1) :=
    hCu.continuousOn.mul (hca.sub (hcb.mul hpow))
  refine hcomp.congr ?_
  intro y hy
  simp [intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem lift_lp_logistic_intervalIntegrable
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (fun x =>
        intervalDomainLpDiffusionTest pExp u t x *
          (u t x * (p.a - p.b * (u t x) ^ p.α)))) volume 0 1 := by
  have htest : ContinuousOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (diffusionTest_contDiffOn_two hsol ht0 htT).continuousOn
  have hreact : IntervalIntegrable
      (intervalDomainLift (fun x =>
        u t x * (p.a - p.b * (u t x) ^ p.α))) volume 0 1 :=
    (lift_reaction_continuousOn hsol ht0 htT).intervalIntegrable
  rw [show intervalDomainLift (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        (u t x * (p.a - p.b * (u t x) ^ p.α))) =
      fun y => intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
        intervalDomainLift (fun x =>
          u t x * (p.a - p.b * (u t x) ^ p.α)) y by
    funext y
    exact intervalDomainLift_mul _ _ y]
  exact hreact.continuousOn_mul htest
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem pdeIntegral
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomain.integral (intervalDomainLpEnergyWeightedTimeTerm pExp u t) =
      intervalDomainLpDiffusionIntegral pExp u t -
        p.χ₀ * lpChemotaxisIntegralM p pExp u v t +
          intervalDomainLpLogisticIntegral p pExp u t := by
  classical
  have hA := lift_lp_diffusion_intervalIntegrable (pExp := pExp) hsol ht0 htT
  have hB := lift_lp_chemotaxisM_intervalIntegrable (pExp := pExp) hsol ht0 htT
  have hC := lift_lp_logistic_intervalIntegrable (pExp := pExp) hsol ht0 htT
  have hAB := hA.sub (hB.const_mul p.χ₀)
  let A : ℝ → ℝ := intervalDomainLift (fun x =>
    intervalDomainLpDiffusionTest pExp u t x * intervalDomain.laplacian (u t) x)
  let B : ℝ → ℝ := intervalDomainLift (fun x =>
    intervalDomainLpDiffusionTest pExp u t x *
      intervalDomainChemotaxisDivM p (u t) (v t) x)
  let C : ℝ → ℝ := intervalDomainLift (fun x =>
    intervalDomainLpDiffusionTest pExp u t x *
      (u t x * (p.a - p.b * (u t x) ^ p.α)))
  have hcomb : (∫ y in (0 : ℝ)..1, A y - p.χ₀ * B y + C y) =
      (∫ y in (0 : ℝ)..1, A y) - p.χ₀ * (∫ y in (0 : ℝ)..1, B y) +
        ∫ y in (0 : ℝ)..1, C y := by
    rw [intervalIntegral.integral_add hAB hC,
      intervalIntegral.integral_sub hA (hB.const_mul p.χ₀),
      intervalIntegral.integral_const_mul]
  unfold intervalDomainLpDiffusionIntegral lpChemotaxisIntegralM
    intervalDomainLpLogisticIntegral
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm pExp u t) y) =
    (∫ y in (0 : ℝ)..1, A y) - p.χ₀ * (∫ y in (0 : ℝ)..1, B y) +
      ∫ y in (0 : ℝ)..1, C y
  rw [← hcomb]
  refine intervalIntegral.integral_congr_ae ?_
  have hne1 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [hne1] with y hyne hy
  rw [Set.uIoc_of_le zero_le_one] at hy
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hy.1, lt_of_le_of_ne hy.2 hyne⟩
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hyIoo
  have hx : (⟨y, hyIcc⟩ : intervalDomain.Point) ∈ intervalDomainM.inside := hyIoo
  have hpde := hsol.2.2.2.2.1 t ⟨y, hyIcc⟩ ht0 htT hx
  have hpde' : intervalDomain.timeDeriv u t ⟨y, hyIcc⟩ =
      intervalDomain.laplacian (u t) ⟨y, hyIcc⟩ -
        p.χ₀ * intervalDomainChemotaxisDivM p (u t) (v t) ⟨y, hyIcc⟩ +
          u t ⟨y, hyIcc⟩ *
            (p.a - p.b * (u t ⟨y, hyIcc⟩) ^ p.α) := hpde
  have hlift : ∀ f : intervalDomain.Point → ℝ,
      intervalDomainLift f y = f ⟨y, hyIcc⟩ := by
    intro f
    simp [intervalDomainLift, hyIcc]
  simp only [hlift]
  unfold intervalDomainLpEnergyWeightedTimeTerm
  rw [hpde']
  have hupos : 0 < u t ⟨y, hyIcc⟩ := _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT ⟨y, hyIcc⟩
  simp [A, B, C, intervalDomainLift, intervalDomainLpDiffusionTest,
    hyIcc, abs_of_pos hupos]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem diffusion_ibp
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpDiffusionIntegral pExp u t =
      intervalDomainNeumannBoundaryTerm
          (intervalDomainLpDiffusionTest pExp u t) (u t) -
        intervalDomainLpDiffusionDissipation pExp u t := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hCu : ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1
  have htestC2 := diffusionTest_contDiffOn_two (pExp := pExp) hsol ht0 htT
  have hd0 := derivWithin_left_zero hsol ht0 htT u (Or.inl rfl)
  have hd1 := derivWithin_right_zero hsol ht0 htT u (Or.inl rfl)
  have htest_cont := htestC2.continuousOn
  have hu1_cont := deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    hCu hd0 hd1
  have htest_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt
        (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
        (deriv (intervalDomainLift
          (intervalDomainLpDiffusionTest pExp u t)) x) (Set.Ioi x) x :=
    fun x hx => (hasDerivAt_of_contDiffOn_two_interior htestC2 hx).hasDerivWithinAt
  have hu_deriv2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (deriv (intervalDomainLift (u t)))
        (deriv (deriv (intervalDomainLift (u t))) x) (Set.Ioi x) x :=
    fun x hx =>
      (hasDerivAt_deriv_of_contDiffOn_two_interior hCu hx).hasDerivWithinAt
  have htest1_int := intervalIntegrable_deriv_of_contDiffOn_two htestC2
  have hu2_int := intervalIntegrable_deriv_deriv_of_contDiffOn_two hCu
  have hbdryR : deriv (intervalDomainLift (u t)) 1 =
      intervalDomain.normalDeriv (u t) intervalDomainRightEndpoint := by
    rw [deriv_intervalDomainLift_eq_zero_at_one (u t)]
    exact (hsol.2.2.2.2.2.2 t intervalDomainRightEndpoint ht0 htT
      rightEndpoint_mem_boundaryM).1.symm
  have hbdryL : deriv (intervalDomainLift (u t)) 0 =
      intervalDomain.normalDeriv (u t) intervalDomainLeftEndpoint := by
    rw [deriv_intervalDomainLift_eq_zero_at_zero (u t)]
    exact (hsol.2.2.2.2.2.2 t intervalDomainLeftEndpoint ht0 htT
      leftEndpoint_mem_boundaryM).1.symm
  exact intervalDomain_spatial_integrationByParts_identity
    (intervalDomainLpDiffusionTest pExp u t) (u t)
    htest_cont hu1_cont htest_deriv hu_deriv2 htest1_int hu2_int hbdryR hbdryL
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem diffusion_test_deriv_eq
    {p : CM2Params} {T t pExp y : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)) y =
      (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) *
        deriv (intervalDomainLift (u t)) y := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hclosed := (hsol.regularity.2.2.2.2.1 t ht).1
  by_cases hy0 : y = 0
  · subst y
    rw [deriv_intervalDomainLift_eq_zero_at_zero (intervalDomainLpDiffusionTest pExp u t),
        hclosed.2.1]
    ring
  by_cases hy1 : y = 1
  · subst y
    rw [deriv_intervalDomainLift_eq_zero_at_one (intervalDomainLpDiffusionTest pExp u t),
        hclosed.2.2]
    ring
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hy.1 (fun h => hy0 h.symm), lt_of_le_of_ne hy.2 hy1⟩
  have hu_has : HasDerivAt (intervalDomainLift (u t))
      (deriv (intervalDomainLift (u t)) y) y :=
    hasDerivAt_of_contDiffOn_two_interior hclosed.1 hyIoo
  have hu_pos : 0 < intervalDomainLift (u t) y :=
    lift_u_pos_Icc hsol ht0 htT y (Set.Ioo_subset_Icc_self hyIoo)
  have hpow0 := hu_has.rpow_const (p := pExp - 1)
    (Or.inl (ne_of_gt hu_pos))
  have hpow : HasDerivAt
      (fun z => (intervalDomainLift (u t) z) ^ (pExp - 1))
      (deriv (intervalDomainLift (u t)) y * (pExp - 1) *
        (intervalDomainLift (u t) y) ^ (pExp - 2)) y := by
    refine hpow0.congr_deriv ?_
    ring_nf
  have heq : intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)
      =ᶠ[𝓝 y] fun z => (intervalDomainLift (u t) z) ^ (pExp - 1) := by
    filter_upwards [Ioo_mem_nhds hyIoo.1 hyIoo.2] with z hz
    have hzIcc := Set.Ioo_subset_Icc_self hz
    have hpos : 0 < u t (⟨z, hzIcc⟩ : intervalDomain.Point) :=
      _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT ⟨z, hzIcc⟩
    simp only [intervalDomainLift, hzIcc, dif_pos, intervalDomainLpDiffusionTest,
      abs_of_pos hpos]
    rw [show pExp - 1 = (pExp - 2) + 1 by ring,
      Real.rpow_add hpos, Real.rpow_one]
  have htest := hpow.congr_of_eventuallyEq heq
  rw [htest.deriv]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem diffusion_dissipation_eq
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpDiffusionDissipation pExp u t =
      (pExp - 1) * intervalDomainLpWeightedGradientDissipation pExp u t := by
  unfold intervalDomainLpDiffusionDissipation intervalDomainDerivativePairIntegral
  unfold intervalDomainLpWeightedGradientDissipation
  change (∫ y in (0 : ℝ)..1, _) = (pExp - 1) * intervalDomainIntegral _
  unfold intervalDomainIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le zero_le_one] at hy
  rw [diffusion_test_deriv_eq (pExp := pExp) hsol ht0 htT hy]
  simp [intervalDomainLift, hy, intervalDomain, intervalDomainGradNorm, sq_abs]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem chemotaxis_ibp
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    -p.χ₀ * lpChemotaxisIntegralM p pExp u v t =
      p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t := by
  let test : ℝ → ℝ :=
    intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)
  let F : ℝ → ℝ := intervalFluxM p (u t) (v t)
  have htestC2 := diffusionTest_contDiffOn_two (pExp := pExp) hsol ht0 htT
  have htest_cont : ContinuousOn test (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact htestC2.continuousOn
  have hF_cont : ContinuousOn F (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (fluxM_contDiffOn_Icc hsol ht0 htT).continuousOn
  have htest_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt test (deriv test x) x := by
    intro x hx
    exact ((htestC2.mono Set.Ioo_subset_Icc_self).differentiableOn
      (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
  have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (deriv F x) x := by
    intro x hx
    exact ((fluxM_contDiffOn_Ioo hsol ht0 htT).differentiableOn
      (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
  have htest_int := intervalIntegrable_deriv_of_contDiffOn_two htestC2
  have hF_int := deriv_fluxM_intervalIntegrable hsol ht0 htT
  obtain ⟨hF0, hF1⟩ := fluxM_endpoint_zero hsol ht0 htT
  have hibp : (∫ y in (0 : ℝ)..1, test y * deriv F y) =
      -∫ y in (0 : ℝ)..1, deriv test y * F y :=
    intervalFluxByParts_open htest_cont hF_cont htest_deriv hF_deriv
      htest_int hF_int hF0 hF1
  have hchem : lpChemotaxisIntegralM p pExp u v t =
      ∫ y in (0 : ℝ)..1, test y * deriv F y := by
    unfold lpChemotaxisIntegralM
    change intervalDomainIntegral _ = _
    unfold intervalDomainIntegral
    refine intervalIntegral.integral_congr ?_
    intro y hy
    rw [Set.uIcc_of_le zero_le_one] at hy
    have hdiv : intervalDomainLift
        (intervalDomainChemotaxisDivM p (u t) (v t)) y = deriv F y := by
      simp only [intervalDomainLift, hy, dif_pos]
      change deriv (fun z =>
        (intervalDomainLift (u t) z) ^ p.m * deriv (intervalDomainLift (v t)) z /
          (1 + intervalDomainLift (v t) z) ^ p.β) y = deriv F y
      rfl
    calc
      intervalDomainLift (fun x => intervalDomainLpDiffusionTest pExp u t x *
          intervalDomainChemotaxisDivM p (u t) (v t) x) y =
        intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
          intervalDomainLift (intervalDomainChemotaxisDivM p (u t) (v t)) y :=
        intervalDomainLift_mul _ _ y
      _ = test y * deriv F y := by rw [hdiv]
  have hcross : (∫ y in (0 : ℝ)..1, deriv test y * F y) =
      (pExp - 1) * lpSignedCrossIntegralM p pExp u v t := by
    unfold lpSignedCrossIntegralM
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hy
    rw [show deriv test y =
        (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) *
          deriv (intervalDomainLift (u t)) y by
      dsimp [test]
      exact diffusion_test_deriv_eq (pExp := pExp) hsol ht0 htT hy]
    have hu := lift_u_pos_Icc hsol ht0 htT y hy
    have hpowers : (intervalDomainLift (u t) y) ^ (pExp - 2) *
        (intervalDomainLift (u t) y) ^ p.m =
          (intervalDomainLift (u t) y) ^ (pExp + p.m - 2) := by
      rw [← Real.rpow_add hu]
      congr 1
      ring
    dsimp [F, intervalFluxM]
    calc
      (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) *
          deriv (intervalDomainLift (u t)) y *
          ((intervalDomainLift (u t) y) ^ p.m *
            deriv (intervalDomainLift (v t)) y /
              (1 + intervalDomainLift (v t) y) ^ p.β) =
        (pExp - 1) *
          ((intervalDomainLift (u t) y) ^ (pExp - 2) *
            (intervalDomainLift (u t) y) ^ p.m) *
          deriv (intervalDomainLift (u t)) y *
          deriv (intervalDomainLift (v t)) y /
            (1 + intervalDomainLift (v t) y) ^ p.β := by ring
      _ = (pExp - 1) *
          ((intervalDomainLift (u t) y) ^ (pExp + p.m - 2) *
            deriv (intervalDomainLift (u t)) y *
            deriv (intervalDomainLift (v t)) y /
              (1 + intervalDomainLift (v t) y) ^ p.β) := by
        rw [hpowers]
        ring
  rw [hchem, hibp, hcross]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem logistic_exact
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpLogisticIntegral p pExp u t =
      p.a * intervalDomain.integral (fun x => (u t x) ^ pExp) -
        p.b * intervalDomain.integral (fun x => (u t x) ^ (pExp + p.α)) := by
  have hleft := lift_lp_logistic_intervalIntegrable (pExp := pExp) hsol ht0 htT
  have hpowp : IntervalIntegrable
      (fun y => (intervalDomainLift (u t) y) ^ pExp) volume 0 1 :=
    by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1.continuousOn.rpow_const
        (p := pExp)
        (fun y hy => Or.inl (ne_of_gt (lift_u_pos_Icc hsol ht0 htT y hy)))
  have hpowhigh : IntervalIntegrable
      (fun y => (intervalDomainLift (u t) y) ^ (pExp + p.α)) volume 0 1 :=
    by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1.continuousOn.rpow_const
        (p := pExp + p.α)
        (fun y hy => Or.inl (ne_of_gt (lift_u_pos_Icc hsol ht0 htT y hy)))
  have hpLift :
      (∫ y in (0 : ℝ)..1,
        intervalDomainLift (fun x => (u t x) ^ pExp) y) =
      ∫ y in (0 : ℝ)..1, (intervalDomainLift (u t) y) ^ pExp := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hy
    simp [intervalDomainLift, hy]
  have hhighLift :
      (∫ y in (0 : ℝ)..1,
        intervalDomainLift (fun x => (u t x) ^ (pExp + p.α)) y) =
      ∫ y in (0 : ℝ)..1, (intervalDomainLift (u t) y) ^ (pExp + p.α) := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hy
    simp [intervalDomainLift, hy]
  unfold intervalDomainLpLogisticIntegral
  change (∫ y in (0 : ℝ)..1, intervalDomainLift (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        (u t x * (p.a - p.b * (u t x) ^ p.α))) y) =
    p.a * (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x => (u t x) ^ pExp) y) -
      p.b * (∫ y in (0 : ℝ)..1,
        intervalDomainLift (fun x => (u t x) ^ (pExp + p.α)) y)
  rw [hpLift, hhighLift]
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hpowp.const_mul p.a)
      (hpowhigh.const_mul p.b)]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le zero_le_one] at hy
  simp only [intervalDomainLift, hy, dif_pos, intervalDomainLpDiffusionTest,
    abs_of_pos (_root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT ⟨y, hy⟩)]
  have halg (U : ℝ) (hUpos : 0 < U) :
      U ^ (pExp - 2) * U * (U * (p.a - p.b * U ^ p.α)) =
        p.a * U ^ pExp - p.b * U ^ (pExp + p.α) := by
    have hmul1 : U ^ (pExp - 2) * U = U ^ (pExp - 1) := by
      calc
        U ^ (pExp - 2) * U = U ^ (pExp - 2) * U ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = U ^ ((pExp - 2) + 1) := by rw [Real.rpow_add hUpos]
        _ = U ^ (pExp - 1) := by congr 1; ring
    have h1 : U ^ (pExp - 2) * U * U = U ^ pExp := by
      calc
        U ^ (pExp - 2) * U * U = U ^ (pExp - 1) * U := by rw [hmul1]
        _ = U ^ (pExp - 1) * U ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = U ^ ((pExp - 1) + 1) := by rw [Real.rpow_add hUpos]
        _ = U ^ pExp := by congr 1; ring
    have h2 : U ^ pExp * U ^ p.α = U ^ (pExp + p.α) := by
      rw [← Real.rpow_add hUpos]
    rw [show U ^ (pExp - 2) * U * (U * (p.a - p.b * U ^ p.α)) =
        (U ^ (pExp - 2) * U * U) * (p.a - p.b * U ^ p.α) by ring,
      h1]
    calc
      U ^ pExp * (p.a - p.b * U ^ p.α) =
          p.a * U ^ pExp - p.b * (U ^ pExp * U ^ p.α) := by ring
      _ = p.a * U ^ pExp - p.b * U ^ (pExp + p.α) := by rw [h2]
  exact halg _ (_root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Exact weighted Lp identity for the published general-`m` equation. -/
theorem weightedLpEnergy_identity
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hpExp : pExp ≠ 0)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    (1 / pExp) * deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
        (pExp - 1) * intervalDomainLpWeightedGradientDissipation pExp u t +
        p.b * intervalDomain.integral (fun x => (u t x) ^ (pExp + p.α)) =
      p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t +
        p.a * intervalDomain.integral (fun x => (u t x) ^ pExp) := by
  have htime := lp_energy_hLpTime (q := pExp) hsol ht0 htT
  have hpde := pdeIntegral (pExp := pExp) hsol ht0 htT
  have hibp := diffusion_ibp (pExp := pExp) hsol ht0 htT
  have hdiff := diffusion_dissipation_eq (pExp := pExp) hsol ht0 htT
  have hchem := chemotaxis_ibp (pExp := pExp) hsol ht0 htT
  have hlog := logistic_exact (pExp := pExp) hsol ht0 htT
  have hNeuR : intervalDomain.normalDeriv (u t) intervalDomainRightEndpoint = 0 :=
    (hsol.2.2.2.2.2.2 t intervalDomainRightEndpoint ht0 htT
      rightEndpoint_mem_boundaryM).1
  have hNeuL : intervalDomain.normalDeriv (u t) intervalDomainLeftEndpoint = 0 :=
    (hsol.2.2.2.2.2.2 t intervalDomainLeftEndpoint ht0 htT
      leftEndpoint_mem_boundaryM).1
  have hboundary : intervalDomainNeumannBoundaryTerm
      (intervalDomainLpDiffusionTest pExp u t) (u t) = 0 :=
    intervalDomain_neumannBoundaryTerm_eq_zero _ _ hNeuR hNeuL
  have hscaled : (1 / pExp) *
      deriv (fun τ => intervalDomainLpEnergy pExp u τ) t =
        intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm pExp u t) := by
    rw [htime]
    field_simp [hpExp]
  rw [hscaled, hpde, hibp, hboundary, zero_sub, hdiff, hlog]
  calc
    -((pExp - 1) * intervalDomainLpWeightedGradientDissipation pExp u t) -
          p.χ₀ * lpChemotaxisIntegralM p pExp u v t +
          (p.a * intervalDomain.integral (fun x => (u t x) ^ pExp) -
            p.b * intervalDomain.integral (fun x => (u t x) ^ (pExp + p.α))) +
          (pExp - 1) * intervalDomainLpWeightedGradientDissipation pExp u t +
          p.b * intervalDomain.integral (fun x => (u t x) ^ (pExp + p.α)) =
        -p.χ₀ * lpChemotaxisIntegralM p pExp u v t +
          p.a * intervalDomain.integral (fun x => (u t x) ^ pExp) := by ring
    _ = p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t +
          p.a * intervalDomain.integral (fun x => (u t x) ^ pExp) := by
      rw [hchem]
end
end Chemotaxis.Paper2.IntervalDomainM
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
theorem powerEnergy_one_eq_mass
    (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) :
    intervalDomainPowerEnergy 1 u t = intervalDomain.integral (u t) := by
  unfold intervalDomainPowerEnergy intervalDomain intervalDomainIntegral
  apply intervalIntegral.integral_congr
  intro y hy
  simp only [Real.rpow_one]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The mass is genuinely differentiable at every positive interior time. -/
theorem mass_hasDerivAt
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    HasDerivAt (fun τ => intervalDomain.integral (u τ))
      (deriv (fun τ => intervalDomain.integral (u τ)) t) t := by
  have hpow := powerEnergy_hasDerivAt (q := (1 : ℝ)) hsol ⟨ht0, htT⟩
  have hfun : (fun τ => intervalDomainPowerEnergy 1 u τ) =
      fun τ => intervalDomain.integral (u τ) := by
    funext τ
    exact powerEnergy_one_eq_mass u τ
  rw [hfun] at hpow
  exact hpow.differentiableAt.hasDerivAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Exact mass ODE for the faithful `u^m` flux. -/
theorem mass_derivative_eq_logistic
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    deriv (fun τ => intervalDomain.integral (u τ)) t =
      p.a * intervalDomain.integral (u t) -
        p.b * intervalDomain.integral (fun x => (u t x) ^ (1 + p.α)) := by
  have henergy := weightedLpEnergy_identity
    (p := p) (T := T) (t := t) (pExp := (1 : ℝ))
    (u := u) (v := v) (by norm_num) hsol ht0 htT
  have hfun : (fun τ => intervalDomainLpEnergy 1 u τ) =ᶠ[𝓝 t]
      fun τ => intervalDomain.integral (u τ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, htT⟩] with τ hτ
    unfold intervalDomainLpEnergy intervalDomain intervalDomainIntegral
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le zero_le_one] at hy
    have hpos : 0 < u τ ⟨y, hy⟩ := _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol hτ.1 hτ.2 ⟨y, hy⟩
    simp [intervalDomainLift, hy, abs_of_pos hpos]
  rw [hfun.deriv_eq] at henergy
  simp only [one_div, sub_self, zero_mul, add_zero,
    Real.rpow_one] at henergy
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem lift_continuousOn_Icc_of_continuous
    {f : intervalDomainPoint → ℝ} (hf : Continuous f) :
    ContinuousOn (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Set.Icc (0 : ℝ) 1).domRestrict (intervalDomainLift f) = f := by
    funext ⟨y, hy⟩
    simp only [Set.domRestrict_apply, intervalDomainLift]
    split_ifs
    exact congr_arg f (Subtype.ext rfl)
  rw [heq]
  exact hf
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The initial sup-norm trace implies convergence of the mass to its initial
value. -/
theorem mass_tendsto_initial
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t < δ → t < T →
      |intervalDomain.integral (u t) - intervalDomain.integral u₀| < ε := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := htrace ε hε
  refine ⟨δ, hδ_pos, ?_⟩
  intro t ht0 htδ htT
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hu_cont := solution_lift_continuousOn_Icc hsol ht
  have hu₀_adm :
      BddAbove (Set.range (fun x : intervalDomainPoint => |u₀ x|)) ∧
        Continuous u₀ := by
    simpa [intervalDomainM] using hu₀.admissible
  have hu0_cont := lift_continuousOn_Icc_of_continuous hu₀_adm.2
  have hu_int : IntervalIntegrable (intervalDomainLift (u t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hu_cont
  have hu0_int : IntervalIntegrable (intervalDomainLift u₀) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hu0_cont
  have hbdd_diff := bddAbove_range_abs_diff_of_bddAbove
    (solution_slice_abs_bddAbove hsol ht) hu₀_adm.1
  have hle := Chemotaxis.Paper2.intervalDomain_integral_abs_sub_le_supNorm
    (f := u t) (g := u₀) hu_int hu0_int hbdd_diff
  exact lt_of_le_of_lt hle (by
    simpa [intervalDomainM, intervalDomain] using hδ t ht0 htδ)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem mass_le_initial_of_a_eq_b_eq_zero
    {p : CM2Params} {T t : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (ha : p.a = 0) (hb : p.b = 0)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomain.integral (u t) ≤ intervalDomain.integral u₀ := by
  let M : ℝ → ℝ := fun s => intervalDomain.integral (u s)
  have hdiff : DifferentiableOn ℝ M (Set.Ioo (0 : ℝ) T) := by
    intro s hs
    exact (mass_hasDerivAt hsol hs.1 hs.2).differentiableAt.differentiableWithinAt
  have hderiv_zero : ∀ s ∈ Set.Ioo (0 : ℝ) T, deriv M s = 0 := by
    intro s hs
    simpa [M, ha, hb] using mass_derivative_eq_logistic hsol hs.1 hs.2
  have hconst : ∀ s₁ ∈ Set.Ioo (0 : ℝ) T, ∀ s₂ ∈ Set.Ioo (0 : ℝ) T,
      M s₁ = M s₂ := fun s₁ hs₁ s₂ hs₂ =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      hdiff hderiv_zero hs₁ hs₂
  have hinit := mass_tendsto_initial hu₀ hsol htrace
  have hlt : ∀ ε > 0, M t < intervalDomain.integral u₀ + ε := by
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := hinit ε hε
    let s := min (δ / 2) (T / 2)
    have hs0 : 0 < s := lt_min (by linarith) (by linarith [hsol.T_pos])
    have hsδ : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hsT : s < T := lt_of_le_of_lt (min_le_right _ _) (by linarith [hsol.T_pos])
    rw [hconst t ⟨ht0, htT⟩ s ⟨hs0, hsT⟩]
    have habs := hδ s hs0 hsδ hsT
    linarith [(abs_sub_lt_iff.mp habs).1]
  by_contra hnot
  push Not at hnot
  have hε : 0 < M t - intervalDomain.integral u₀ := by linarith
  linarith [hlt _ hε]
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
open Chemotaxis.IntervalSemigroupComposition (cosineCoeffs_semigroup cosineCoeffs_semigroup_abs_le
  cosineCoeffs_unitIntervalCosineHeatValue)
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
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMPiecewiseClassical
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The splice of two faithful general-`m` classical solutions agreeing on
the overlap is classical on every horizon covered by the restarted branch. -/
theorem piecewiseClassicalWorksM
    (p : CM2Params)
    {T₁ T₂ τ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hτ : 0 < τ) (hτT₁ : τ < T₁)
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomainM p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomainM p T₂ u₂ v₂)
    (hovU : ∀ s, τ < s → s < T₁ → ∀ x, u₁ s x = u₂ (s - τ) x)
    (hovV : ∀ s, τ < s → s < T₁ → ∀ x, v₁ s x = v₂ (s - τ) x)
    {T' : ℝ} (hT' : 0 < T') (hT'le : T' ≤ τ + T₂) :
    IsPaper2ClassicalSolution intervalDomainM p T'
      (fun t x => if t < T₁ then u₁ t x else u₂ (t - τ) x)
      (fun t x => if t < T₁ then v₁ t x else v₂ (t - τ) x) := by
  exact splice_isClassical p hT₁ hT₂ hτ hτT₁ hsol₁ hsol₂ hovU hovV
    (fun _ _ => rfl) (fun _ _ => rfl) hT' hT'le
end Chemotaxis.Paper2.IntervalDomainMPiecewiseClassical
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator conjugateDuhamel_sup_bound conjugateDuhamel_diff_sup_bound)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem chemFluxMLipschitzConstant_nonneg
    (p : CM2Params) {c M : ℝ} (hc : 0 < c) (hcM : c ≤ M) :
    0 ≤ chemFluxMLipschitzConstant p c M := by
  have hM : 0 ≤ M := hc.le.trans hcM
  have hLm : 0 ≤ powerLip p.m c M := powerLip_nonneg p.hm hc hcM
  have hLγ : 0 ≤ powerLip p.γ c M := powerLip_nonneg p.hγ hc hcM
  unfold chemFluxMLipschitzConstant
  have hBG : 0 ≤ Real.sqrt (∑' k : ℕ,
      (intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ)) := by
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))
  have hLG : 0 ≤ Real.sqrt (∑' k : ℕ,
      (intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * powerLip p.γ c M)) := by
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg p.hν.le hLγ))
  have hLR : 0 ≤ Real.sqrt (∑' k : ℕ,
      (intervalNeumannResolverWeight p k) ^ 2) *
        (2 * (p.ν * powerLip p.γ c M)) := by
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg p.hν.le hLγ))
  exact add_nonneg
    (add_nonneg (mul_nonneg hLm hBG)
      (mul_nonneg (Real.rpow_nonneg hM _) hLG))
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg hM _) hBG) p.hβ) hLR)
end Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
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
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM chemFluxMLifted_uncurry_measurable)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_eq
    {a h r : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hr : r ∈ Icc (0 : ℝ) h) :
    classicalRestartTrajectoryM a h u r = u (a + r) := by
  funext x
  simp [classicalRestartTrajectoryM, restartTimeClamp_eq_self hr]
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
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Set Real
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem paper3FluxExpansionPowerFactor_one_le (p : CM2Params) (uStar : ℝ) :
    1 ≤ paper3FluxExpansionPowerFactor p uStar := by
  exact le_max_left _ _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem paper3FluxExpansionPowerCeiling_pos
    (p : CM2Params) {uStar : ℝ} (huStar : 0 < uStar) :
    0 < paper3FluxExpansionPowerCeiling p uStar := by
  unfold paper3FluxExpansionPowerCeiling
  have hR : 0 ≤ 3 * uStar / 2 := by positivity
  linarith [Real.rpow_nonneg hR p.m]
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalDuhamelIntegrability (continuousOn_aestronglyMeasurable_intervalMeasure
  intervalFullSemigroupOperator_diff_Linfty_of_integrable)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM)
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The concrete initial sup-norm trace controls every point of a faithful
general-`m` classical slice. -/
theorem intervalDomainM_initialTrace_pointwise_abs_lt_of_classical
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hu₀b : BddAbove (Set.range (fun x : intervalDomainPoint => |u₀ x|)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ →
      ∀ x : intervalDomainPoint, |u t x - u₀ x| < ε := by
  obtain ⟨δtrace, hδtrace, hsmall⟩ := htrace.eventually_small hε
  refine ⟨min δtrace T, lt_min hδtrace hsol.T_pos, ?_⟩
  intro t ht htδ x
  have httrace : t < δtrace := htδ.trans_le (min_le_left _ _)
  have htT : t < T := htδ.trans_le (min_le_right _ _)
  have hbdd := bddAbove_range_abs_diff_of_bddAbove
    (solution_slice_abs_bddAbove hsol ⟨ht, htT⟩) hu₀b
  have hsup : intervalDomainSupNorm (fun y => u t y - u₀ y) < ε := by
    simpa [intervalDomainM] using hsmall t ht httrace
  exact (le_csSup hbdd ⟨x, rfl⟩).trans_lt hsup
end Chemotaxis.Paper2.IntervalDomainM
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
namespace Chemotaxis.Paper3
open MeasureTheory Filter Set Topology
open Chemotaxis.IntervalDomain (intervalMeasure intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel weightedHeatHessConst)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFlux_div_lipschitz_with_massLip chemFluxMLifted_abs_le_of_pos_slice
  chemFluxMLifted_uncurry_measurable chemFluxMLifted_integrable_of_pos_slice
  chemFluxMLifted_continuousOn_Icc_of_pos_slice chemFluxMLifted_endpoint_zero
  chemFluxMLifted_endpoint_one)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The already-explicit faithful mild Holder constant is nonnegative under
the natural parameter restrictions. -/
theorem conjugateMildMHolderConstant_nonneg
    (p : CM2Params) {M T theta tau : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (htheta0 : 0 < theta) (htheta1 : theta < 1) (htau : 0 < tau) :
    0 ≤ conjugateMildMHolderConstant p M T theta tau := by
  let base : ℝ := (2 : ℝ) ^ (1 - theta) * gradSmoothingConst ^ theta
  let CL : ℝ := M * (p.a + p.b * M ^ p.α)
  let CQ : ℝ := M ^ p.m * (Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ)))
  let gbase : ℝ := (2 : ℝ) ^ (1 - theta) *
    ((5 * Real.sqrt 2 / 2) ^ theta *
      heatGradientLinftyLinftyConstant ^ (1 - theta))
  let UB_L : ℝ := T ^ (-(theta / 2) + 1) / (-(theta / 2) + 1)
  let UB_Q : ℝ := T ^ (-((1 + theta) / 2) + 1) /
    (-((1 + theta) / 2) + 1)
  have hbase : 0 ≤ base := by
    dsimp [base]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg gradSmoothingConst_nonneg _)
  have hCL : 0 ≤ CL := by
    dsimp [CL]
    exact mul_nonneg hM
      (add_nonneg p.ha (mul_nonneg p.hb (Real.rpow_nonneg hM _)))
  have hCQ : 0 ≤ CQ := by
    dsimp [CQ]
    exact mul_nonneg (Real.rpow_nonneg hM _)
      (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num)
          (mul_nonneg p.hν.le (Real.rpow_nonneg hM _))))
  have hgbase : 0 ≤ gbase := by
    dsimp [gbase]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg heatGradientLinftyLinftyConstant_nonneg _))
  have hUBL : 0 ≤ UB_L := by
    dsimp [UB_L]
    exact div_nonneg (Real.rpow_nonneg hT _) (by linarith)
  have hUBQ : 0 ≤ UB_Q := by
    dsimp [UB_Q]
    exact div_nonneg (Real.rpow_nonneg hT _) (by linarith)
  unfold conjugateMildMHolderConstant
  dsimp only
  exact add_nonneg
    (add_nonneg
      (mul_nonneg (mul_nonneg hbase hM)
        (Real.rpow_nonneg htau.le _))
      (mul_nonneg (abs_nonneg _)
        (mul_nonneg (mul_nonneg hgbase hCQ) hUBQ)))
    (mul_nonneg (mul_nonneg hbase hCL) hUBL)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3ChemFluxMPositiveTimeHolderConstant_nonneg
    (p : CM2Params) {c M T theta tau : ℝ}
    (hc : 0 < c) (hcM : c ≤ M) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (htheta0 : 0 < theta) (hthetaHalf : theta < 1 / 2)
    (htau : 0 < tau) :
    0 ≤ paper3ChemFluxMPositiveTimeHolderConstant
      p c M T theta tau := by
  have htheta1 : theta < 1 := by linarith
  let Hu := conjugateMildMHolderConstant p M T theta tau
  let G := Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ))
  let Hg := (2 : ℝ) ^ (1 - theta) *
      Real.sqrt (∑' k : ℕ,
        (Chemotaxis.IntervalResolverWeakBounds.intervalNeumannResolverGradHolderWeight
          p theta k) ^ 2) * (2 * (p.ν * M ^ p.γ))
  let Lm := powerLip p.m c M
  let A := M ^ p.m
  have hHu : 0 ≤ Hu := by
    simpa [Hu] using conjugateMildMHolderConstant_nonneg
      p hM hT htheta0 htheta1 htau
  have hG : 0 ≤ G := by
    dsimp [G]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))
  have hHg : 0 ≤ Hg := by
    dsimp [Hg]
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))
  have hLm : 0 ≤ Lm := by
    dsimp [Lm]
    exact powerLip_nonneg p.hm hc hcM
  have hA : 0 ≤ A := by
    dsimp [A]
    exact Real.rpow_nonneg hM _
  unfold paper3ChemFluxMPositiveTimeHolderConstant
  dsimp only
  exact add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg hLm hHu) hG)
      (mul_nonneg hA hHg))
    (mul_nonneg (mul_nonneg (mul_nonneg hA hG) p.hβ) hG)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3ChemDuhamelMDerivPositiveTimeConstant_nonneg
    (p : CM2Params) {c M T theta tau : ℝ}
    (hc : 0 < c) (hcM : c ≤ M) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (htheta0 : 0 < theta) (hthetaHalf : theta < 1 / 2)
    (htau : 0 < tau) :
    0 ≤ paper3ChemDuhamelMDerivPositiveTimeConstant
      p c M T theta tau := by
  let CQ := M ^ p.m * (Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ)))
  let HQ := paper3ChemFluxMPositiveTimeHolderConstant
    p c M T theta (tau / 2)
  let Cmix := 5 * Real.sqrt 2 / 2
  let Clate := 2 * HQ * weightedHeatHessConst theta
  have hCQ : 0 ≤ CQ := by
    dsimp [CQ]
    exact mul_nonneg (Real.rpow_nonneg hM _)
      (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num)
          (mul_nonneg p.hν.le (Real.rpow_nonneg hM _))))
  have hHQ : 0 ≤ HQ := by
    simpa [HQ] using paper3ChemFluxMPositiveTimeHolderConstant_nonneg
      p hc hcM hM hT htheta0 hthetaHalf
        (by positivity : 0 < tau / 2)
  have hCmix : 0 ≤ Cmix := by dsimp [Cmix]; positivity
  have hClate : 0 ≤ Clate := by
    dsimp [Clate]
    exact mul_nonneg (mul_nonneg (by norm_num) hHQ)
      (Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst_nonneg theta)
  unfold paper3ChemDuhamelMDerivPositiveTimeConstant
  dsimp only
  exact add_nonneg
    (mul_nonneg
      (mul_nonneg (mul_nonneg hCmix
        (Real.rpow_nonneg (by positivity : 0 ≤ tau / 2) _)) hCQ) hT)
    (mul_nonneg hClate
      (div_nonneg (Real.rpow_nonneg hT _) (by linarith)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3MildMDerivPositiveTimeConstant_nonneg
    (p : CM2Params) {c M T tau : ℝ}
    (hc : 0 < c) (hcM : c ≤ M) (hM : 0 ≤ M)
    (hT : 0 ≤ T) (htau : 0 < tau) :
    0 ≤ paper3MildMDerivPositiveTimeConstant p c M T tau := by
  let Cchem := paper3ChemDuhamelMDerivPositiveTimeConstant
    p c M T (1 / 4) tau
  let Cinit := heatGradientLinftyLinftyConstant *
    tau ^ (-(1 / 2) : ℝ) * M
  let CL := M * (p.a + p.b * M ^ p.α)
  let Creact := heatGradientLinftyLinftyConstant *
    (2 * Real.sqrt T) * CL
  have hCchem : 0 ≤ Cchem := by
    simpa [Cchem] using paper3ChemDuhamelMDerivPositiveTimeConstant_nonneg
      p hc hcM hM hT (by norm_num) (by norm_num) htau
  have hCinit : 0 ≤ Cinit := by
    dsimp [Cinit]
    exact mul_nonneg
      (mul_nonneg heatGradientLinftyLinftyConstant_nonneg
        (Real.rpow_nonneg htau.le _)) hM
  have hCL : 0 ≤ CL := by
    dsimp [CL]
    exact mul_nonneg hM
      (add_nonneg p.ha (mul_nonneg p.hb (Real.rpow_nonneg hM _)))
  have hCreact : 0 ≤ Creact := by
    dsimp [Creact]
    exact mul_nonneg
      (mul_nonneg heatGradientLinftyLinftyConstant_nonneg
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg T))) hCL
  unfold paper3MildMDerivPositiveTimeConstant
  dsimp only
  exact add_nonneg (add_nonneg hCinit
    (mul_nonneg (abs_nonneg _) hCchem)) hCreact
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3ChemFluxMDerivPositiveTimeConstant_nonneg
    (p : CM2Params) {c M T tau : ℝ}
    (hc : 0 < c) (hcM : c ≤ M) (hM : 0 ≤ M)
    (hT : 0 ≤ T) (htau : 0 < tau) :
    0 ≤ paper3ChemFluxMDerivPositiveTimeConstant p c M T tau := by
  let CU := paper3MildMDerivPositiveTimeConstant p c M T tau
  let G0 := Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ))
  let L0 := Chemotaxis.IntervalResolverWeakBounds.resolverWeakLapBound p M
  let Lm := powerLip p.m c M
  let A := M ^ p.m
  have hCU : 0 ≤ CU := by
    simpa [CU] using paper3MildMDerivPositiveTimeConstant_nonneg
      p hc hcM hM hT htau
  have hG0 : 0 ≤ G0 := by
    dsimp [G0]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))
  have hL0 : 0 ≤ L0 := by
    dsimp [L0, Chemotaxis.IntervalResolverWeakBounds.resolverWeakLapBound,
      Chemotaxis.IntervalResolverWeakBounds.resolverWeakValueBound]
    exact add_nonneg
      (mul_nonneg p.hμ.le
        (mul_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg (by norm_num)
            (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))))
      (mul_nonneg p.hν.le (Real.rpow_nonneg hM _))
  have hLm : 0 ≤ Lm := by
    dsimp [Lm]
    exact powerLip_nonneg p.hm hc hcM
  have hA : 0 ≤ A := by
    dsimp [A]
    exact Real.rpow_nonneg hM _
  unfold paper3ChemFluxMDerivPositiveTimeConstant
  dsimp only
  exact add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg hLm hCU) hG0)
      (mul_nonneg hA hL0))
    (mul_nonneg (mul_nonneg (mul_nonneg hA hG0) p.hβ) hG0)
end
end Chemotaxis.Paper3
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
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.PDE
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainMWeakSupConeFloor_pos
    {uStar : ℝ} (huStar : 0 < uStar) :
    0 < intervalDomainMWeakSupConeFloor uStar := by
  simp [intervalDomainMWeakSupConeFloor]
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainMWeakSupConeFloor_le_ceiling
    {uStar : ℝ} (huStar : 0 < uStar) :
    intervalDomainMWeakSupConeFloor uStar ≤
      intervalDomainMWeakSupConeCeiling uStar := by
  simp [intervalDomainMWeakSupConeFloor,
    intervalDomainMWeakSupConeCeiling]
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainMWeakSupChemLipschitzConstant_nonneg
    (p : CM2Params) {uStar : ℝ} (huStar : 0 < uStar) :
    0 ≤ intervalDomainMWeakSupChemLipschitzConstant p uStar := by
  exact chemFluxMLipschitzConstant_nonneg p
    (intervalDomainMWeakSupConeFloor_pos huStar)
    (intervalDomainMWeakSupConeFloor_le_ceiling huStar)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful fixed-tube contraction coefficient is monotone in time. -/
theorem intervalDomainMWeakSupContractionCoefficient_mono
    (p : CM2Params) {uStar CL T S : ℝ}
    (huStar : 0 < uStar) (hCL : 0 ≤ CL) (hTS : T ≤ S) :
    intervalDomainMWeakSupContractionCoefficient p uStar CL T ≤
      intervalDomainMWeakSupContractionCoefficient p uStar CL S := by
  have hCQ : 0 ≤ intervalDomainMWeakSupChemLipschitzConstant p uStar :=
    intervalDomainMWeakSupChemLipschitzConstant_nonneg p huStar
  have hsqrt : Real.sqrt T ≤ Real.sqrt S := Real.sqrt_le_sqrt hTS
  unfold intervalDomainMWeakSupContractionCoefficient
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hCQ
    apply mul_le_mul_of_nonneg_left _ heatGradientLinftyLinftyConstant_nonneg
    exact mul_le_mul_of_nonneg_left hsqrt (by norm_num)
  · exact mul_le_mul_of_nonneg_right hTS hCL
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A datum-independent faithful contraction window. -/
theorem exists_intervalDomainMWeakSupContractionWindow
    (p : CM2Params) {uStar : ℝ} (huStar : 0 < uStar) :
    ∃ T > 0, ∃ CL > 0,
      (∀ r s : ℝ,
        |r| ≤ intervalDomainMWeakSupConeCeiling uStar →
        |s| ≤ intervalDomainMWeakSupConeCeiling uStar →
        |r * (p.a - p.b * r ^ p.α) -
          s * (p.a - p.b * s ^ p.α)| ≤ CL * |r - s|) ∧
      intervalDomainMWeakSupContractionCoefficient p uStar CL T < 1 / 4 := by
  let CQ := intervalDomainMWeakSupChemLipschitzConstant p uStar
  have hM : 0 < intervalDomainMWeakSupConeCeiling uStar := by
    dsimp [intervalDomainMWeakSupConeCeiling]
    linarith
  obtain ⟨CL, hCL, hCLlip⟩ :=
    Chemotaxis.IntervalDomainExistence.intervalLogisticSource_lipschitz p hM
  let A := |p.χ₀| * heatGradientLinftyLinftyConstant * 2 * CQ
  have hCQ : 0 ≤ CQ := by
    simpa [CQ] using
      intervalDomainMWeakSupChemLipschitzConstant_nonneg p huStar
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (abs_nonneg _)
          heatGradientLinftyLinftyConstant_nonneg)
        (by norm_num)) hCQ
  obtain ⟨T, hT, hsmall⟩ :=
    exists_small_contraction_time_target hA hCL.le
      (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨T, hT, CL, hCL, hCLlip, ?_⟩
  have heq : intervalDomainMWeakSupContractionCoefficient p uStar CL T =
      A * Real.sqrt T + CL * T := by
    dsimp [intervalDomainMWeakSupContractionCoefficient, A, CQ]
    ring
  rw [heq]
  simpa [mul_comm] using hsmall
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful contraction window may be placed below any positive horizon. -/
theorem exists_intervalDomainMWeakSupContractionWindow_lt
    (p : CM2Params) {uStar H : ℝ} (huStar : 0 < uStar) (hH : 0 < H) :
    ∃ T > 0, T < H ∧ ∃ CL > 0,
      (∀ r s : ℝ,
        |r| ≤ intervalDomainMWeakSupConeCeiling uStar →
        |s| ≤ intervalDomainMWeakSupConeCeiling uStar →
        |r * (p.a - p.b * r ^ p.α) -
          s * (p.a - p.b * s ^ p.α)| ≤ CL * |r - s|) ∧
      intervalDomainMWeakSupContractionCoefficient p uStar CL T < 1 / 4 := by
  obtain ⟨S, hS, CL, hCL, hCLlip, hcontract⟩ :=
    exists_intervalDomainMWeakSupContractionWindow p huStar
  let T := min S (H / 2)
  have hT : 0 < T := by
    dsimp [T]
    exact lt_min hS (by linarith)
  have hTS : T ≤ S := by dsimp [T]; exact min_le_left _ _
  have hTH : T < H := by
    have : T ≤ H / 2 := by dsimp [T]; exact min_le_right _ _
    linarith
  refine ⟨T, hT, hTH, CL, hCL, hCLlip, ?_⟩
  exact lt_of_le_of_lt
    (intervalDomainMWeakSupContractionCoefficient_mono
      p huStar hCL.le hTS) hcontract
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Global faithful-orbit wrapper around the finite-horizon theorem. -/
theorem intervalDomainMWeakSupRestartWindowData_of_contraction
    (p : CM2Params) {uStar vStar T CL delta : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hT : 0 < T) (hCL : 0 < CL)
    (hCLlip : ∀ r s : ℝ,
      |r| ≤ intervalDomainMWeakSupConeCeiling uStar →
      |s| ≤ intervalDomainMWeakSupConeCeiling uStar →
      |r * (p.a - p.b * r ^ p.α) -
        s * (p.a - p.b * s ^ p.α)| ≤ CL * |r - s|)
    (hcontract :
      intervalDomainMWeakSupContractionCoefficient p uStar CL T < 1 / 4)
    (hdelta : 0 < delta) (hdeltaStar : delta ≤ uStar / 16)
    {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hclose : SupCloseToConstant intervalDomainM u₀ uStar delta)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    Nonempty (IntervalDomainMWeakSupRestartWindowData
      p uStar T delta u) := by
  let H : ℝ := 2 * T + 1
  have hH : 0 < H := by dsimp [H]; linarith
  have hHT : 5 * T / 4 < H := by dsimp [H]; linarith
  exact intervalDomainMWeakSupRestartWindowData_of_contraction_of_solution
    p heq hT hCL hCLlip hcontract hdelta hdeltaStar hu₀ hclose
      (hglobal H hH) hHT htrace
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Uniform faithful general-`m` weak-sup restart window, with lifespan chosen
only from the equation and the equilibrium. -/
theorem exists_intervalDomainMWeakSupRestartWindow
    (p : CM2Params) {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    ∃ T > 0, ∀ delta, 0 < delta → delta ≤ uStar / 16 →
      ∀ u₀ : intervalDomainPoint → ℝ,
        PositiveInitialDatum intervalDomainM u₀ →
        SupCloseToConstant intervalDomainM u₀ uStar delta →
        ∀ u v : ℝ → intervalDomainPoint → ℝ,
          IsPaper2GlobalClassicalSolution intervalDomainM p u v →
          InitialTrace intervalDomainM u₀ u →
          Nonempty (IntervalDomainMWeakSupRestartWindowData
            p uStar T delta u) := by
  obtain ⟨T, hT, CL, hCL, hCLlip, hcontract⟩ :=
    exists_intervalDomainMWeakSupContractionWindow p heq.u_pos
  refine ⟨T, hT, ?_⟩
  intro delta hdelta hdeltaStar u₀ hu₀ hclose u v hglobal htrace
  exact intervalDomainMWeakSupRestartWindowData_of_contraction
    p heq hT hCL hCLlip hcontract hdelta hdeltaStar
      hu₀ hclose hglobal htrace
end
end Chemotaxis.Paper3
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
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM positiveFloorPicardDataM_exists_uniform
  conjugateMildSolutionDataM_of_picardData)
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
/-- The same local construction has a lifespan depending only on a prescribed
positive strip.  This is the form needed by continuation. -/
theorem intervalDomainM_thresholdLocalExistence_positiveStrip_allExponents
    (p : CM2Params) :
    ∀ M c : ℝ, 0 < M → 0 < c → ∃ δ : ℝ, 0 < δ ∧
      ∀ w : intervalDomainPoint → ℝ,
        Continuous w →
        (∀ x, |w x| ≤ M) →
        (∀ x, c ≤ w x) →
        ∃ u v,
          IsPaper2ClassicalSolution intervalDomainM p δ u v ∧
          InitialTrace intervalDomainM w u := by
  intro M c hM hc
  obtain ⟨δ, hδ, hfactory⟩ :=
    positiveFloorPicardDataM_exists_uniform p M c hc
  refine ⟨δ, hδ, ?_⟩
  intro w hw hbound hfloor
  obtain ⟨P, hPT⟩ := hfactory w hw hbound hfloor
  let D := conjugateMildSolutionDataM_of_picardData hw P
  have H := intervalDomainM_classicalSolution_of_mildData p hw D
  have hDT : D.T = δ := by
    change P.T = δ
    exact hPT
  subst δ
  exact ⟨D.u,
    Chemotaxis.IntervalCoupledRegularityBootstrap.coupledChemicalConcentration p D.u,
    H⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Autonomy of the faithful general-`m` equation under a positive time
shift. -/
theorem classicalSolution_timeShiftM
    {p : CM2Params} {T τ : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hτ0 : 0 < τ) (hτT : τ < T) :
    IsPaper2ClassicalSolution intervalDomainM p (T - τ)
      (fun t x => u (t + τ) x) (fun t x => v (t + τ) x) := by
  obtain ⟨_, hreg, hposu, hposv, hpdeu, hpdev, hneu⟩ := hsol
  refine IsPaper2ClassicalSolution.of_components (by linarith)
    (Chemotaxis.Paper2.TimeShift.regularityTimeShiftWorks hreg hτ0 hτT)
    ?_ ?_ ?_ ?_ ?_
  · intro t x ht0 htT
    exact hposu (t + τ) x (by linarith) (by linarith)
  · intro t x ht0 htT
    exact hposv (t + τ) x (by linarith) (by linarith)
  · intro t x ht0 htT hx
    have hpde := hpdeu (t + τ) x (by linarith) (by linarith) hx
    simp only [intervalDomainM] at hpde ⊢
    change deriv (fun s => u (s + τ) x) t = _
    rw [deriv_comp_add_const (f := fun s => u s x) (a := τ) t]
    exact hpde
  · intro t x ht0 htT hx
    exact hpdev (t + τ) x (by linarith) (by linarith) hx
  · intro t x ht0 htT hx
    exact hneu (t + τ) x (by linarith) (by linarith) hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Every positive-time slice of a faithful solution is a paper-positive
datum. -/
theorem classicalSolution_slice_paperPositiveInitialDatumM
    {p : CM2Params} {T τ : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    PaperPositiveInitialDatum intervalDomainM (u τ) := by
  have hcontOn :=
    Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol hτ
  have hcont : Continuous (u τ) := by
    have hcomp := hcontOn.comp_continuous continuous_subtype_val
      (fun x : intervalDomainPoint => x.2)
    exact hcomp.congr (fun x => by simp [Function.comp, intervalDomainLift])
  have hbdd :=
    Chemotaxis.Paper2.IntervalDomainM.solution_slice_abs_bddAbove hsol hτ
  refine ⟨⟨by exact hbdd, hcont⟩, ?_⟩
  have : CompactSpace intervalDomainPoint :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hne : (Set.univ : Set intervalDomainPoint).Nonempty :=
    ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, Set.mem_univ _⟩
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_univ.exists_isMinOn hne hcont.continuousOn
  exact ⟨u τ x₀, hsol.u_pos_prime hτ.1 hτ.2,
    fun x => hx₀ (Set.mem_univ x)⟩
end Chemotaxis.Paper2.IntervalDomainMContinuation
end
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM_pos
    (p : CM2Params) (sigma : ℝ) {uStar : ℝ} (huStar : 0 < uStar) :
    0 < intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar := by
  unfold intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM
  apply lt_min
  · exact intervalDomainX2SigmaLocalNemytskiiRadius_pos huStar
  · apply one_div_pos.mpr
    exact mul_pos
      (lt_of_lt_of_le zero_lt_one
        (paper3FluxExpansionPowerFactor_one_le p uStar))
      (intervalDomainX2SigmaC1Envelope_pos sigma)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainX2SigmaUniformNemytskiiConstantGeneralM_pos
    (p : CM2Params) (sigma uStar vStar : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    0 < intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
      p sigma uStar vStar heq := by
  let Csignal := paper3UniformSignalStrongConstant p uStar heq.u_pos
  let Klog := paper3UniformLogisticTaylorConstant p heq
  have hC : 0 < Csignal := by
    simpa [Csignal] using
      paper3UniformSignalStrongConstant_pos p uStar heq.u_pos
  have hKlog : 0 < Klog := by
    simpa [Klog] using paper3UniformLogisticTaylorConstant_pos p heq
  have hU : 0 ≤ paper3FluxExpansionPowerCeiling p uStar := by
    exact (paper3FluxExpansionPowerCeiling_pos p heq.u_pos).le
  have hflux : 0 ≤ paper3FluxExpansionL2ConstantGeneralM
      p uStar vStar Csignal := by
    unfold paper3FluxExpansionL2ConstantGeneralM
    dsimp only
    have hCq : 0 ≤ 2 * p.β * Csignal :=
      mul_nonneg (mul_nonneg (by norm_num) p.hβ) hC.le
    have hK0 : 0 ≤
        |paper3SensitivityFactor p.β vStar| * Csignal +
          |paper3SensitivityFactor p.β vStar| * Csignal +
          (2 * p.β * Csignal) * (2 * Csignal) +
          paper3FluxExpansionPowerCeiling p uStar * (2 * p.β * Csignal) *
            (2 * Csignal) := by
      positivity
    positivity
  have hQ : 0 ≤ paper3FluxExpansionFullQuadraticConstantGeneralM
      p uStar vStar Csignal Klog := by
    unfold paper3FluxExpansionFullQuadraticConstantGeneralM
    positivity
  unfold intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
  dsimp only
  exact mul_pos
    (mul_pos (by linarith)
      (lt_of_lt_of_le zero_lt_one
        (paper3FluxExpansionPowerFactor_one_le p uStar)))
    (sq_pos_of_pos (intervalDomainX2SigmaC1Envelope_pos sigma))
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted)
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3WeakWindowNonlinearL2ConstantGeneralM_nonneg
    (p : CM2Params) {uStar vStar T : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar) (hT : 0 < T) :
    0 ≤ paper3WeakWindowNonlinearL2ConstantGeneralM p uStar vStar T heq := by
  let c := intervalDomainMWeakSupConeFloor uStar
  let M := intervalDomainMWeakSupConeCeiling uStar
  let Cflux := paper3ChemFluxMDerivPositiveTimeConstant p c M T (T / 2)
  let Csignal := paper3UniformSignalStrongConstant p uStar heq.u_pos
  let qlin := uStar ^ p.m * paper3SensitivityFactor p.β vStar
  let Kchem := |p.χ₀| * (Cflux + |qlin| * Csignal)
  let Klog := paper3UniformLogisticTaylorConstant p heq
  have hM : 0 ≤ M := by
    dsimp [M, intervalDomainMWeakSupConeCeiling]
    linarith [heq.u_pos]
  have hc : 0 < c := by
    simpa [c] using intervalDomainMWeakSupConeFloor_pos heq.u_pos
  have hcM : c ≤ M := by
    simpa [c, M] using
      intervalDomainMWeakSupConeFloor_le_ceiling heq.u_pos
  have hCflux : 0 ≤ Cflux := by
    simpa [Cflux, c, M] using paper3ChemFluxMDerivPositiveTimeConstant_nonneg
      p hc hcM hM hT.le (by linarith : 0 < T / 2)
  have hCsignal : 0 ≤ Csignal := by
    simpa [Csignal] using
      (paper3UniformSignalStrongConstant_pos p uStar heq.u_pos).le
  have hKchem : 0 ≤ Kchem := by
    dsimp [Kchem]
    positivity
  have hKlog : 0 ≤ Klog := by
    simpa [Klog] using
      (paper3UniformLogisticTaylorConstant_pos p heq).le
  unfold paper3WeakWindowNonlinearL2ConstantGeneralM
  dsimp only
  positivity
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainMContinuation
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- A bounded faithful branch with a uniform positive floor can be continued
past its current horizon for every positive exponent `m`. -/
theorem reachablePastM_of_bounded_and_uniform_floor
    (p : CM2Params)
    {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀)
    {T : ℝ} (hT : 0 < T)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hbdd : IsPaper2BoundedBefore intervalDomainM T u)
    (hfloor : ∃ c : ℝ, 0 < c ∧
      ∀ t, 0 < t → t < T → ∀ x, c ≤ u t x) :
    ReachablePastM p u₀ T := by
  obtain ⟨c, hc, hpersist⟩ := hfloor
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨B₀, hB₀⟩ := hu₀.admissible.1
  obtain ⟨eta, heta, hetau₀⟩ := hu₀.floor
  let c' : ℝ := min c eta
  have hc' : 0 < c' := lt_min hc heta
  let M : ℝ := max (max B B₀) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hu₀_bound : ∀ x, |u₀ x| ≤ M := by
    intro x
    exact (hB₀ (Set.mem_range_self x)).trans
      ((le_max_right B B₀).trans (le_max_left _ _))
  have hu₀_floor : ∀ x, c' ≤ u₀ x := fun x =>
    (min_le_right c eta).trans (hetau₀ x)
  have hslice_bound : ∀ t, 0 < t → t < T → ∀ x, |u t x| ≤ M := by
    intro t ht0 htT x
    have habs : |u t x| ≤ intervalDomainSupNorm (u t) :=
      le_csSup
        (Chemotaxis.Paper2.IntervalDomainM.solution_slice_abs_bddAbove
          hsol ⟨ht0, htT⟩)
        ⟨x, rfl⟩
    exact (habs.trans (hB t ht0 htT)).trans
      ((le_max_left B B₀).trans (le_max_left _ _))
  obtain ⟨delta, hdelta, hfactory⟩ :=
    intervalDomainM_thresholdLocalExistence_positiveStrip_allExponents
      p M c' hM hc'
  by_cases hsmall : T ≤ delta / 2
  · obtain ⟨uw, vw, hsolw, htracew⟩ :=
      hfactory u₀ hu₀.admissible.2 hu₀_bound hu₀_floor
    exact ⟨delta, by linarith, hdelta, uw, vw, hsolw, htracew⟩
  · push Not at hsmall
    let tau : ℝ := T - delta / 4
    have htau0 : 0 < tau := by dsimp [tau]; linarith
    have htauT : tau < T := by dsimp [tau]; linarith
    have htaumem : tau ∈ Set.Ioo (0 : ℝ) T := ⟨htau0, htauT⟩
    have htaupaper : PaperPositiveInitialDatum intervalDomainM (u tau) :=
      classicalSolution_slice_paperPositiveInitialDatumM hsol htaumem
    have htaufloor : ∀ x, c' ≤ u tau x := fun x =>
      (min_le_left c eta).trans (hpersist tau htau0 htauT x)
    obtain ⟨w, z, hsolw, htracew⟩ :=
      hfactory (u tau) htaupaper.admissible.2
        (hslice_bound tau htau0 htauT) htaufloor
    have hshift := classicalSolution_timeShiftM hsol htau0 htauT
    have hshiftTrace := timeShiftInitialTraceM hsol htau0 htauT
    have huniq : IntervalMClassicalSolutionOverlapUniqueAt p (u tau) :=
      intervalMClassicalSolutionOverlapUniqueAt_of_paperPositive htaupaper
    have hmin : min (T - tau) delta = T - tau := by
      rw [min_eq_left]
      dsimp [tau]
      linarith
    have hoverU : ∀ s, tau < s → s < T → ∀ x,
        u s x = w (s - tau) x := by
      intro s hstau hsT x
      have hs := huniq
        { T_pos := by dsimp [tau]; linarith
          u := fun t x => u (t + tau) x
          v := fun t x => v (t + tau) x
          sol := hshift, trace := hshiftTrace }
        { T_pos := hdelta, u := w, v := z, sol := hsolw, trace := htracew }
        (s - tau) (by linarith) (by rw [hmin]; linarith) x
      simpa using hs.1
    have hoverV : ∀ s, tau < s → s < T → ∀ x,
        v s x = z (s - tau) x := by
      intro s hstau hsT x
      have hs := huniq
        { T_pos := by dsimp [tau]; linarith
          u := fun t x => u (t + tau) x
          v := fun t x => v (t + tau) x
          sol := hshift, trace := hshiftTrace }
        { T_pos := hdelta, u := w, v := z, sol := hsolw, trace := htracew }
        (s - tau) (by linarith) (by rw [hmin]; linarith) x
      simpa using hs.2
    let T' : ℝ := T + delta / 2
    have hT' : 0 < T' := by dsimp [T']; linarith
    have hT'le : T' ≤ tau + delta := by dsimp [T', tau]; linarith
    have hsol' :=
      Chemotaxis.Paper2.IntervalDomainMPiecewiseClassical.piecewiseClassicalWorksM
        p hT hdelta htau0 htauT hsol hsolw hoverU hoverV hT' hT'le
    have htrace' : InitialTrace intervalDomainM u₀
        (fun t x => if t < T then u t x else w (t - tau) x) := by
      intro eps heps
      obtain ⟨d, hd, htr⟩ := htrace eps heps
      refine ⟨min d T, lt_min hd hT, ?_⟩
      intro t ht0 htd
      have htT' : t < T := lt_of_lt_of_le htd (min_le_right _ _)
      have htd' : t < d := lt_of_lt_of_le htd (min_le_left _ _)
      have heq :
          (fun x => (if t < T then u t x else w (t - tau) x) - u₀ x) =
          (fun x => u t x - u₀ x) := by
        funext x
        rw [if_pos htT']
      simpa [intervalDomainM, heq] using htr t ht0 htd'
    exact ⟨T', by dsimp [T']; linarith, hT', _, _, hsol', htrace'⟩
end Chemotaxis.Paper2.IntervalDomainMContinuation
end
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every faithful general-`m` weak-window slice has unweighted coefficient
norm controlled by its physical sup distance from equilibrium. -/
theorem weakRestartM_perturbationCoeff_L2_of_solution
    {p : CM2Params} {uStar T delta r H : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (D : IntervalDomainMWeakSupRestartWindowData p uStar T delta u)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p H u v)
    (haTH : D.a + T < H)
    (hdelta : 0 ≤ delta) (hr : r ∈ Set.Icc (0 : ℝ) T) :
    Summable (fun n : ℕ =>
      ‖intervalDomainPerturbationCosineCoeff
        uStar (u (D.a + r)) n‖ ^ 2) ∧
      coeffL2Norm (intervalDomainPerturbationCosineCoeff
        uStar (u (D.a + r))) ≤ 8 * delta := by
  have hT : 0 < T := by linarith [D.a_pos, D.a_lt_half]
  have ht : D.a + r ∈ Set.Ioo (0 : ℝ) H := by
    constructor
    · linarith [D.a_pos, hr.1]
    · exact lt_of_le_of_lt (by linarith [hr.2]) haTH
  have hclose : ∀ x : intervalDomainPoint,
      |u (D.a + r) x - uStar| ≤ 4 * delta := by
    have hmildEq := congrFun D.mild_u r
    have htrajEq := classicalRestartTrajectoryM_eq
      (a := D.a) (h := T) (u := u) hr
    intro x
    have hc := D.close r hr.1 hr.2 x
    rw [hmildEq, htrajEq] at hc
    exact hc
  let phi : ℝ → ℝ := fun x => intervalDomainLift (u (D.a + r)) x - uStar
  have hphiCont : ContinuousOn phi (Set.Icc (0 : ℝ) 1) := by
    dsimp [phi]
    exact ((hsol.regularity.2.2.2.2.1 (D.a + r) ht).1.1.continuousOn).sub
      continuousOn_const
  have hphiMeas : AEStronglyMeasurable phi (intervalMeasure 1) :=
    (BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hphiCont).1
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1, |phi x| ≤ 4 * delta := by
    intro x hx
    dsimp [phi]
    rw [show intervalDomainLift (u (D.a + r)) x =
        u (D.a + r) ⟨x, hx⟩ by simp [intervalDomainLift, hx]]
    exact hclose ⟨x, hx⟩
  rcases cosineCoeffs_l2_norm_le_of_pointwise_abs_bound
      (mul_nonneg (by norm_num) hdelta) hphiMeas hpoint with
    ⟨hsum, hnorm⟩
  constructor
  · simpa [intervalDomainPerturbationCosineCoeff, phi,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] using hsum
  · unfold coeffL2Norm coeffL2Energy
    have hnorm' := hnorm.trans_eq (by ring : 2 * (4 * delta) = 8 * delta)
    simpa [intervalDomainPerturbationCosineCoeff, phi,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] using hnorm'
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Global-orbit wrapper for the faithful finite-horizon coefficient
estimate. -/
theorem weakRestartM_perturbationCoeff_L2
    {p : CM2Params} {uStar T delta r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (D : IntervalDomainMWeakSupRestartWindowData p uStar T delta u)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (hdelta : 0 ≤ delta) (hr : r ∈ Set.Icc (0 : ℝ) T) :
    Summable (fun n : ℕ =>
      ‖intervalDomainPerturbationCosineCoeff
        uStar (u (D.a + r)) n‖ ^ 2) ∧
      coeffL2Norm (intervalDomainPerturbationCosineCoeff
        uStar (u (D.a + r))) ≤ 8 * delta := by
  let H : ℝ := D.a + T + 1
  have hT : 0 < T := by linarith [D.a_pos, D.a_lt_half]
  have hH : 0 < H := by dsimp [H]; linarith [D.a_pos, hT]
  have haTH : D.a + T < H := by dsimp [H]; linarith
  exact weakRestartM_perturbationCoeff_L2_of_solution D
    (hglobal H hH) haTH hdelta hr
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3WeakWindowStrongSmoothingBoundGeneralM_pos
    (p : CM2Params) {uStar vStar T gap rho : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hT : 0 < T) (hgap : 0 < gap) (hrho : 0 < rho)
    (hrho1 : rho < 1) :
    0 < paper3WeakWindowStrongSmoothingBoundGeneralM
      p uStar vStar T gap rho heq := by
  let C := unitIntervalLinearizedStrongSmoothingConstant
    p uStar vStar gap rho
  let B := paper3WeakWindowNonlinearL2ConstantGeneralM p uStar vStar T heq
  have hC : 0 ≤ C := by
    simpa [C] using
      (unitIntervalLinearizedStrongSmoothingConstant_pos p hgap hrho).le
  have hB : 0 ≤ B := by
    simpa [B] using
      paper3WeakWindowNonlinearL2ConstantGeneralM_nonneg p heq hT
  have hmass : 0 ≤ restartedKernelMassPositive C rho (gap / 2) := by
    unfold restartedKernelMassPositive
    exact mul_nonneg hC (add_nonneg
      (one_div_nonneg.mpr (by linarith))
      (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ gap / 2) _)
        (Real.Gamma_pos_of_pos (by linarith)).le))
  have hterm1 : 0 ≤ 2 * C * (T / 4) ^ (-rho) :=
    mul_nonneg (mul_nonneg (by norm_num) hC)
      (Real.rpow_nonneg (by linarith : 0 ≤ T / 4) _)
  have hterm2 : 0 ≤ B * restartedKernelMassPositive C rho (gap / 2) :=
    mul_nonneg hB hmass
  unfold paper3WeakWindowStrongSmoothingBoundGeneralM
  dsimp only
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg zero_lt_one hterm1) hterm2
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainStrongBootstrapRadiusGeneralM_pos
    (p : CM2Params) {sigma uStar vStar gap : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : 0 < gap) (hsigma : 0 < sigma) (hsigma1 : sigma < 1) :
    0 < intervalDomainStrongBootstrapRadiusGeneralM
      p sigma uStar vStar gap heq := by
  let C := unitIntervalLinearizedStrongSmoothingConstant
    p uStar vStar gap sigma
  let K := intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
    p sigma uStar vStar heq
  let M := reservedSingularKernelMass sigma (gap / 2 - gap / 4)
  let A := C * K * M
  have hC : 0 < C := by
    simpa [C] using unitIntervalLinearizedStrongSmoothingConstant_pos
      p hgap hsigma
  have hK : 0 < K := by
    simpa [K] using intervalDomainX2SigmaUniformNemytskiiConstantGeneralM_pos
      p sigma uStar vStar heq
  have hd : 0 < gap / 2 - gap / 4 := by linarith
  have hM : 0 < M := by
    dsimp [M, reservedSingularKernelMass]
    exact mul_pos (Real.rpow_pos_of_pos hd _)
      (Real.Gamma_pos_of_pos (by linarith))
  have hA : 0 < A := mul_pos (mul_pos hC hK) hM
  unfold intervalDomainStrongBootstrapRadiusGeneralM
  dsimp only
  exact lt_min
    (intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM_pos p sigma heq.u_pos)
    (one_div_pos.mpr (by nlinarith [hA]))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainStrongBootstrapRadiusGeneralM_le_positivity
    (p : CM2Params) (sigma uStar vStar gap : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    intervalDomainStrongBootstrapRadiusGeneralM p sigma uStar vStar gap heq ≤
      intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar := by
  unfold intervalDomainStrongBootstrapRadiusGeneralM
  exact min_le_left _ _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainStrongBootstrapRadiusGeneralM_quadratic_small
    (p : CM2Params) {sigma uStar vStar gap : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : 0 < gap) (hsigma : 0 < sigma) (hsigma1 : sigma < 1) :
    (unitIntervalLinearizedStrongSmoothingConstant
          p uStar vStar gap sigma *
        intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
          p sigma uStar vStar heq) *
        intervalDomainStrongBootstrapRadiusGeneralM
            p sigma uStar vStar gap heq ^ 2 *
          reservedSingularKernelMass sigma (gap / 2 - gap / 4) ≤
      intervalDomainStrongBootstrapRadiusGeneralM p sigma uStar vStar gap heq / 4 := by
  let C := unitIntervalLinearizedStrongSmoothingConstant
    p uStar vStar gap sigma
  let K := intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
    p sigma uStar vStar heq
  let M := reservedSingularKernelMass sigma (gap / 2 - gap / 4)
  let A := C * K * M
  let r := intervalDomainStrongBootstrapRadiusGeneralM
    p sigma uStar vStar gap heq
  have hC : 0 < C := by
    simpa [C] using unitIntervalLinearizedStrongSmoothingConstant_pos
      p hgap hsigma
  have hK : 0 < K := by
    simpa [K] using intervalDomainX2SigmaUniformNemytskiiConstantGeneralM_pos
      p sigma uStar vStar heq
  have hd : 0 < gap / 2 - gap / 4 := by linarith
  have hM : 0 < M := by
    dsimp [M, reservedSingularKernelMass]
    exact mul_pos (Real.rpow_pos_of_pos hd _)
      (Real.Gamma_pos_of_pos (by linarith))
  have hA : 0 < A := mul_pos (mul_pos hC hK) hM
  have hr : 0 < r := by
    simpa [r] using intervalDomainStrongBootstrapRadiusGeneralM_pos
      p heq hgap hsigma hsigma1
  have hrDen : r ≤ 1 / (8 * A + 1) := by
    dsimp [r, intervalDomainStrongBootstrapRadiusGeneralM]
    exact min_le_right _ _
  have hden : 0 < 8 * A + 1 := by positivity
  have hmul : (8 * A + 1) * r ≤ 1 := by
    have hraw : r * (8 * A + 1) ≤ 1 :=
      (le_div_iff₀ hden).mp hrDen
    nlinarith
  have hAr : 8 * A * r ≤ 1 := by nlinarith [hr.le]
  have hquad := mul_le_mul_of_nonneg_right hAr hr.le
  change C * K * r ^ 2 * M ≤ r / 4
  dsimp [A] at hquad
  nlinarith
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Public faithful general-`m` finite-horizon Stage-A estimate with the
explicit radius chosen internally. -/
theorem intervalDomainX2SigmaDistance_restart_exponential_bound_before_generalM
    {p : CM2Params} {T sigma uStar vStar gap a : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (haT : a < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (hrestart : intervalDomainX2SigmaDistance sigma uStar (u a) ≤
      intervalDomainStrongBootstrapRadiusGeneralM
        p sigma uStar vStar gap heq / 2) :
    ∀ tau, 0 ≤ tau → a + tau < T →
      intervalDomainX2SigmaDistance sigma uStar (u (a + tau)) ≤
        intervalDomainStrongBootstrapRadiusGeneralM
            p sigma uStar vStar gap heq *
          Real.exp (-(gap / 4) * tau) := by
  apply
    intervalDomainX2SigmaDistance_restart_exponential_bound_before_of_small_generalM
      hsol ha haT heq hgap hsigmaStrong hsigma1
      (intervalDomainStrongBootstrapRadiusGeneralM_pos p heq hgap.1
        (by linarith) hsigma1)
      (intervalDomainStrongBootstrapRadiusGeneralM_le_positivity
        p sigma uStar vStar gap heq)
      (intervalDomainStrongBootstrapRadiusGeneralM_quadratic_small
        p heq hgap.1 (by linarith) hsigma1)
      hrestart
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Sup-small positive data around a positive equilibrium lie in one fixed
paper-positive strip.  This is the faithful `intervalDomainM` version used by
the maximal-continuation argument. -/
theorem paper3SupClose_initial_positiveStrip_generalM
    {uStar delta : ℝ} {u₀ : intervalDomainPoint → ℝ}
    (huStar : 0 < uStar) (hdelta : delta ≤ uStar / 16)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hclose : SupCloseToConstant intervalDomainM u₀ uStar delta) :
    PaperPositiveInitialDatum intervalDomainM u₀ ∧
      (∀ x, |u₀ x| ≤ 2 * uStar + 1) ∧
      (∀ x, uStar / 4 ≤ u₀ x) := by
  have hconstBdd : BddAbove
      (Set.range (fun _x : intervalDomainPoint => |uStar|)) :=
    ⟨|uStar|, by rintro _ ⟨x, rfl⟩; exact le_rfl⟩
  have hdiffBdd : BddAbove
      (Set.range (fun x : intervalDomainPoint => |u₀ x - uStar|)) :=
    Chemotaxis.Paper2.BFormPositiveDatumNegPart.bddAbove_abs_sub_of_bddAbove_abs_restart
      hu₀.admissible.1 hconstBdd
  have hpoint : ∀ x : intervalDomainPoint, |u₀ x - uStar| < delta :=
    Paper2.BFormPositiveDatumNegPart.intervalDomain_pointwise_abs_lt_of_supNorm_lt_restart
      hdiffBdd hclose.lt
  have hfloor : ∀ x : intervalDomainPoint, uStar / 4 ≤ u₀ x := by
    intro x
    have hlo := (abs_lt.mp (hpoint x)).1
    linarith
  have hbound : ∀ x : intervalDomainPoint, |u₀ x| ≤ 2 * uStar + 1 := by
    intro x
    have htri : |u₀ x| ≤ |u₀ x - uStar| + |uStar| := by
      calc
        |u₀ x| = |(u₀ x - uStar) + uStar| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_pos huStar] at htri
    exact htri.trans (by linarith [hpoint x])
  exact ⟨⟨hu₀.admissible, ⟨uStar / 4, by linarith, hfloor⟩⟩,
    hbound, hfloor⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Membership in the faithful explicit strong bootstrap ball gives a fixed
two-sided pointwise strip. -/
theorem intervalDomainStrongBootstrapRadiusGeneralM_positiveStrip
    {p : CM2Params} {T t sigma uStar vStar gap : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hdist : intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      intervalDomainStrongBootstrapRadiusGeneralM
        p sigma uStar vStar gap heq) :
    (∀ x, |u t x| ≤ 2 * uStar + 1) ∧
      (∀ x, uStar / 4 ≤ u t x) := by
  have hmem := intervalDomainMX2SigmaPerturbation_of_classical_positive
    (uStar := uStar) hsol ht hsigma1.le
  have hcont : Continuous (u t) := solutionSlice_continuous hsol ht
  have hreal : IntervalDomainX2SigmaRealizationBounds sigma uStar (u t) :=
    intervalDomainX2SigmaRealizationBounds_of_continuous
      hsigmaStrong hcont hmem
  let Ctrace := intervalDomainX2SigmaValueTrace sigma
  let d := intervalDomainX2SigmaDistance sigma uStar (u t)
  have hCtrace : 0 ≤ Ctrace := by
    simpa [Ctrace] using intervalDomainX2SigmaValueTrace_nonneg sigma
  have hd : 0 ≤ d := by dsimp [d]; exact Real.sqrt_nonneg _
  have hlocal : d ≤
      intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar :=
    hdist.trans (intervalDomainStrongBootstrapRadiusGeneralM_le_positivity
      p sigma uStar vStar gap heq)
  have hposRadius : d ≤ uStar / (2 * (1 + Ctrace)) :=
    hlocal.trans (by
      unfold intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM
        intervalDomainX2SigmaLocalNemytskiiRadius
        intervalDomainX2SigmaPositivityRadius
      exact (min_le_left _ _).trans (min_le_left _ _))
  have hden : 0 < 2 * (1 + Ctrace) := by positivity
  have hratio : Ctrace * (uStar / (2 * (1 + Ctrace))) ≤ uStar / 2 := by
    rw [show Ctrace * (uStar / (2 * (1 + Ctrace))) =
      (Ctrace * uStar) / (2 * (1 + Ctrace)) by ring]
    apply (div_le_iff₀ hden).2
    nlinarith [heq.u_pos, hCtrace]
  have hvalue : ∀ x, |u t x - uStar| ≤ uStar / 2 := by
    intro x
    calc
      |u t x - uStar| ≤ Ctrace * d := by
        simpa [Ctrace, d] using hreal.value_bound x
      _ ≤ Ctrace * (uStar / (2 * (1 + Ctrace))) :=
        mul_le_mul_of_nonneg_left hposRadius hCtrace
      _ ≤ uStar / 2 := hratio
  constructor
  · intro x
    have htri : |u t x| ≤ |u t x - uStar| + |uStar| := by
      calc
        |u t x| = |(u t x - uStar) + uStar| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_pos heq.u_pos] at htri
    calc
      |u t x| ≤ |u t x - uStar| + uStar := htri
      _ ≤ uStar / 2 + uStar := add_le_add (hvalue x) le_rfl
      _ ≤ 2 * uStar + 1 := by nlinarith [heq.u_pos]
  · intro x
    have hlo := neg_le_of_abs_le (hvalue x)
    nlinarith [heq.u_pos]
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3WeakSupBasinDeltaGeneralM_pos
    (p : CM2Params) {sigma uStar vStar T gap : ℝ}
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hT : 0 < T) :
    0 < paper3WeakSupBasinDeltaGeneralM
      p sigma uStar vStar T gap heq := by
  let rho := (sigma + 1) / 2
  let theta := sigma / rho
  let q := 1 - theta
  let H := paper3WeakWindowStrongSmoothingBoundGeneralM
    p uStar vStar T gap rho heq
  let R := intervalDomainStrongBootstrapRadiusGeneralM
    p sigma uStar vStar gap heq
  have hsigma : 0 < sigma := by linarith
  have hrho : 0 < rho := by dsimp [rho]; linarith
  have hsigmaRho : sigma < rho := by dsimp [rho]; linarith
  have hrho1 : rho < 1 := by dsimp [rho]; linarith
  have htheta : 0 < theta := div_pos hsigma hrho
  have htheta1 : theta < 1 := (div_lt_one hrho).2 hsigmaRho
  have hq : 0 < q := by dsimp [q]; linarith
  have hH : 0 < H := by
    simpa [H] using paper3WeakWindowStrongSmoothingBoundGeneralM_pos
      p heq hT hgap.1 hrho hrho1
  have hR : 0 < R := by
    simpa [R] using intervalDomainStrongBootstrapRadiusGeneralM_pos
      p heq hgap.1 hsigma hsigma1
  have hHpow : 0 ≤ H ^ theta := Real.rpow_nonneg hH.le _
  have hratio : 0 < (R / 2) / (1 + H ^ theta) := by positivity
  have hroot : 0 < ((R / 2) / (1 + H ^ theta)) ^ (1 / q) :=
    Real.rpow_pos_of_pos hratio _
  unfold paper3WeakSupBasinDeltaGeneralM
  dsimp only
  exact lt_min (div_pos heq.u_pos (by norm_num))
    (lt_min (by norm_num) (div_pos hroot (by norm_num)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3WeakSupBasinDeltaGeneralM_le_equilibrium
    (p : CM2Params) (sigma uStar vStar T gap : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    paper3WeakSupBasinDeltaGeneralM
        p sigma uStar vStar T gap heq ≤ uStar / 16 :=
  min_le_left _ _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3WeakSupBasinDeltaGeneralM_le_quarter
    (p : CM2Params) (sigma uStar vStar T gap : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    paper3WeakSupBasinDeltaGeneralM
        p sigma uStar vStar T gap heq ≤ 1 / 4 :=
  (min_le_right _ _).trans (min_le_left _ _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful explicit radius makes the interpolation product no larger
than half of the general-`m` strong bootstrap radius. -/
theorem paper3WeakSupBasinDeltaGeneralM_interpolation_bound
    (p : CM2Params) {sigma uStar vStar T gap : ℝ}
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hT : 0 < T) :
    let rho := (sigma + 1) / 2
    let theta := sigma / rho
    let q := 1 - theta
    let H := paper3WeakWindowStrongSmoothingBoundGeneralM
      p uStar vStar T gap rho heq
    let R := intervalDomainStrongBootstrapRadiusGeneralM
      p sigma uStar vStar gap heq
    (8 * paper3WeakSupBasinDeltaGeneralM
          p sigma uStar vStar T gap heq) ^ q * H ^ theta ≤ R / 2 := by
  dsimp only
  let rho := (sigma + 1) / 2
  let theta := sigma / rho
  let q := 1 - theta
  let H := paper3WeakWindowStrongSmoothingBoundGeneralM
    p uStar vStar T gap rho heq
  let R := intervalDomainStrongBootstrapRadiusGeneralM
    p sigma uStar vStar gap heq
  let delta := paper3WeakSupBasinDeltaGeneralM
    p sigma uStar vStar T gap heq
  have hsigma : 0 < sigma := by linarith
  have hrho : 0 < rho := by dsimp [rho]; linarith
  have hsigmaRho : sigma < rho := by dsimp [rho]; linarith
  have hrho1 : rho < 1 := by dsimp [rho]; linarith
  have htheta : 0 < theta := div_pos hsigma hrho
  have htheta1 : theta < 1 := (div_lt_one hrho).2 hsigmaRho
  have hq : 0 < q := by dsimp [q]; linarith
  have hH : 0 < H := by
    simpa [H] using paper3WeakWindowStrongSmoothingBoundGeneralM_pos
      p heq hT hgap.1 hrho hrho1
  have hR : 0 < R := by
    simpa [R] using intervalDomainStrongBootstrapRadiusGeneralM_pos
      p heq hgap.1 hsigma hsigma1
  have hdelta : 0 < delta := by
    simpa [delta] using paper3WeakSupBasinDeltaGeneralM_pos
      p hsigmaStrong hsigma1 heq hgap hT
  let E := H ^ theta
  have hE : 0 ≤ E := Real.rpow_nonneg hH.le _
  let ratio := (R / 2) / (1 + E)
  have hratio : 0 < ratio := by dsimp [ratio]; positivity
  let root := ratio ^ (1 / q)
  have hroot : 0 < root := Real.rpow_pos_of_pos hratio _
  have hdeltaRoot : 8 * delta ≤ root := by
    have hle : delta ≤ root / 8 := by
      dsimp [delta, paper3WeakSupBasinDeltaGeneralM]
      exact (min_le_right _ _).trans (min_le_right _ _)
    nlinarith
  have hpow : (8 * delta) ^ q ≤ root ^ q :=
    Real.rpow_le_rpow (mul_nonneg (by norm_num) hdelta.le)
      hdeltaRoot hq.le
  have hrootPow : root ^ q = ratio := by
    dsimp [root]
    rw [← Real.rpow_mul hratio.le]
    have hmul : (1 / q) * q = 1 := by field_simp [hq.ne']
    rw [hmul, Real.rpow_one]
  calc
    (8 * delta) ^ q * H ^ theta = (8 * delta) ^ q * E := by rfl
    _ ≤ root ^ q * E := mul_le_mul_of_nonneg_right hpow hE
    _ = ratio * E := by rw [hrootPow]
    _ ≤ ratio * (1 + E) :=
      mul_le_mul_of_nonneg_left (by linarith) hratio.le
    _ = R / 2 := by
      dsimp [ratio]
      field_simp [show (1 + E) ≠ 0 by positivity]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Finite-horizon faithful general-`m` Stage-B entry.  The fixed weak
restart window lies strictly inside the current classical horizon, so this
form may be used by maximal-continuation arguments before global existence
has been established. -/
theorem intervalDomainMSupToStrongBasinEntry_of_contraction_of_solution
    (p : CM2Params)
    {sigma uStar vStar T gap CL Htime : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hT : 0 < T) (hCL : 0 < CL)
    (hCLlip : ∀ r s : ℝ,
      |r| ≤ intervalDomainMWeakSupConeCeiling uStar →
      |s| ≤ intervalDomainMWeakSupConeCeiling uStar →
      |r * (p.a - p.b * r ^ p.α) -
        s * (p.a - p.b * s ^ p.α)| ≤ CL * |r - s|)
    (hcontract :
      intervalDomainMWeakSupContractionCoefficient p uStar CL T < 1 / 4)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hclose : SupCloseToConstant intervalDomainM u₀ uStar
      (paper3WeakSupBasinDeltaGeneralM
        p sigma uStar vStar T gap heq))
    (hsol : IsPaper2ClassicalSolution intervalDomainM p Htime u v)
    (hHT : 5 * T / 4 < Htime)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    IntervalDomainX2SigmaPerturbation sigma uStar (u T) ∧
      intervalDomainX2SigmaDistance sigma uStar (u T) ≤
        intervalDomainStrongBootstrapRadiusGeneralM
          p sigma uStar vStar gap heq / 2 := by
  let rho := (sigma + 1) / 2
  let theta := sigma / rho
  let q := 1 - theta
  let Hbound := paper3WeakWindowStrongSmoothingBoundGeneralM
    p uStar vStar T gap rho heq
  let R := intervalDomainStrongBootstrapRadiusGeneralM
    p sigma uStar vStar gap heq
  let delta := paper3WeakSupBasinDeltaGeneralM
    p sigma uStar vStar T gap heq
  have hsigma : 0 < sigma := by linarith
  have hrho : 0 < rho := by dsimp [rho]; linarith
  have hsigmaRho : sigma < rho := by dsimp [rho]; linarith
  have hrho1 : rho < 1 := by dsimp [rho]; linarith
  have htheta : 0 < theta := div_pos hsigma hrho
  have htheta1 : theta < 1 := (div_lt_one hrho).2 hsigmaRho
  have hq : 0 < q := by dsimp [q]; linarith
  have hdelta : 0 < delta := by
    simpa [delta] using paper3WeakSupBasinDeltaGeneralM_pos
      p hsigmaStrong hsigma1 heq hgap hT
  have hdeltaStar : delta ≤ uStar / 16 := by
    simpa [delta] using paper3WeakSupBasinDeltaGeneralM_le_equilibrium
      p sigma uStar vStar T gap heq
  have hdeltaQuarter : delta ≤ 1 / 4 := by
    simpa [delta] using paper3WeakSupBasinDeltaGeneralM_le_quarter
      p sigma uStar vStar T gap heq
  have hdeltaOne : 4 * delta ≤ 1 := by linarith
  have hHbound : 0 < Hbound := by
    simpa [Hbound] using paper3WeakWindowStrongSmoothingBoundGeneralM_pos
      p heq hT hgap.1 hrho hrho1
  have hR : 0 < R := by
    simpa [R] using intervalDomainStrongBootstrapRadiusGeneralM_pos
      p heq hgap.1 hsigma hsigma1
  rcases intervalDomainMWeakSupRestartWindowData_of_contraction_of_solution
      p heq hT hCL hCLlip hcontract hdelta hdeltaStar hu₀
        (by simpa [delta] using hclose) hsol hHT htrace with ⟨D⟩
  have haTH : D.a + T < Htime := by
    calc
      D.a + T ≤ T / 4 + T := by linarith [D.a_le_quarter]
      _ = 5 * T / 4 := by ring
      _ < Htime := hHT
  have hhigh := weakRestartM_target_uniform_X2Rho_of_solution
    D heq hgap hsol haTH hdelta.le hdeltaStar hdeltaOne hrho hrho1
  let rtarget := T - D.a
  have htargetMem : rtarget ∈ Set.Icc (0 : ℝ) T := by
    dsimp [rtarget]
    constructor
    · linarith [D.a_le_quarter, hT]
    · linarith [D.a_pos]
  have htarget0Raw := weakRestartM_perturbationCoeff_L2_of_solution
    D hsol haTH hdelta.le htargetMem
  have htarget0 :
      Summable (fun n : ℕ =>
        ‖intervalDomainPerturbationCosineCoeff uStar (u T) n‖ ^ 2) ∧
      coeffL2Norm (intervalDomainPerturbationCosineCoeff uStar (u T)) ≤
        8 * delta := by
    simpa [rtarget] using htarget0Raw
  have hinterpEnergy := fractionalPowerEnergy_interpolation
    hsigma hsigmaRho htarget0.1 hhigh.1
  have hmem : IntervalDomainX2SigmaPerturbation sigma uStar (u T) := by
    simpa [IntervalDomainX2SigmaPerturbation] using hinterpEnergy.1
  have hinterp := fractionalPowerNorm_interpolation
    hsigma hsigmaRho htarget0.1 hhigh.1
  have hcoeffPow :
      coeffL2Norm (intervalDomainPerturbationCosineCoeff uStar (u T)) ^ q ≤
        (8 * delta) ^ q :=
    Real.rpow_le_rpow (coeffL2Norm_nonneg _) htarget0.2 hq.le
  have hhighPow :
      intervalDomainX2SigmaDistance rho uStar (u T) ^ theta ≤
        Hbound ^ theta :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) (by simpa [Hbound] using hhigh.2)
      htheta.le
  have hproduct :
      coeffL2Norm (intervalDomainPerturbationCosineCoeff uStar (u T)) ^ q *
          intervalDomainX2SigmaDistance rho uStar (u T) ^ theta ≤
        (8 * delta) ^ q * Hbound ^ theta :=
    mul_le_mul hcoeffPow hhighPow
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      (Real.rpow_nonneg (mul_nonneg (by norm_num) hdelta.le) _)
  have hchosen : (8 * delta) ^ q * Hbound ^ theta ≤ R / 2 := by
    simpa [delta, rho, theta, q, Hbound, R] using
      paper3WeakSupBasinDeltaGeneralM_interpolation_bound
        p hsigmaStrong hsigma1 heq hgap hT
  refine ⟨hmem, ?_⟩
  calc
    intervalDomainX2SigmaDistance sigma uStar (u T) ≤
        coeffL2Norm (intervalDomainPerturbationCosineCoeff uStar (u T)) ^ q *
          intervalDomainX2SigmaDistance rho uStar (u T) ^ theta := by
      simpa [intervalDomainX2SigmaDistance, q, theta] using hinterp
    _ ≤ (8 * delta) ^ q * Hbound ^ theta := hproduct
    _ ≤ R / 2 := hchosen
    _ = intervalDomainStrongBootstrapRadiusGeneralM
        p sigma uStar vStar gap heq / 2 := by rfl
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of the faithful general-`m` solution field on interior
time slabs.  This is conjunct (9) of the shared classical-regularity package,
projected exactly as in the legacy `intervalDomain` extraction. -/
theorem intervalDomainM_solution_jointContinuousOn
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) :
    ContinuousOn
      (Function.uncurry (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x))
      (Ioo (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) :=
  hsol.2.1.2.2.2.2.2.2.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A faithful finite-horizon solution with a two-sided initial strip stays in
an explicit two-sided strip on every initial window `(0, tmid]` with
`tmid` strictly below the horizon.  Near `t = 0` the strip comes from the
initial trace; the remaining compact slab is handled by joint continuity and
closed-domain positivity. -/
theorem intervalDomainM_solution_strip_on_initial_window
    {p : CM2Params} {H tmid B₀ c₀ : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p H u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hu₀Bdd : BddAbove (Set.range (fun x : intervalDomainPoint => |u₀ x|)))
    (hbound₀ : ∀ x, |u₀ x| ≤ B₀)
    (hc₀ : 0 < c₀)
    (hfloor₀ : ∀ x, c₀ ≤ u₀ x)
    (ht0 : 0 < tmid) (htH : tmid < H) :
    ∃ B c : ℝ, 0 < c ∧
      ∀ t, 0 < t → t ≤ tmid → ∀ x : intervalDomainPoint,
        |u t x| ≤ B ∧ c ≤ u t x := by
  obtain ⟨eta, heta, hnear⟩ :=
    intervalDomainM_initialTrace_pointwise_abs_lt_of_classical
      hsol htrace hu₀Bdd (show 0 < c₀ / 2 by linarith)
  let a : ℝ := min (eta / 2) (tmid / 2)
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  have hat : a ≤ tmid := by
    have : a ≤ tmid / 2 := min_le_right _ _
    linarith
  have haeta : a < eta := by
    have : a ≤ eta / 2 := min_le_left _ _
    linarith
  let slab := Set.Icc a tmid ×ˢ Set.Icc (0 : ℝ) 1
  have hslabCompact : IsCompact slab := isCompact_Icc.prod isCompact_Icc
  have hslabSub : slab ⊆ Set.Ioo (0 : ℝ) H ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.prod_mono (Set.Icc_subset_Ioo ha htH) Subset.rfl
  have hslabNonempty : slab.Nonempty :=
    ⟨(a, 0), ⟨le_rfl, hat⟩, by norm_num⟩
  have hjointOn : ContinuousOn
      (fun tx : ℝ × ℝ => intervalDomainLift (u tx.1) tx.2) slab :=
    (intervalDomainM_solution_jointContinuousOn hsol).mono hslabSub
  have habsCont : ContinuousOn
      (fun tx : ℝ × ℝ => |intervalDomainLift (u tx.1) tx.2|) slab :=
    continuous_abs.comp_continuousOn hjointOn
  obtain ⟨txmax, _htxmaxMem, hmax⟩ :=
    hslabCompact.exists_isMaxOn hslabNonempty habsCont
  obtain ⟨txmin, htxminMem, hmin⟩ :=
    hslabCompact.exists_isMinOn hslabNonempty hjointOn
  have htxminT : txmin.1 ∈ Set.Ioo (0 : ℝ) H :=
    (hslabSub htxminMem).1
  have hminPos : 0 < intervalDomainLift (u txmin.1) txmin.2 :=
    solution_lift_pos_Icc hsol htxminT txmin.2 (htxminMem.2)
  let Bslab : ℝ := |intervalDomainLift (u txmax.1) txmax.2|
  let cslab : ℝ := intervalDomainLift (u txmin.1) txmin.2
  let B : ℝ := max (B₀ + c₀ / 2) Bslab
  let c : ℝ := min (c₀ / 2) cslab
  have hc : 0 < c := lt_min (by linarith) hminPos
  refine ⟨B, c, hc, ?_⟩
  intro t ht0' httmid x
  by_cases hta : t < a
  · have hnearx := hnear t ht0' (lt_trans hta haeta) x
    have habs := abs_lt.mp hnearx
    constructor
    · have : |u t x| ≤ |u₀ x| + c₀ / 2 := by
        have htri : |u t x| ≤ |u t x - u₀ x| + |u₀ x| := by
          calc
            |u t x| = |(u t x - u₀ x) + u₀ x| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        linarith [hnearx]
      exact this.trans (le_trans (by linarith [hbound₀ x])
        (le_max_left _ _))
    · have hfloor : c₀ / 2 ≤ u t x := by
        have := hfloor₀ x
        linarith [habs.1]
      exact le_trans (min_le_left _ _) hfloor
  · push Not at hta
    have hx1 : x.1 ∈ Set.Icc (0 : ℝ) 1 := x.2
    have hmem : ((t, x.1)) ∈ slab :=
      ⟨⟨hta, httmid⟩, hx1⟩
    have hliftEq : intervalDomainLift (u t) x.1 = u t x := by
      simp only [intervalDomainLift, dif_pos hx1]
    constructor
    · have hb : |intervalDomainLift (u t) x.1| ≤ Bslab := hmax hmem
      rw [hliftEq] at hb
      exact hb.trans (le_max_right _ _)
    · have hf : cslab ≤ intervalDomainLift (u t) x.1 := hmin hmem
      rw [hliftEq] at hf
      exact le_trans (min_le_right _ _) hf
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A finite faithful stable branch issued from the general-`m` weak basin
extends strictly past its current horizon.  The initial window is trapped by
the trace and a compact slab; from the fixed weak window onwards the strong
bootstrap ball keeps every slice inside one positive strip; continuation is
the faithful bounded-plus-floor criterion, valid for every exponent
`p.m > 0`. -/
theorem paper3_reachablePastM_of_finite_stable_bootstrap
    (p : CM2Params)
    {sigma uStar vStar gap T CL H : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hT : 0 < T) (hCL : 0 < CL)
    (hCLlip : ∀ r s : ℝ,
      |r| ≤ intervalDomainMWeakSupConeCeiling uStar →
      |s| ≤ intervalDomainMWeakSupConeCeiling uStar →
      |r * (p.a - p.b * r ^ p.α) -
        s * (p.a - p.b * s ^ p.α)| ≤ CL * |r - s|)
    (hcontract :
      intervalDomainMWeakSupContractionCoefficient p uStar CL T < 1 / 4)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hclose : SupCloseToConstant intervalDomainM u₀ uStar
      (paper3WeakSupBasinDeltaGeneralM p sigma uStar vStar T gap heq))
    (hHT : 5 * T / 4 < H)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p H u v)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    ReachablePastM p u₀ H := by
  have hTH : T < H := by linarith
  have hentry := intervalDomainMSupToStrongBasinEntry_of_contraction_of_solution
    p hsigmaStrong hsigma1 heq hgap hT hCL hCLlip hcontract
      hu₀ hclose hsol hHT htrace
  have hdecay := intervalDomainX2SigmaDistance_restart_exponential_bound_before_generalM
    hsol hT hTH heq hgap hsigmaStrong hsigma1 hentry.2
  have hR : 0 < intervalDomainStrongBootstrapRadiusGeneralM
      p sigma uStar vStar gap heq :=
    intervalDomainStrongBootstrapRadiusGeneralM_pos p heq hgap.1
      (by linarith) hsigma1
  -- Strong-ball strip from the weak window onwards.
  have horbitStrip : ∀ s, T ≤ s → s < H →
      (∀ x, |u s x| ≤ 2 * uStar + 1) ∧
        (∀ x, uStar / 4 ≤ u s x) := by
    intro s hsT hsH
    let tau := s - T
    have htau : 0 ≤ tau := by dsimp [tau]; linarith
    have htime : T + tau = s := by dsimp [tau]; ring
    have hd := hdecay tau htau (by simpa [htime] using hsH)
    have hexp : Real.exp (-(gap / 4) * tau) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      nlinarith [hgap.1]
    have hdR : intervalDomainX2SigmaDistance sigma uStar (u s) ≤
        intervalDomainStrongBootstrapRadiusGeneralM
          p sigma uStar vStar gap heq := by
      rw [htime] at hd
      exact hd.trans (by
        simpa using mul_le_mul_of_nonneg_left hexp hR.le)
    exact intervalDomainStrongBootstrapRadiusGeneralM_positiveStrip
      hsol ⟨lt_of_lt_of_le hT hsT, hsH⟩
        hsigmaStrong hsigma1 heq hdR
  -- Initial strip for the datum.
  have hinitial := paper3SupClose_initial_positiveStrip_generalM
    heq.u_pos
    (paper3WeakSupBasinDeltaGeneralM_le_equilibrium
      p sigma uStar vStar T gap heq)
    hu₀ hclose
  have hu₀Bdd : BddAbove
      (Set.range (fun x : intervalDomainPoint => |u₀ x|)) := by
    simpa [intervalDomainM] using hu₀.admissible.1
  have huStar : 0 < uStar := heq.u_pos
  -- Early-window strip up to the weak window time.
  obtain ⟨Bear, cear, hcear, hearly⟩ :=
    intervalDomainM_solution_strip_on_initial_window
      hsol htrace hu₀Bdd hinitial.2.1
      (show 0 < uStar / 4 by linarith)
      hinitial.2.2 hT hTH
  -- Uniform bound before the horizon.
  have hbdd : IsPaper2BoundedBefore intervalDomainM H u := by
    refine ⟨max Bear (2 * uStar + 1), ?_⟩
    intro t ht0 htH'
    have hpt : ∀ x : intervalDomainPoint,
        |u t x| ≤ max Bear (2 * uStar + 1) := by
      intro x
      by_cases htT : t ≤ T
      · exact ((hearly t ht0 htT x).1).trans (le_max_left _ _)
      · push Not at htT
        exact ((horbitStrip t htT.le htH').1 x).trans (le_max_right _ _)
    change intervalDomainSupNorm (u t) ≤ max Bear (2 * uStar + 1)
    unfold intervalDomainSupNorm
    apply csSup_le
    · exact ⟨|u t ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩|,
        ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, rfl⟩⟩
    · rintro _ ⟨x, rfl⟩
      exact hpt x
  -- Uniform floor before the horizon.
  have hfloor : ∃ c : ℝ, 0 < c ∧
      ∀ t, 0 < t → t < H → ∀ x, c ≤ u t x := by
    refine ⟨min cear (uStar / 4), lt_min hcear (by linarith), ?_⟩
    intro t ht0 htH' x
    by_cases htT : t ≤ T
    · exact le_trans (min_le_left _ _) (hearly t ht0 htT x).2
    · push Not at htT
      exact le_trans (min_le_right _ _) ((horbitStrip t htT.le htH').2 x)
  exact reachablePastM_of_bounded_and_uniform_floor
    p hinitial.1 (lt_trans (by linarith) hHT) hsol htrace hbdd hfloor
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Small-data global existence for the faithful general-`m` interval model
near a linearly stable positive-logistic equilibrium.  The radius is the
faithful weak basin delta; globality is maximal continuation against the
stable trapping strip.  No `p.m = 1` hypothesis. -/
theorem intervalDomainM_smallDataGlobalExistence_of_linearlyStable
    (p : CM2Params) {uStar vStar : ℝ}
    (ha : 0 < p.a)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hstable : LinearlyStable unitIntervalNeumannSpectrum p uStar vStar) :
    ∃ delta > 0,
      SmallDataGlobalExistence intervalDomainM p uStar delta := by
  obtain ⟨gap, hgap0, hgap⟩ :=
    unitIntervalLinearSpectralGap_of_linearlyStable_of_a_pos
      p heq hstable ha
  let sigma : ℝ := 7 / 8
  have hsigmaStrong : 3 / 4 < sigma := by norm_num [sigma]
  have hsigma1 : sigma < 1 := by norm_num [sigma]
  let M : ℝ := 2 * uStar + 1
  let c : ℝ := uStar / 4
  have hM : 0 < M := by dsimp [M]; linarith [heq.u_pos]
  have hc : 0 < c := by dsimp [c]; linarith [heq.u_pos]
  obtain ⟨deltaLoc, hdeltaLoc, hfactoryRaw⟩ :=
    intervalDomainM_thresholdLocalExistence_positiveStrip_allExponents
      p M c hM hc
  have hfactory : ∀ w : intervalDomainPoint → ℝ,
      Continuous w →
      (∀ x, |w x| ≤ 2 * uStar + 1) →
      (∀ x, uStar / 4 ≤ w x) →
      ∃ uw vw,
        IsPaper2ClassicalSolution intervalDomainM p deltaLoc uw vw ∧
        InitialTrace intervalDomainM w uw := by
    simpa [M, c] using hfactoryRaw
  obtain ⟨T, hT, hTquarter, CL, hCL, hCLlip, hcontract⟩ :=
    exists_intervalDomainMWeakSupContractionWindow_lt
      p heq.u_pos (by positivity : 0 < deltaLoc / 4)
  let delta := paper3WeakSupBasinDeltaGeneralM
    p sigma uStar vStar T gap heq
  have hdelta : 0 < delta := by
    simpa [delta] using paper3WeakSupBasinDeltaGeneralM_pos
      p hsigmaStrong hsigma1 heq hgap hT
  refine ⟨delta, hdelta, ?_⟩
  intro u₀ hu₀ hclose
  have hinitial := paper3SupClose_initial_positiveStrip_generalM
    heq.u_pos
    (paper3WeakSupBasinDeltaGeneralM_le_equilibrium
      p sigma uStar vStar T gap heq)
    hu₀ (by simpa [delta] using hclose)
  obtain ⟨u₁, v₁, hsol₁, htrace₁⟩ :=
    hfactory u₀ hu₀.admissible.2 hinitial.2.1 hinitial.2.2
  have hreach₁ : ReachableClassicalHorizonM p u₀ deltaLoc :=
    ⟨hdeltaLoc, u₁, v₁, hsol₁, htrace₁⟩
  have huniq : IntervalMClassicalSolutionOverlapUniqueAt p u₀ :=
    intervalMClassicalSolutionOverlapUniqueAt_of_paperPositive hinitial.1
  have hreach : ReachableArbitrarilyLongM p u₀ := by
    by_cases hbdd : BddAbove (reachableClassicalHorizonSetM p u₀)
    · exfalso
      have hne : (reachableClassicalHorizonSetM p u₀).Nonempty :=
        ⟨deltaLoc, hreach₁⟩
      have hdeltaLocMax : deltaLoc ≤ finiteMaximalReachableHorizonM p u₀ :=
        reachable_le_finiteMaximalReachableHorizonM hbdd hreach₁
      obtain ⟨gu, gv, hgsol, hgtrace⟩ :=
        realize_at_finiteMaximalReachableHorizonM_of_overlapUnique
          huniq hbdd hne
      have hHT : 5 * T / 4 <
          finiteMaximalReachableHorizonM p u₀ := by
        have h1 : 5 * T / 4 < 5 * (deltaLoc / 4) / 4 := by linarith
        have h2 : 5 * (deltaLoc / 4) / 4 < deltaLoc := by linarith
        linarith [hdeltaLocMax]
      have hpast : ReachablePastM p u₀
          (finiteMaximalReachableHorizonM p u₀) :=
        paper3_reachablePastM_of_finite_stable_bootstrap
          p hsigmaStrong hsigma1 heq hgap hT hCL hCLlip hcontract
            hu₀ (by simpa [delta] using hclose) hHT hgsol hgtrace
      exact not_reachablePast_finiteMaximalReachableHorizonM hbdd hpast
    · exact reachableArbitrarilyLongM_of_not_bddAbove hbdd
  obtain ⟨u, v, hglobal, htrace⟩ :=
    globalSolutionM_of_reachableArbitrarilyLong_of_overlapUniqueAt
      huniq hreach
  exact ⟨u, v, hglobal, htrace⟩
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Stage B on the faithful general-`m` unit interval: weak sup-small
perturbations of a positive logistic equilibrium converge exponentially in
the physical `C¹` gauge after a uniform positive delay. -/
theorem intervalDomainM_weakSupEventualSpectralSemigroupOrbitBound
    (p : CM2Params) :
    IntervalDomainMWeakSupEventualSpectralSemigroupOrbitBound p :=
  intervalDomainM_weakSupEventualSpectralSemigroupOrbitBound_of_basinEntry
    p (intervalDomainMSupToStrongBasinEntry p)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Fully discharged faithful general-`m` Stage B.  The global orbit is
produced from faithful local existence and finite-horizon stability; the final
radius is the minimum of the orbit radius and the genuine global-existence
radius. -/
theorem
    intervalDomainM_eventualLocallyExponentiallyStableFromSup_of_equilibrium_and_linear_stability
    (p : CM2Params)
    {uStar vStar : ℝ}
    (ha : 0 < p.a)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hstable :
      LinearlyStable unitIntervalNeumannSpectrum p uStar vStar) :
    EventualLocallyExponentiallyStableFromSup
      intervalDomainM p intervalDomainMSectorialStabilityNorms uStar vStar := by
  rcases intervalDomainM_weakSupEventualSpectralSemigroupOrbitBound p
      uStar vStar ha heq hstable with
    ⟨deltaOrbit, hdeltaOrbit, C, hC, rate, hrate, t₀, ht₀, hbound⟩
  rcases intervalDomainM_smallDataGlobalExistence_of_linearlyStable
      p ha heq hstable with
    ⟨deltaGlobal, hdeltaGlobal, hglobalExistence⟩
  let delta := min deltaOrbit deltaGlobal
  have hdelta : 0 < delta := by
    simpa [delta] using lt_min hdeltaOrbit hdeltaGlobal
  refine ⟨delta, hdelta, C, hC, rate, hrate, t₀, ht₀, ?_⟩
  intro u₀ hu₀ hclose
  have hcloseOrbit : SupCloseToConstant intervalDomainM u₀ uStar deltaOrbit :=
    lt_of_lt_of_le hclose.lt (by dsimp [delta]; exact min_le_left _ _)
  have hcloseGlobal : SupCloseToConstant intervalDomainM u₀ uStar deltaGlobal :=
    lt_of_lt_of_le hclose.lt (by dsimp [delta]; exact min_le_right _ _)
  obtain ⟨u, v, hglobal, htrace⟩ :=
    hglobalExistence u₀ hu₀ hcloseGlobal
  refine ⟨u, v, hglobal, htrace, ?_⟩
  intro t ht
  exact hbound u₀ hu₀ hcloseOrbit u v hglobal htrace t ht
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The positive stable branch of the faithful general-`m` Theorem 2.2 with
small-data global existence discharged by the all-exponent continuation
producer. -/
theorem intervalDomainM_Theorem_2_2_positiveEventual_branch_of_critical_spectrum
    (p : CM2Params)
    (C : Paper3Constants intervalDomainM p)
    (hC :
      Paper3ConstantsUsesCriticalSpectrum
        unitIntervalNeumannSpectrum p C)
    (ha : 0 < p.a) (hb : 0 < p.b) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    p.χ₀ < C.chiCritical eq.1 →
      LinearlyStable unitIntervalNeumannSpectrum p eq.1 eq.2 ∧
      EventualLocallyExponentiallyStableFromSup
        intervalDomainM p intervalDomainMSectorialStabilityNorms eq.1 eq.2 := by
  dsimp
  intro hchi
  have hstable :
      LinearlyStable unitIntervalNeumannSpectrum p
        (positiveEquilibrium p ⟨ha, hb⟩).1
        (positiveEquilibrium p ⟨ha, hb⟩).2 :=
    hC.positiveEquilibrium_linearlyStable
      unitIntervalNeumannSpectrum_hasNeumannSpectrum ha hb hchi
  exact ⟨hstable,
    intervalDomainM_eventualLocallyExponentiallyStableFromSup_of_equilibrium_and_linear_stability
      p ha (paper3ConstantEquilibrium_positive p ha hb) hstable⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Complete faithful general-`m` eventual Theorem 2.2 on the positive
logistic parameter slice.  The two minimal branches are vacuous because
`p.a > 0`. -/
theorem intervalDomainM_Theorem_2_2_Eventual_positiveLogistic_of_critical_spectrum
    (p : CM2Params)
    (haP : 0 < p.a) (hbP : 0 < p.b)
    (C : Paper3Constants intervalDomainM p)
    (hC :
      Paper3ConstantsUsesCriticalSpectrum
        unitIntervalNeumannSpectrum p C) :
    Theorem_2_2_EventualExponentialStability
      intervalDomainM p unitIntervalNeumannSpectrum
        intervalDomainMSectorialStabilityNorms C := by
  refine Theorem_2_2_EventualExponentialStability.of_parts ?_ ?_ ?_ ?_
  · intro ha hb
    dsimp
    intro hchi
    have hbranch :=
      intervalDomainM_Theorem_2_2_positiveEventual_branch_of_critical_spectrum
        p C hC ha hb hchi
    rcases hbranch with
      ⟨hstable, delta, hdelta, A, hA, rate, hrate, t₀, ht₀, hmain⟩
    exact
      ⟨hstable, delta, hdelta, A, hA, rate, hrate, t₀, ht₀, hmain⟩
  · intro ha hb
    dsimp
    intro hchi
    exact hC.positiveEquilibrium_linearlyUnstable
      unitIntervalNeumannSpectrum_hasNeumannSpectrum ha hb hchi
  · intro _ha0 hb0
    exact False.elim ((ne_of_gt hbP) hb0)
  · intro ha0 _hb0
    exact False.elim ((ne_of_gt haP) ha0)
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Global-orbit wrapper for mass-constrained faithful finite-window
smoothing. -/
theorem weakRestartM_target_uniform_mass_X2Rho
    {p : CM2Params} {uStar vStar T delta gap rho : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (D : IntervalDomainMWeakSupRestartWindowData p uStar T delta u)
    (ha0 : p.a = 0) (hb0 : p.b = 0)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomainM u uStar)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (hdelta : 0 ≤ delta) (hdeltaStar : delta ≤ uStar / 16)
    (hdeltaOne : 4 * delta ≤ 1)
    (hrho : 0 < rho) (hrho1 : rho < 1) :
    IntervalDomainX2SigmaPerturbation rho uStar (u T) ∧
      intervalDomainX2SigmaDistance rho uStar (u T) ≤
        paper3WeakWindowStrongSmoothingBoundGeneralM
          p uStar vStar T gap rho heq := by
  let H : ℝ := D.a + T + 1
  have hT : 0 < T := by linarith [D.a_pos, D.a_lt_half]
  have hH : 0 < H := by dsimp [H]; linarith [D.a_pos, hT]
  have haTH : D.a + T < H := by dsimp [H]; linarith
  exact weakRestartM_target_uniform_mass_X2Rho_of_solution
    D ha0 hb0 heq hgap hmass (hglobal H hH) haTH
      hdelta hdeltaStar hdeltaOne hrho hrho1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Positivity of the faithful explicit basin radius requires only positivity
of the relevant (full or mass-constrained) spectral gap. -/
theorem paper3WeakSupBasinDeltaGeneralM_pos_of_gap_pos
    (p : CM2Params) {sigma uStar vStar T gap : ℝ}
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : 0 < gap) (hT : 0 < T) :
    0 < paper3WeakSupBasinDeltaGeneralM
      p sigma uStar vStar T gap heq := by
  let rho := (sigma + 1) / 2
  let theta := sigma / rho
  let q := 1 - theta
  let H := paper3WeakWindowStrongSmoothingBoundGeneralM
    p uStar vStar T gap rho heq
  let R := intervalDomainStrongBootstrapRadiusGeneralM
    p sigma uStar vStar gap heq
  have hsigma : 0 < sigma := by linarith
  have hrho : 0 < rho := by dsimp [rho]; linarith
  have hsigmaRho : sigma < rho := by dsimp [rho]; linarith
  have hrho1 : rho < 1 := by dsimp [rho]; linarith
  have htheta : 0 < theta := div_pos hsigma hrho
  have htheta1 : theta < 1 := (div_lt_one hrho).2 hsigmaRho
  have hq : 0 < q := by dsimp [q]; linarith
  have hH : 0 < H := by
    simpa [H] using paper3WeakWindowStrongSmoothingBoundGeneralM_pos
      p heq hT hgap hrho hrho1
  have hR : 0 < R := by
    simpa [R] using intervalDomainStrongBootstrapRadiusGeneralM_pos
      p heq hgap hsigma hsigma1
  have hHpow : 0 ≤ H ^ theta := Real.rpow_nonneg hH.le _
  have hratio : 0 < (R / 2) / (1 + H ^ theta) := by positivity
  have hroot : 0 < ((R / 2) / (1 + H ^ theta)) ^ (1 / q) :=
    Real.rpow_pos_of_pos hratio _
  unfold paper3WeakSupBasinDeltaGeneralM
  dsimp only
  exact lt_min (div_pos heq.u_pos (by norm_num))
    (lt_min (by norm_num) (div_pos hroot (by norm_num)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful explicit radius satisfies the interpolation inequality for
any positive spectral gap, including the nonzero-mode gap of the minimal
model. -/
theorem paper3WeakSupBasinDeltaGeneralM_interpolation_bound_of_gap_pos
    (p : CM2Params) {sigma uStar vStar T gap : ℝ}
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : 0 < gap) (hT : 0 < T) :
    let rho := (sigma + 1) / 2
    let theta := sigma / rho
    let q := 1 - theta
    let H := paper3WeakWindowStrongSmoothingBoundGeneralM
      p uStar vStar T gap rho heq
    let R := intervalDomainStrongBootstrapRadiusGeneralM
      p sigma uStar vStar gap heq
    (8 * paper3WeakSupBasinDeltaGeneralM
          p sigma uStar vStar T gap heq) ^ q * H ^ theta ≤ R / 2 := by
  dsimp only
  let rho := (sigma + 1) / 2
  let theta := sigma / rho
  let q := 1 - theta
  let H := paper3WeakWindowStrongSmoothingBoundGeneralM
    p uStar vStar T gap rho heq
  let R := intervalDomainStrongBootstrapRadiusGeneralM
    p sigma uStar vStar gap heq
  let delta := paper3WeakSupBasinDeltaGeneralM
    p sigma uStar vStar T gap heq
  have hsigma : 0 < sigma := by linarith
  have hrho : 0 < rho := by dsimp [rho]; linarith
  have hsigmaRho : sigma < rho := by dsimp [rho]; linarith
  have hrho1 : rho < 1 := by dsimp [rho]; linarith
  have htheta : 0 < theta := div_pos hsigma hrho
  have htheta1 : theta < 1 := (div_lt_one hrho).2 hsigmaRho
  have hq : 0 < q := by dsimp [q]; linarith
  have hH : 0 < H := by
    simpa [H] using paper3WeakWindowStrongSmoothingBoundGeneralM_pos
      p heq hT hgap hrho hrho1
  have hR : 0 < R := by
    simpa [R] using intervalDomainStrongBootstrapRadiusGeneralM_pos
      p heq hgap hsigma hsigma1
  have hdelta : 0 < delta := by
    simpa [delta] using paper3WeakSupBasinDeltaGeneralM_pos_of_gap_pos
      p hsigmaStrong hsigma1 heq hgap hT
  let E := H ^ theta
  have hE : 0 ≤ E := Real.rpow_nonneg hH.le _
  let ratio := (R / 2) / (1 + E)
  have hratio : 0 < ratio := by dsimp [ratio]; positivity
  let root := ratio ^ (1 / q)
  have hroot : 0 < root := Real.rpow_pos_of_pos hratio _
  have hdeltaRoot : 8 * delta ≤ root := by
    have hle : delta ≤ root / 8 := by
      dsimp [delta, paper3WeakSupBasinDeltaGeneralM]
      exact (min_le_right _ _).trans (min_le_right _ _)
    nlinarith
  have hpow : (8 * delta) ^ q ≤ root ^ q :=
    Real.rpow_le_rpow (mul_nonneg (by norm_num) hdelta.le)
      hdeltaRoot hq.le
  have hrootPow : root ^ q = ratio := by
    dsimp [root]
    rw [← Real.rpow_mul hratio.le]
    have hmul : (1 / q) * q = 1 := by field_simp [hq.ne']
    rw [hmul, Real.rpow_one]
  calc
    (8 * delta) ^ q * H ^ theta = (8 * delta) ^ q * E := by rfl
    _ ≤ root ^ q * E := mul_le_mul_of_nonneg_right hpow hE
    _ = ratio * E := by rw [hrootPow]
    _ ≤ ratio * (1 + E) :=
      mul_le_mul_of_nonneg_left (by linarith) hratio.le
    _ = R / 2 := by
      dsimp [ratio]
      field_simp [show (1 + E) ≠ 0 by positivity]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Weak-sup entry into the faithful general-`m` strong bootstrap ball for
the minimal model on the physical-mass hyperplane. -/
theorem intervalDomainMassSupToStrongBasinEntryGeneralM
    (p : CM2Params) {sigma uStar vStar gap : ℝ}
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (ha0 : p.a = 0) (hb0 : p.b = 0)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap) :
    ∃ delta > 0, ∃ T > 0,
      ∀ u₀ : intervalDomainPoint → ℝ,
        PositiveInitialDatum intervalDomainM u₀ →
        SupCloseToConstant intervalDomainM u₀ uStar delta →
        ∀ u v : ℝ → intervalDomainPoint → ℝ,
          IsPaper2GlobalClassicalSolution intervalDomainM p u v →
          InitialTrace intervalDomainM u₀ u →
          HasEquilibriumMassOnPositiveTimes intervalDomainM u uStar →
            IntervalDomainX2SigmaPerturbation sigma uStar (u T) ∧
            intervalDomainX2SigmaDistance sigma uStar (u T) ≤
              intervalDomainStrongBootstrapRadiusGeneralM
                p sigma uStar vStar gap heq / 2 := by
  obtain ⟨T, hT, hwindow⟩ :=
    exists_intervalDomainMWeakSupRestartWindow p heq
  let rho := (sigma + 1) / 2
  let theta := sigma / rho
  let q := 1 - theta
  let Hbound := paper3WeakWindowStrongSmoothingBoundGeneralM
    p uStar vStar T gap rho heq
  let R := intervalDomainStrongBootstrapRadiusGeneralM
    p sigma uStar vStar gap heq
  let delta := paper3WeakSupBasinDeltaGeneralM
    p sigma uStar vStar T gap heq
  have hsigma : 0 < sigma := by linarith
  have hrho : 0 < rho := by dsimp [rho]; linarith
  have hsigmaRho : sigma < rho := by dsimp [rho]; linarith
  have hrho1 : rho < 1 := by dsimp [rho]; linarith
  have htheta : 0 < theta := div_pos hsigma hrho
  have htheta1 : theta < 1 := (div_lt_one hrho).2 hsigmaRho
  have hq : 0 < q := by dsimp [q]; linarith
  have hdelta : 0 < delta := by
    simpa [delta] using paper3WeakSupBasinDeltaGeneralM_pos_of_gap_pos
      p hsigmaStrong hsigma1 heq hgap.1 hT
  have hdeltaStar : delta ≤ uStar / 16 := by
    simpa [delta] using paper3WeakSupBasinDeltaGeneralM_le_equilibrium
      p sigma uStar vStar T gap heq
  have hdeltaQuarter : delta ≤ 1 / 4 := by
    simpa [delta] using paper3WeakSupBasinDeltaGeneralM_le_quarter
      p sigma uStar vStar T gap heq
  have hdeltaOne : 4 * delta ≤ 1 := by linarith
  have hHbound : 0 < Hbound := by
    simpa [Hbound] using paper3WeakWindowStrongSmoothingBoundGeneralM_pos
      p heq hT hgap.1 hrho hrho1
  have hR : 0 < R := by
    simpa [R] using intervalDomainStrongBootstrapRadiusGeneralM_pos
      p heq hgap.1 hsigma hsigma1
  refine ⟨delta, hdelta, T, hT, ?_⟩
  intro u₀ hu₀ hclose u v hglobal htrace hmass
  rcases hwindow delta hdelta hdeltaStar u₀ hu₀ hclose
      u v hglobal htrace with ⟨D⟩
  have hhigh := weakRestartM_target_uniform_mass_X2Rho
    D ha0 hb0 heq hgap hmass hglobal hdelta.le hdeltaStar
      hdeltaOne hrho hrho1
  let rtarget := T - D.a
  have htargetMem : rtarget ∈ Set.Icc (0 : ℝ) T := by
    dsimp [rtarget]
    constructor
    · linarith [D.a_le_quarter, hT]
    · linarith [D.a_pos]
  have htarget0Raw := weakRestartM_perturbationCoeff_L2
    D hglobal hdelta.le htargetMem
  have htarget0 :
      Summable (fun n : ℕ =>
        ‖intervalDomainPerturbationCosineCoeff uStar (u T) n‖ ^ 2) ∧
      coeffL2Norm (intervalDomainPerturbationCosineCoeff uStar (u T)) ≤
        8 * delta := by
    simpa [rtarget] using htarget0Raw
  have hinterpEnergy := fractionalPowerEnergy_interpolation
    hsigma hsigmaRho htarget0.1 hhigh.1
  have hmem : IntervalDomainX2SigmaPerturbation sigma uStar (u T) := by
    simpa [IntervalDomainX2SigmaPerturbation] using hinterpEnergy.1
  have hinterp := fractionalPowerNorm_interpolation
    hsigma hsigmaRho htarget0.1 hhigh.1
  have hcoeffPow :
      coeffL2Norm (intervalDomainPerturbationCosineCoeff uStar (u T)) ^ q ≤
        (8 * delta) ^ q :=
    Real.rpow_le_rpow (coeffL2Norm_nonneg _) htarget0.2 hq.le
  have hhighPow :
      intervalDomainX2SigmaDistance rho uStar (u T) ^ theta ≤
        Hbound ^ theta :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _)
      (by simpa [Hbound] using hhigh.2) htheta.le
  have hproduct :
      coeffL2Norm (intervalDomainPerturbationCosineCoeff uStar (u T)) ^ q *
          intervalDomainX2SigmaDistance rho uStar (u T) ^ theta ≤
        (8 * delta) ^ q * Hbound ^ theta :=
    mul_le_mul hcoeffPow hhighPow
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      (Real.rpow_nonneg (mul_nonneg (by norm_num) hdelta.le) _)
  have hchosen : (8 * delta) ^ q * Hbound ^ theta ≤ R / 2 := by
    simpa [delta, rho, theta, q, Hbound, R] using
      paper3WeakSupBasinDeltaGeneralM_interpolation_bound_of_gap_pos
        p hsigmaStrong hsigma1 heq hgap.1 hT
  refine ⟨hmem, ?_⟩
  calc
    intervalDomainX2SigmaDistance sigma uStar (u T) ≤
        coeffL2Norm (intervalDomainPerturbationCosineCoeff uStar (u T)) ^ q *
          intervalDomainX2SigmaDistance rho uStar (u T) ^ theta := by
      simpa [intervalDomainX2SigmaDistance, q, theta] using hinterp
    _ ≤ (8 * delta) ^ q * Hbound ^ theta := hproduct
    _ ≤ R / 2 := hchosen
    _ = intervalDomainStrongBootstrapRadiusGeneralM
        p sigma uStar vStar gap heq / 2 := by rfl
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful minimal-model mass is constant before the classical horizon:
the datum mass propagates to every positive time.  Valid for every exponent
`m > 0`, because the flux is in divergence form with Neumann boundary. -/
theorem intervalDomainM_minimal_mass_eq_initial_before
    (p : CM2Params) {H t : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p H u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (ht0 : 0 < t) (htH : t < H) :
    intervalDomain.integral (u t) = intervalDomain.integral u₀ := by
  apply le_antisymm
  · exact mass_le_initial_of_a_eq_b_eq_zero
      ha0 hb0 hu₀ hsol htrace ht0 htH
  · let M : ℝ → ℝ := fun s => intervalDomain.integral (u s)
    have hdiff : DifferentiableOn ℝ M (Set.Ioo (0 : ℝ) H) := by
      intro s hs
      exact (mass_hasDerivAt hsol hs.1 hs.2).differentiableAt.differentiableWithinAt
    have hzero : ∀ s ∈ Set.Ioo (0 : ℝ) H, deriv M s = 0 := by
      intro s hs
      simpa [M, ha0, hb0] using mass_derivative_eq_logistic hsol hs.1 hs.2
    have hconst : ∀ s₁ ∈ Set.Ioo (0 : ℝ) H, ∀ s₂ ∈ Set.Ioo (0 : ℝ) H,
        M s₁ = M s₂ := fun s₁ hs₁ s₂ hs₂ =>
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        hdiff hzero hs₁ hs₂
    have hinit := mass_tendsto_initial hu₀ hsol htrace
    by_contra hnot
    push Not at hnot
    let eps : ℝ := intervalDomain.integral u₀ - M t
    have heps : 0 < eps := by dsimp [eps]; linarith
    obtain ⟨δ, hδ, hnear⟩ := hinit (eps / 2) (by linarith)
    let s := min (δ / 2) (H / 2)
    have hs0 : 0 < s := lt_min (by linarith) (by linarith [hsol.T_pos])
    have hsδ : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hsH : s < H :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith [hsol.T_pos])
    have habs := hnear s hs0 hsδ hsH
    have hts : intervalDomain.integral (u t) =
        intervalDomain.integral (u s) := by
      simpa [M] using hconst t ⟨ht0, htH⟩ s ⟨hs0, hsH⟩
    rw [← hts] at habs
    rw [abs_of_neg (by linarith)] at habs
    dsimp [eps] at habs
    linarith
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The datum mass and the exact faithful minimal-model mass ODE give the
physical positive-time mass interface on a constructed global solution. -/
theorem intervalDomainM_minimal_hasEquilibriumMassOnPositiveTimes_of_trace
    (p : CM2Params) {uStar : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hmass₀ : intervalDomainM.integral u₀ = intervalDomainM.volume * uStar) :
    HasEquilibriumMassOnPositiveTimes intervalDomainM u uStar := by
  intro t ht0
  let H : ℝ := t + 1
  have hH : 0 < H := by dsimp [H]; linarith
  have htH : t < H := by dsimp [H]; linarith
  calc
    intervalDomainM.integral (u t) = intervalDomainM.integral u₀ :=
      intervalDomainM_minimal_mass_eq_initial_before
        p ha0 hb0 hu₀ (hglobal H hH) htrace ht0 htH
    _ = intervalDomainM.volume * uStar := hmass₀
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Fully discharged faithful general-`m` Stage B for the neutral minimal
equilibrium.  The small-data global orbit and its physical mass are
constructed internally. -/
theorem
intervalDomainM_eventualMassConstrainedExpStabilityFromSup_of_equilibrium_and_linear_stability
    (p : CM2Params) (ha0 : p.a = 0) (hb0 : p.b = 0)
    {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hstable : LinearlyStable unitIntervalNeumannSpectrum p uStar vStar) :
    EventualMassConstrainedLocallyExponentiallyStableFromSup
      intervalDomainM p intervalDomainMSectorialStabilityNorms
        uStar vStar := by
  obtain ⟨gap, hgap0, hgap⟩ :=
    unitIntervalLinearMassSpectralGap_of_linearlyStable p heq hstable
  obtain ⟨deltaGlobal, hdeltaGlobal, hglobalExistence⟩ :=
    intervalDomainM_massConstrainedSmallDataGlobalExistence_of_linearlyStable
      p ha0 hb0 heq hstable
  let sigma : ℝ := 7 / 8
  have hsigmaStrong : 3 / 4 < sigma := by norm_num [sigma]
  have hsigma1 : sigma < 1 := by norm_num [sigma]
  obtain ⟨deltaEntry, hdeltaEntry, T, hT, hentry⟩ :=
    intervalDomainMassSupToStrongBasinEntryGeneralM
      p hsigmaStrong hsigma1 ha0 hb0 heq hgap
  let delta := min deltaGlobal deltaEntry
  have hdelta : 0 < delta := lt_min hdeltaGlobal hdeltaEntry
  let R := intervalDomainStrongBootstrapRadiusGeneralM
    p sigma uStar vStar gap heq
  let rate := gap / 4
  let Cu := intervalDomainX2SigmaValueTrace sigma +
    intervalDomainX2SigmaDerivativeTrace sigma
  let Cv := 4 * paper3UniformSignalStrongConstant p uStar heq.u_pos *
    intervalDomainX2SigmaC1Envelope sigma
  let C := (1 + Cu + Cv) * R * Real.exp (rate * T)
  have hR : 0 < R := by
    simpa [R] using intervalDomainStrongBootstrapRadiusGeneralM_pos
      p heq hgap.1 (by norm_num [sigma] : 0 < sigma) hsigma1
  have hrate : 0 < rate := by dsimp [rate]; linarith
  have hCu : 0 ≤ Cu := by
    dsimp [Cu]
    exact add_nonneg (intervalDomainX2SigmaValueTrace_nonneg sigma)
      (intervalDomainX2SigmaDerivativeTrace_nonneg sigma)
  have hCv : 0 ≤ Cv := by
    dsimp [Cv]
    exact mul_nonneg
      (mul_nonneg (by norm_num)
        (paper3UniformSignalStrongConstant_pos p uStar heq.u_pos).le)
      (intervalDomainX2SigmaC1Envelope_pos sigma).le
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos (by linarith) hR) (Real.exp_pos _)
  refine ⟨delta, hdelta, C, hC, rate, hrate, T, hT, ?_⟩
  intro u₀ hu₀ hclose hmass₀
  have hcloseGlobal : SupCloseToConstant
      intervalDomainM u₀ uStar deltaGlobal :=
    lt_of_lt_of_le hclose.lt (by dsimp [delta]; exact min_le_left _ _)
  have hcloseEntry : SupCloseToConstant
      intervalDomainM u₀ uStar deltaEntry :=
    lt_of_lt_of_le hclose.lt (by dsimp [delta]; exact min_le_right _ _)
  obtain ⟨u, v, hglobal, htrace⟩ :=
    hglobalExistence u₀ hu₀ hcloseGlobal hmass₀
  have hmass :=
    intervalDomainM_minimal_hasEquilibriumMassOnPositiveTimes_of_trace
      p ha0 hb0 hu₀ hglobal htrace hmass₀
  have hrestart :=
    hentry u₀ hu₀ hcloseEntry u v hglobal htrace hmass
  refine ⟨u, v, hglobal, htrace, ?_⟩
  simpa [sigma, R, rate, Cu, Cv, C] using
    intervalDomainM_minimal_eventualC1_of_X2Sigma_restart_of_massGap
      p ha0 hb0 heq hgap hglobal hmass hT hrestart.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Complete faithful general-`m` stable branch at a neutral
mass-parametrized equilibrium. -/
theorem intervalDomainM_Theorem_2_2_minimalEventual_branch_of_critical_spectrum_and_subcritical_chi
    (p : CM2Params) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (C : Paper3Constants intervalDomainM p)
    (hC : Paper3ConstantsUsesCriticalSpectrum
      unitIntervalNeumannSpectrum p C)
    {uStar : ℝ} (huStar : 0 < uStar)
    (hchi : p.χ₀ < C.chiCritical uStar) :
    let eq := minimalEquilibrium p uStar
    LinearlyStable unitIntervalNeumannSpectrum p eq.1 eq.2 ∧
      EventualMassConstrainedLocallyExponentiallyStableFromSup
        intervalDomainM p intervalDomainMSectorialStabilityNorms
          eq.1 eq.2 := by
  dsimp
  have hstable : LinearlyStable unitIntervalNeumannSpectrum p
      (minimalEquilibrium p uStar).1 (minimalEquilibrium p uStar).2 :=
    hC.minimalEquilibrium_linearlyStable
      unitIntervalNeumannSpectrum_hasNeumannSpectrum huStar hchi
  exact ⟨hstable,
    intervalDomainM_eventualMassConstrainedExpStabilityFromSup_of_equilibrium_and_linear_stability
      p ha0 hb0
        (paper3ConstantEquilibrium_minimal p ha0 hb0 uStar huStar) hstable⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Faithful general-`m` eventual Theorem 2.2 on the neutral minimal
parameter slice. -/
theorem intervalDomainM_Theorem_2_2_Eventual_minimal_of_critical_spectrum
    (p : CM2Params) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (C : Paper3Constants intervalDomainM p)
    (hC : Paper3ConstantsUsesCriticalSpectrum
      unitIntervalNeumannSpectrum p C) :
    Theorem_2_2_EventualExponentialStability
      intervalDomainM p unitIntervalNeumannSpectrum
        intervalDomainMSectorialStabilityNorms C := by
  refine Theorem_2_2_EventualExponentialStability.of_parts ?_ ?_ ?_ ?_
  · intro ha _hb
    exact False.elim ((ne_of_gt ha) ha0)
  · intro ha _hb
    exact False.elim ((ne_of_gt ha) ha0)
  · intro _ha0 _hb0 uStar huStar
    dsimp
    intro hchi
    exact
      intervalDomainM_Theorem_2_2_minimalEventual_branch_of_critical_spectrum_and_subcritical_chi
      p ha0 hb0 C hC huStar hchi
  · intro _ha0 _hb0 uStar huStar
    dsimp
    intro hchi
    exact hC.minimalEquilibrium_linearlyUnstable
      unitIntervalNeumannSpectrum_hasNeumannSpectrum huStar hchi
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params)
    (C : Paper3Constants intervalDomainM p)
    (hC : Paper3ConstantsUsesCriticalSpectrum
      unitIntervalNeumannSpectrum p C) :
    Theorem_2_2_EventualExponentialStability
      intervalDomainM p unitIntervalNeumannSpectrum
        intervalDomainMSectorialStabilityNorms C := by
  by_cases hpos : 0 < p.a ∧ 0 < p.b
  · exact intervalDomainM_Theorem_2_2_Eventual_positiveLogistic_of_critical_spectrum
      p hpos.1 hpos.2 C hC
  by_cases hzero : p.a = 0 ∧ p.b = 0
  · exact intervalDomainM_Theorem_2_2_Eventual_minimal_of_critical_spectrum
      p hzero.1 hzero.2 C hC
  refine Theorem_2_2_EventualExponentialStability.of_parts ?_ ?_ ?_ ?_
  · intro ha hb
    exact False.elim (hpos ⟨ha, hb⟩)
  · intro ha hb
    exact False.elim (hpos ⟨ha, hb⟩)
  · intro ha0 hb0
    exact False.elim (hzero ⟨ha0, hb0⟩)
  · intro ha0 hb0
    exact False.elim (hzero ⟨ha0, hb0⟩)
