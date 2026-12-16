-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_Theorem_2_3_EventualGlobalStability
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:55:55.094585+00:00
-- url     : https://prove2.me/submissions/5f7e1b2b-f4c6-490a-9a7c-dc5c9455ed96

import Definitions.hex_4b.hex_94.Def_Chemotaxis_PDE_Interval_FractionalPowerInterpolation
import Definitions.hex_fb.hex_de.Def_Chemotaxis_Paper2_IntervalChiNegTrajBanach
import Definitions.hex_bf.hex_fa.Def_Chemotaxis_Paper2_IntervalSpectralBasicLemmas
import Definitions.hex_38.hex_ab.Def_Chemotaxis_Paper3_IntervalDomainMWeakSupBasinEntry
import Definitions.hex_a6.hex_49.Def_Chemotaxis_Paper3_IntervalDomainNegativeSensitivityMassConvergence
import Definitions.hex_25.hex_56.Def_Chemotaxis_Paper3_IntervalDomainNonlinearStrongEstimate
import Definitions.hex_c6.hex_af.Def_Chemotaxis_Paper3_IntervalDomainTailReactionCoercivity
import Mathlib
import Theorems.hex_0d.hex_a1.Thm_Chemotaxis_MaxPrincipleAtoms_sliceMax_dini_of_argmax_bound
import Theorems.hex_7c.hex_ae.Thm_Chemotaxis_Paper2_IntervalDomainMChiNonpos_boundary_max_point_left_M
import Theorems.hex_0c.hex_4a.Thm_Chemotaxis_Paper2_IntervalDomainMChiNonpos_boundary_max_point_right_M
import Theorems.hex_3b.hex_8d.Thm_Chemotaxis_Paper2_IntervalDomainMChiNonpos_interior_max_point_of_solution_M
import Theorems.hex_fe.hex_ce.Thm_Chemotaxis_Paper2_IntervalDomainMContinuation_timeShiftInitialTraceM
import Theorems.hex_1f.hex_7b.Thm_Chemotaxis_Paper2_IntervalDomainM_semigroupRestartDuhamelM_continuousOn_IccM
import Theorems.hex_3e.hex_17.Thm_Chemotaxis_Paper2_IntervalDomainM_solution_v_rawCoeff_ellipticM
import Theorems.hex_66.hex_55.Thm_Chemotaxis_Paper2_TimeShift_regularityTimeShiftWorks
import Theorems.hex_f2.hex_72.Thm_Chemotaxis_Paper3_intervalDomainMWeakSupRestartWindowData_of_contraction_of_solution
import Theorems.hex_a3.hex_f0.Thm_Chemotaxis_Paper3_intervalDomainM_chiNonpos_uniform_u_converges
import Theorems.hex_12.hex_a6.Thm_Chemotaxis_Paper3_intervalDomainM_eventualC1_of_lateSupClose
import Theorems.hex_50.hex_d3.Thm_Chemotaxis_Paper3_intervalDomainM_minimal_argmax_uniform_strict_slope
import Theorems.hex_c2.hex_36.Thm_Chemotaxis_Paper3_intervalDomainM_minimal_chiZero_supNorm_unit_drop
import Theorems.hex_5b.hex_5e.Thm_Chemotaxis_Paper3_intervalDomainM_minimal_eventualC1_of_X2Sigma_restart_of_massGap
import Theorems.hex_da.hex_7c.Thm_Chemotaxis_Paper3_interval_holder_mass_lower_of_sSup_ge_half
import Theorems.hex_b2.hex_09.Thm_Chemotaxis_Paper3_weakRestartM_target_uniform_mass_X2Rho_of_solution

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The spatial maximum is attained and bounds slices from above. -/
theorem sliceMax_isMaxOn {F : ℝ → ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Icc a b)
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      F t x = sSup (F t '' Set.Icc (0:ℝ) 1) := by
  have hslice : ContinuousOn (F t) (Set.Icc (0:ℝ) 1) := by
    intro x hx
    exact ((hF (t, x) ⟨ht, hx⟩).comp
      (Continuous.continuousWithinAt (by fun_prop))
      (fun y hy => ⟨ht, hy⟩) : ContinuousWithinAt (fun y => F t y) _ x)
  have himg : IsCompact (F t '' Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice
  have hne : (F t '' Set.Icc (0:ℝ) 1).Nonempty :=
    ⟨F t 0, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x, hx, hxeq⟩ := himg.sSup_mem hne
  exact ⟨x, hx, hxeq⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Continuity of the maximum trajectory** on a compact slab. -/
theorem sliceMax_continuousOn {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t => sSup (F t '' Set.Icc (0:ℝ) 1))
      (Set.Icc a b) := by
  have hcpt : IsCompact (Set.Icc a b ×ˢ Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hcpt.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hmod⟩ := huc (ε / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro s hs hst
  have hkey : ∀ r r' : ℝ, r ∈ Set.Icc a b → r' ∈ Set.Icc a b →
      dist r r' < δ →
      sSup (F r' '' Set.Icc (0:ℝ) 1)
        ≤ sSup (F r '' Set.Icc (0:ℝ) 1) + ε / 2 := by
    intro r r' hr hr' hrr'
    obtain ⟨x', hx', hx'eq⟩ := sliceMax_isMaxOn hr' hF
    have hbdd : BddAbove (F r '' Set.Icc (0:ℝ) 1) := by
      have hslice : ContinuousOn (F r) (Set.Icc (0:ℝ) 1) := by
        intro x hx
        exact ((hF (r, x) ⟨hr, hx⟩).comp
          (Continuous.continuousWithinAt (by fun_prop))
          (fun y hy => ⟨hr, hy⟩) :
            ContinuousWithinAt (fun y => F r y) _ x)
      exact (isCompact_Icc.image_of_continuousOn hslice).bddAbove
    have hmem : F r x' ∈ F r '' Set.Icc (0:ℝ) 1 :=
      Set.mem_image_of_mem _ hx'
    have h1 : F r x' ≤ sSup (F r '' Set.Icc (0:ℝ) 1) := le_csSup hbdd hmem
    have h2 : dist (F r' x') (F r x') < ε / 2 := by
      have := hmod (r', x') ⟨hr', hx'⟩ (r, x') ⟨hr, hx'⟩ ?_
      · simpa [Function.uncurry] using this
      · rw [Prod.dist_eq]
        simp only [dist_self]
        rw [max_eq_left dist_nonneg, dist_comm]
        exact hrr'
    rw [Real.dist_eq] at h2
    have h3 : F r' x' ≤ F r x' + ε / 2 := by
      have := (abs_lt.mp h2).2
      linarith
    rw [← hx'eq]
    linarith
  have hfwd := hkey t s ht hs (by rwa [dist_comm])
  have hbwd := hkey s t hs ht hst
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Set Filter Topology
noncomputable section
namespace Chemotaxis.MaxPrincipleAtoms
open Chemotaxis.IntervalDomain
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- For a nonnegative profile the abstract sup-norm equals the spatial `sSup`
of the lift over `[0,1]`. -/
theorem supNorm_eq_sSup_lift_image {f : intervalDomainPoint → ℝ}
    (hf : ∀ p, 0 ≤ f p) :
    intervalDomainSupNorm f
      = sSup ((fun x => intervalDomainLift f x) '' Set.Icc (0:ℝ) 1) := by
  have hset : Set.range (fun x : intervalDomainPoint => |f x|)
      = (fun x => intervalDomainLift f x) '' Set.Icc (0:ℝ) 1 := by
    ext r
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, q.2, by simp [intervalDomainLift, abs_of_nonneg (hf q)]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, by simp [intervalDomainLift, hx, abs_of_nonneg (hf ⟨x, hx⟩)]⟩
  rw [intervalDomainSupNorm, hset]
end Chemotaxis.MaxPrincipleAtoms
end
end

section
open Filter Topology
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainPoint intervalDomainSupNorm)
noncomputable section
namespace Chemotaxis.Paper2.Lemma31Heat
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Max-side Grönwall reduction (reusable).**  If the sup-norm
trajectory `M(t) := ‖u(t)‖_∞` is continuous on `Ioo 0 T` and does not
increase to the right (one-sided Dini condition), then `M` is
non-increasing on `Ioo 0 T`.  The parabolic-maximum-principle conclusion
stripped of PDE content; the PDE enters only through the Dini hypothesis
(at the argmax, `∂ₜu ≤ 0`, established above for `χ₀ ≤ 0`, `a = b = 0`). -/
theorem supNorm_nonincreasing_of_dini
    {u : ℝ → intervalDomainPoint → ℝ} {T : ℝ}
    (hcont : ContinuousOn (fun t => intervalDomainSupNorm (u t))
      (Set.Ioo (0 : ℝ) T))
    (hDini : ∀ x ∈ Set.Ioo (0 : ℝ) T, ∀ r : ℝ, 0 < r →
      ∃ᶠ z in nhdsWithin x (Set.Ioi x),
        (z - x)⁻¹ * (intervalDomainSupNorm (u z)
          - intervalDomainSupNorm (u x)) < r) :
    SupNormNonincreasingOn intervalDomain u (Set.Ioo (0 : ℝ) T) := by
  intro t₁ ht₁ t₂ ht₂ hle
  set M : ℝ → ℝ := fun t => intervalDomainSupNorm (u t) with hM_def
  have hsub : Set.Icc t₁ t₂ ⊆ Set.Ioo (0 : ℝ) T := by
    intro s hs
    exact ⟨lt_of_lt_of_le ht₁.1 hs.1, lt_of_le_of_lt hs.2 ht₂.2⟩
  have hcont' : ContinuousOn M (Set.Icc t₁ t₂) := hcont.mono hsub
  have hgron := le_gronwallBound_of_liminf_deriv_right_le
    (f := M) (f' := fun _ => 0) (δ := M t₁) (K := 0) (ε := 0)
    (a := t₁) (b := t₂)
    hcont'
    (by
      intro x hx r hr
      have hxmem : x ∈ Set.Ioo (0 : ℝ) T :=
        hsub (Set.Ico_subset_Icc_self hx)
      exact hDini x hxmem r hr)
    (le_refl _)
    (by intro x _; simp)
  have hbx := hgron t₂ (Set.right_mem_Icc.mpr hle)
  rwa [gronwallBound_ε0, zero_mul, Real.exp_zero, mul_one] at hbx
end Chemotaxis.Paper2.Lemma31Heat
end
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
lemma PositiveGlobalBoundedSolution.classical
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2GlobalClassicalSolution D p u v :=
  h.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma PositiveGlobalBoundedSolution.bounded
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2Bounded D u :=
  h.2.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma HasNeumannSpectrum.eigenvalue_nonneg_of_ne_zero
    {S : SpectralData} (H : HasNeumannSpectrum S) {n : ℕ} (_hn : n ≠ 0) :
    0 ≤ S.eigenvalue n :=
  H.eigenvalue_nonneg n
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma sigma_neg_of_chi_nonpos_a_pos
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a)
    (huStar : 0 ≤ uStar) (hvStar : 0 ≤ vStar) (hlambda : 0 ≤ lambdaN) :
    sigma p uStar vStar lambdaN < 0 := by
  have hden_pos :
      0 < (1 + vStar) ^ p.β * (p.μ + lambdaN) := by
    exact mul_pos
      (Real.rpow_pos_of_pos (by linarith : 0 < 1 + vStar) _)
      (by linarith [p.hμ])
  have hfrac_nonneg :
      0 ≤
        (uStar ^ (p.m + p.γ - 1) * lambdaN) /
          ((1 + vStar) ^ p.β * (p.μ + lambdaN)) := by
    exact div_nonneg
      (mul_nonneg (Real.rpow_nonneg huStar _) hlambda)
      hden_pos.le
  have hchem_nonpos :
      p.χ₀ * p.ν * p.γ *
        ((uStar ^ (p.m + p.γ - 1) * lambdaN) /
          ((1 + vStar) ^ p.β * (p.μ + lambdaN))) ≤ 0 := by
    have hcoef_nonneg :
        0 ≤ p.ν * p.γ *
          ((uStar ^ (p.m + p.γ - 1) * lambdaN) /
            ((1 + vStar) ^ p.β * (p.μ + lambdaN))) := by
      exact mul_nonneg (mul_pos p.hν p.hγ).le hfrac_nonneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hχ hcoef_nonneg]
  have hchem_nonpos' :
      p.χ₀ * p.ν * p.γ * (uStar ^ (p.m + p.γ - 1) * lambdaN) /
          ((1 + vStar) ^ p.β * (p.μ + lambdaN)) ≤ 0 := by
    convert hchem_nonpos using 1
    ring
  unfold sigma
  nlinarith [mul_pos ha p.hα, hlambda, hchem_nonpos']
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma LinearlyStable_of_chi_nonpos_a_pos
    (S : SpectralData) (p : CM2Params) {uStar vStar : ℝ}
    (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a)
    (huStar : 0 ≤ uStar) (hvStar : 0 ≤ vStar)
    (heig_nonneg : ∀ n : ℕ, n ≠ 0 → 0 ≤ S.eigenvalue n) :
    LinearlyStable S p uStar vStar := by
  intro n hn
  exact sigma_neg_of_chi_nonpos_a_pos p hχ ha huStar hvStar (heig_nonneg n hn)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma positiveEquilibrium_linearlyStable_of_chi_nonpos
    (S : SpectralData) (p : CM2Params)
    (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    (heig_nonneg : ∀ n : ℕ, n ≠ 0 → 0 ≤ S.eigenvalue n) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    LinearlyStable S p eq.1 eq.2 := by
  dsimp
  exact LinearlyStable_of_chi_nonpos_a_pos S p hχ ha
    (positiveEquilibrium_fst_pos p ⟨ha, hb⟩).le
    (positiveEquilibrium_snd_pos p ⟨ha, hb⟩).le
    heig_nonneg
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma positiveEquilibrium_linearlyStable_of_chi_nonpos_neumann
    (S : SpectralData) (p : CM2Params)
    (H : HasNeumannSpectrum S)
    (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    LinearlyStable S p eq.1 eq.2 := by
  exact positiveEquilibrium_linearlyStable_of_chi_nonpos S p hχ ha hb
    (fun n hn => H.eigenvalue_nonneg_of_ne_zero hn)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma unitInterval_positiveEquilibrium_linearlyStable_of_chi_nonpos
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b) :
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    LinearlyStable unitIntervalNeumannSpectrum p eq.1 eq.2 := by
  exact positiveEquilibrium_linearlyStable_of_chi_nonpos_neumann
    unitIntervalNeumannSpectrum p unitIntervalNeumannSpectrum_hasNeumannSpectrum
    hχ ha hb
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
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open MeasureTheory
open scoped ENNReal lp
noncomputable section
namespace Chemotaxis.PDE.SectorialOperator
open Chemotaxis.IntervalDomain
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.Paper3
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- If the logistic damping coefficient is zero and the sensitivity is
nonpositive, the linearized growth is bounded above by the Neumann diffusion
rate. -/
theorem sigma_le_neg_lambda_of_chi_nonpos_a_eq_zero
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (hχ : p.χ₀ ≤ 0) (ha : p.a = 0)
    (huStar : 0 ≤ uStar) (hvStar : 0 ≤ vStar)
    (hlambda : 0 ≤ lambdaN) :
    sigma p uStar vStar lambdaN ≤ -lambdaN := by
  have hden_pos :
      0 < (1 + vStar) ^ p.β * (p.μ + lambdaN) := by
    exact mul_pos
      (Real.rpow_pos_of_pos (by linarith : 0 < 1 + vStar) _)
      (by linarith [p.hμ])
  have hfrac_nonneg :
      0 ≤
        (uStar ^ (p.m + p.γ - 1) * lambdaN) /
          ((1 + vStar) ^ p.β * (p.μ + lambdaN)) := by
    exact div_nonneg
      (mul_nonneg (Real.rpow_nonneg huStar _) hlambda)
      hden_pos.le
  have hchem_nonpos :
      p.χ₀ * p.ν * p.γ *
        ((uStar ^ (p.m + p.γ - 1) * lambdaN) /
          ((1 + vStar) ^ p.β * (p.μ + lambdaN))) ≤ 0 := by
    have hcoef_nonneg :
        0 ≤ p.ν * p.γ *
          ((uStar ^ (p.m + p.γ - 1) * lambdaN) /
            ((1 + vStar) ^ p.β * (p.μ + lambdaN))) := by
      exact mul_nonneg (mul_pos p.hν p.hγ).le hfrac_nonneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hχ hcoef_nonneg]
  have hchem_nonpos' :
      p.χ₀ * p.ν * p.γ * (uStar ^ (p.m + p.γ - 1) * lambdaN) /
          ((1 + vStar) ^ p.β * (p.μ + lambdaN)) ≤ 0 := by
    convert hchem_nonpos using 1
    ring
  unfold sigma
  rw [ha]
  nlinarith [hchem_nonpos']
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Nonpositive-sensitivity minimal branch: after removing the neutral
constant mode, the unit-interval linearization has the Neumann first-mode gap. -/
theorem UnitIntervalLinearMassSpectralGap.of_chi_nonpos_a_eq_zero
    (p : CM2Params) {uStar vStar : ℝ}
    (hχ : p.χ₀ ≤ 0) (ha : p.a = 0)
    (huStar : 0 ≤ uStar) (hvStar : 0 ≤ vStar) :
    UnitIntervalLinearMassSpectralGap p uStar vStar
      unitIntervalNeumannSpectrum.firstNonzero := by
  refine ⟨unitIntervalNeumannSpectrum_hasNeumannSpectrum.firstNonzero_pos, ?_⟩
  intro n hn
  calc
    unitIntervalLinearizedGrowth p uStar vStar n
        =
          sigma p uStar vStar
            (unitIntervalNeumannSpectrum.eigenvalue n) := rfl
    _ ≤ -unitIntervalNeumannSpectrum.eigenvalue n :=
          sigma_le_neg_lambda_of_chi_nonpos_a_eq_zero
            p hχ ha huStar hvStar
            (unitIntervalNeumannSpectrum_hasNeumannSpectrum.eigenvalue_nonneg n)
    _ ≤ -unitIntervalNeumannSpectrum.firstNonzero := by
          have H := unitIntervalNeumannSpectrum_hasNeumannSpectrum
          have hle := H.firstNonzero_le_eigenvalue n hn
          linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Minimal-equilibrium nonpositive-sensitivity branch: the nonzero modes have
the first Neumann spectral gap. -/
theorem minimalEquilibrium_UnitIntervalLinearMassSpectralGap_of_chi_nonpos
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : p.a = 0)
    {uStar : ℝ} (huStar : 0 < uStar) :
    let eq := minimalEquilibrium p uStar
    UnitIntervalLinearMassSpectralGap p eq.1 eq.2
      unitIntervalNeumannSpectrum.firstNonzero := by
  dsimp
  exact UnitIntervalLinearMassSpectralGap.of_chi_nonpos_a_eq_zero
    p hχ ha huStar.le
    (minimalEquilibrium_snd_pos p huStar).le
end Chemotaxis.PDE.SectorialOperator
end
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
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology
open Chemotaxis.MaxPrincipleAtoms Chemotaxis.MinPersistenceAtoms
open Set
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMChiNonpos
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Reaction-only slope bound at every spatial maximum. -/
theorem max_point_slope_bound_M
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    {x : intervalDomainPoint}
    (hχ : p.χ₀ ≤ 0)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hmax : ∀ y, u t y ≤ u t x) :
    intervalDomain.timeDeriv u t x ≤
      intervalDomainLift (u t) x.1 *
        (p.a - p.b * intervalDomainLift (u t) x.1 ^ p.α) := by
  rcases lt_or_eq_of_le x.2.1 with h0 | h0
  · rcases lt_or_eq_of_le x.2.2 with h1 | h1
    · exact interior_max_point_of_solution_M hχ hsol ht0 htT
        ⟨h0, h1⟩ hmax
    · have hx11 : x.1 = 1 := h1
      have hmaxlift : ∀ y, intervalDomainLift (u t) y ≤
          intervalDomainLift (u t) 1 := by
        intro y
        have hlift1 : intervalDomainLift (u t) 1 = u t x := by
          rw [intervalDomainLift, dif_pos
            (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
              ⟨zero_le_one, le_rfl⟩)]
          exact congrArg (u t) (Subtype.ext hx11.symm)
        rw [hlift1]
        unfold intervalDomainLift
        split_ifs with hy
        · exact hmax ⟨y, hy⟩
        · exact (hsol.u_pos_prime ht0 htT (x := x)).le
      have hb := boundary_max_point_right_M hχ hsol ht0 htT hmaxlift
      have htd : intervalDomain.timeDeriv u t x =
          deriv (fun r => intervalDomainLift (u r) 1) t := by
        change deriv (fun s => u s x) t =
          deriv (fun r => intervalDomainLift (u r) 1) t
        congr 1
        funext r
        rw [intervalDomainLift, dif_pos
          (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
            ⟨zero_le_one, le_rfl⟩)]
        exact (congrArg (u r) (Subtype.ext hx11.symm)).symm
      rw [hx11, htd]
      exact hb
  · have hx10 : x.1 = 0 := h0.symm
    have hmaxlift : ∀ y, intervalDomainLift (u t) y ≤
        intervalDomainLift (u t) 0 := by
      intro y
      have hlift0 : intervalDomainLift (u t) 0 = u t x := by
        rw [intervalDomainLift, dif_pos
          (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
            ⟨le_rfl, zero_le_one⟩)]
        exact congrArg (u t) (Subtype.ext hx10.symm)
      rw [hlift0]
      unfold intervalDomainLift
      split_ifs with hy
      · exact hmax ⟨y, hy⟩
      · exact (hsol.u_pos_prime ht0 htT (x := x)).le
    have hb := boundary_max_point_left_M hχ hsol ht0 htT hmaxlift
    have htd : intervalDomain.timeDeriv u t x =
        deriv (fun r => intervalDomainLift (u r) 0) t := by
      change deriv (fun s => u s x) t =
        deriv (fun r => intervalDomainLift (u r) 0) t
      congr 1
      funext r
      rw [intervalDomainLift, dif_pos
        (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
          ⟨le_rfl, zero_le_one⟩)]
      exact (congrArg (u r) (Subtype.ext hx10.symm)).symm
    rw [hx10, htd]
    exact hb
end Chemotaxis.Paper2.IntervalDomainMChiNonpos
end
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
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology
open Chemotaxis.MaxPrincipleAtoms Set
open Chemotaxis.MinPersistenceAtoms
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMChiNonpos
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A nonpositive slope at every spatial maximum makes the sup norm
nonincreasing. -/
theorem supNorm_nonincr_core_M
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hub : ∀ s ∈ Set.Ioo (0 : ℝ) T, ∀ xs ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u s) xs =
          sSup (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) →
        deriv (fun r => intervalDomainLift (u r) xs) s ≤ 0) :
    SupNormNonincreasingOn intervalDomainM u (Set.Ioo (0 : ℝ) T) := by
  obtain ⟨_, hTimeReg, _, _, _, hdF6, hSol7⟩ := hsol.regularity
  set F : ℝ → ℝ → ℝ := fun t y => intervalDomainLift (u t) y
    with hF_def
  have hsupeq : ∀ s ∈ Set.Ioo (0 : ℝ) T,
      intervalDomainSupNorm (u s) =
        sSup (F s '' Set.Icc (0 : ℝ) 1) :=
    fun s hs => supNorm_eq_sSup_lift_image
      (fun q => (hsol.u_pos_prime hs.1 hs.2).le)
  have hFwin : ∀ {a b : ℝ}, Set.Icc a b ⊆ Set.Ioo (0 : ℝ) T →
      ContinuousOn (Function.uncurry F)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun hsub => hSol7.1.mono (Set.prod_mono hsub (le_refl _))
  have hcont : ContinuousOn (fun t => intervalDomainSupNorm (u t))
      (Set.Ioo (0 : ℝ) T) := by
    have hSSup : ContinuousOn
        (fun t => sSup (F t '' Set.Icc (0 : ℝ) 1))
        (Set.Ioo (0 : ℝ) T) := by
      intro x hx
      have ha_pos : 0 < x / 2 := by linarith [hx.1]
      have hb_T : (x + T) / 2 < T := by linarith [hx.2]
      have hax : x / 2 < x := by linarith [hx.1]
      have hxb : x < (x + T) / 2 := by linarith [hx.2]
      have hsub : Set.Icc (x / 2) ((x + T) / 2) ⊆
          Set.Ioo (0 : ℝ) T := fun s hs =>
        ⟨lt_of_lt_of_le ha_pos hs.1, lt_of_le_of_lt hs.2 hb_T⟩
      exact ((sliceMax_continuousOn (hFwin hsub)) x
        ⟨hax.le, hxb.le⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hax hxb))
    exact hSSup.congr hsupeq
  have hDini : ∀ x ∈ Set.Ioo (0 : ℝ) T, ∀ r : ℝ, 0 < r →
      ∃ᶠ z in nhdsWithin x (Set.Ioi x),
        (z - x)⁻¹ *
          (intervalDomainSupNorm (u z) - intervalDomainSupNorm (u x)) < r := by
    intro x hx r hr
    have ha_pos : 0 < x / 2 := by linarith [hx.1]
    have hb_T : (x + T) / 2 < T := by linarith [hx.2]
    have hax : x / 2 ≤ x := by linarith [hx.1]
    have hxb : x < (x + T) / 2 := by linarith [hx.2]
    have hsub : Set.Icc (x / 2) ((x + T) / 2) ⊆
        Set.Ioo (0 : ℝ) T := fun s hs =>
      ⟨lt_of_lt_of_le ha_pos hs.1, lt_of_le_of_lt hs.2 hb_T⟩
    have hFab := hFwin hsub
    have hslice_cont : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ContinuousOn (fun r => F r y)
          (Set.Icc (x / 2) ((x + T) / 2)) := by
      intro y hy
      have hmaps : Set.MapsTo (fun r => (r, y))
          (Set.Icc (x / 2) ((x + T) / 2))
          (Set.Icc (x / 2) ((x + T) / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
        fun w hw => ⟨hw, hy⟩
      exact hFab.comp (Continuous.continuousOn (by fun_prop)) hmaps
    have hslice_diff : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ∀ s ∈ Set.Ioo (x / 2) ((x + T) / 2),
          HasDerivAt (fun r => F r y) (deriv (fun r => F r y) s) s := by
      intro y hy s hs
      have hsInt : s ∈ Set.Ioo (0 : ℝ) T :=
        hsub (Set.Ioo_subset_Icc_self hs)
      have hfun : (fun r => F r y) = fun r => u r ⟨y, hy⟩ := by
        funext r
        change intervalDomainLift (u r) y = u r ⟨y, hy⟩
        rw [intervalDomainLift, dif_pos hy]
      rw [hfun]
      exact ((hTimeReg ⟨y, hy⟩ s hsInt).1.1).hasDerivAt
    have hdFc : ContinuousOn
        (Function.uncurry (fun s y => deriv (fun r => F r y) s))
        (Set.Icc (x / 2) ((x + T) / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
      hdF6.1.mono (Set.prod_mono hsub (le_refl _))
    have hbnd : ∀ s ∈ Set.Icc (x / 2) ((x + T) / 2),
        ∀ xs ∈ Set.Icc (0 : ℝ) 1,
          F s xs = sSup (F s '' Set.Icc (0 : ℝ) 1) →
            deriv (fun r => F r xs) s ≤
              (0 : ℝ) * sSup (F s '' Set.Icc (0 : ℝ) 1) := by
      intro s hs xs hxs hargmax
      rw [zero_mul]
      exact hub s (hsub hs) xs hxs hargmax
    have hdini := sliceMax_dini_of_argmax_bound (Kp := 0) hFab
      hslice_cont hslice_diff (sliceMax_continuousOn hFab) hdFc hbnd x
        ⟨hax, hxb⟩ r (by rw [zero_mul]; exact hr)
    have hev : ∀ᶠ z in nhdsWithin x (Set.Ioi x),
        z ∈ Set.Ioo (0 : ℝ) T := by
      have hmem : Set.Ioo x T ∈ nhdsWithin x (Set.Ioi x) := by
        rw [← Set.Ioi_inter_Iio]
        exact inter_mem_nhdsWithin _ (Iio_mem_nhds hx.2)
      filter_upwards [hmem] with z hz
      exact ⟨lt_trans hx.1 hz.1, hz.2⟩
    refine (hdini.and_eventually hev).mono ?_
    rintro z ⟨hzlt, hzmem⟩
    rw [← hsupeq z hzmem, ← hsupeq x hx] at hzlt
    exact hzlt
  exact Chemotaxis.Paper2.Lemma31Heat.supNorm_nonincreasing_of_dini
    hcont hDini
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The zero-linear-growth branch of Lemma 3.1. -/
theorem lemma31_zero_M
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : p.a = 0)
    {T : ℝ} (_hT : 0 < T) {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) :
    SupNormNonincreasingOn intervalDomainM u (Set.Ioo (0 : ℝ) T) := by
  refine supNorm_nonincr_core_M hsol ?_
  intro s hs xs hxs hargmax
  have hmax : ∀ y, u s y ≤ u s ⟨xs, hxs⟩ := by
    intro y
    have hcontU : ContinuousOn (intervalDomainLift (u s))
        (Set.Icc (0 : ℝ) 1) :=
      (hsol.regularity.2.2.2.2.1 s hs).1.1.continuousOn
    have hbdd : BddAbove
        (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image_of_continuousOn hcontU).bddAbove
    have huy : u s y = intervalDomainLift (u s) y.1 := by
      rw [intervalDomainLift,
        dif_pos (show (y.1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from y.2)]
    have huq : u s ⟨xs, hxs⟩ = intervalDomainLift (u s) xs := by
      rw [intervalDomainLift, dif_pos hxs]
    rw [huy, huq, hargmax]
    exact le_csSup hbdd (Set.mem_image_of_mem _ y.2)
  have hsl := max_point_slope_bound_M hχ hsol hs.1 hs.2 hmax
  have htd : intervalDomain.timeDeriv u s ⟨xs, hxs⟩ =
      deriv (fun r => intervalDomainLift (u r) xs) s := by
    change deriv (fun r => u r ⟨xs, hxs⟩) s =
      deriv (fun r => intervalDomainLift (u r) xs) s
    congr 1
    funext r
    rw [intervalDomainLift, dif_pos hxs]
  rw [htd, ha] at hsl
  have hb_nonneg := p.hb
  have hu_nonneg : 0 ≤ intervalDomainLift (u s) xs := by
    rw [intervalDomainLift, dif_pos hxs]
    exact (hsol.u_pos_prime hs.1 hs.2).le
  have hpow_nonneg : 0 ≤ intervalDomainLift (u s) xs ^ p.α :=
    Real.rpow_nonneg hu_nonneg _
  nlinarith [mul_nonneg hb_nonneg hpow_nonneg]
end Chemotaxis.Paper2.IntervalDomainMChiNonpos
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
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.PDE
open Chemotaxis.Paper3
open Chemotaxis.IntervalCosineInversion
open Chemotaxis.IntervalResolverWeakBounds
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The resolver coefficient equals the cosine coefficient of the actual
chemical slice for the faithful domain. -/
theorem solution_v_resolverCoeff_eqM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (k : ℕ) :
    (intervalNeumannResolverCoeff p (u t) k).re =
      cosineCoeffs (intervalDomainLift (v t)) k := by
  classical
  set Iv : ℝ := ∫ x in (0 : ℝ)..1,
    Real.cos ((k : ℝ) * Real.pi * x) * intervalDomainLift (v t) x with hIv
  set Is : ℝ := ∫ x in (0 : ℝ)..1,
    Real.cos ((k : ℝ) * Real.pi * x) *
      (p.ν * intervalDomainLift (u t) x ^ p.γ) with hIs
  set fac : ℝ := if k = 0 then (1 : ℝ) else 2 with hfac
  have hden_pos : 0 < p.μ + ((k : ℝ) * Real.pi) ^ 2 :=
    add_pos_of_pos_of_nonneg p.hμ (sq_nonneg _)
  have hB : (p.μ + ((k : ℝ) * Real.pi) ^ 2) * Iv = Is :=
    solution_v_rawCoeff_ellipticM hsol ht k
  have hres := intervalNeumannResolverCoeff_elliptic p (u t) k
  have hresRe :
      (p.μ + unitIntervalNeumannSpectrum.eigenvalue k) *
          (intervalNeumannResolverCoeff p (u t) k).re =
        (intervalNeumannResolverSourceCoeff p (u t) k).re := by
    have hcast :
        ((p.μ : ℂ) + (unitIntervalNeumannSpectrum.eigenvalue k : ℂ)) =
          (((p.μ + unitIntervalNeumannSpectrum.eigenvalue k : ℝ)) : ℂ) := by
      push_cast
      ring
    have hk := congrArg Complex.re hres
    rw [hcast, Complex.re_ofReal_mul] at hk
    exact hk
  have hlam : unitIntervalNeumannSpectrum.eigenvalue k =
      ((k : ℝ) * Real.pi) ^ 2 := by
    change (k : ℝ) ^ 2 * Real.pi ^ 2 = _
    ring
  rw [hlam] at hresRe
  rw [sourceCoeff_re_eq] at hresRe
  rw [cosineCoeffs_lift_eq]
  have hIvfac : (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) = fac * Is := by
    rw [show (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) =
      fac * ((p.μ + ((k : ℝ) * Real.pi) ^ 2) * Iv) by ring, hB]
  have hcancel : (p.μ + ((k : ℝ) * Real.pi) ^ 2) *
      (intervalNeumannResolverCoeff p (u t) k).re =
      (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) := by
    rw [hIvfac]
    rw [← hfac, ← hIs] at hresRe
    exact hresRe
  exact mul_left_cancel₀ (ne_of_gt hden_pos) hcancel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise resolver identification on the open spatial interval. -/
theorem solution_v_eq_resolver_pointwiseM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    intervalNeumannResolverR p (u t) ⟨x, Ioo_subset_Icc_self hx⟩ =
      intervalDomainLift (v t) x := by
  classical
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  obtain ⟨hC2v, hbc0, hbc1⟩ := (hreg.2.2.2.2.1 t ht).2
  obtain ⟨htend0, htend1⟩ := (hreg.2.2.2.1 t ht).2
  let F : ℝ → ℝ := liftRepr (v t)
  have hVcontOn : ContinuousOn (intervalDomainLift (v t)) (Icc (0 : ℝ) 1) :=
    hC2v.continuousOn
  have hFcont : Continuous F := liftRepr_continuous hVcontOn
  have hFeqOn : ∀ y ∈ Icc (0 : ℝ) 1,
      F y = intervalDomainLift (v t) y := fun y hy => liftRepr_eq_on_Icc hy
  have hFcoeff : ∀ k,
      cosineCoeffs F k = cosineCoeffs (intervalDomainLift (v t)) k :=
    fun k => cosineCoeffs_liftRepr k
  have hFsum : Summable (fun n : ℤ => fourierCoeff (reflCircle F) n) :=
    fourierCoeff_reflCircle_summable_of_repr
      hFcont hC2v hFeqOn htend0 htend1 hbc0 hbc1
  have hUcont : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
    (hreg.2.2.2.2.1 t ht).1.1.continuousOn
  have hsrcL2 : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p (u t) k).re) ^ 2 := by
    simpa [intervalNeumannResolverSourceCoeff_zero, sub_zero] using
      resolverSourceCoeff_re_sq_summable_of_continuousOn p hUcont
  have hRsum := resolver_cosineSeries_summable_of_sourceL2 p hsrcL2 x
  have hinv : HasSum
      (fun k => unitIntervalCosineMode k x * cosineCoeffs F k) (F x) :=
    intervalCosine_hasSum_pointwise F hFcont hx hFsum
  have hterm : ∀ k : ℕ,
      unitIntervalCosineMode k x * cosineCoeffs F k =
        (intervalNeumannResolverCoeff p (u t) k).re *
          unitIntervalCosineMode k x := by
    intro k
    rw [hFcoeff k, ← solution_v_resolverCoeff_eqM hsol ht k]
    ring
  have hinv' : HasSum
      (fun k => (intervalNeumannResolverCoeff p (u t) k).re *
        unitIntervalCosineMode k x) (F x) := by
    refine hinv.congr_fun ?_
    intro k
    exact (hterm k).symm
  rw [show intervalNeumannResolverR p (u t) ⟨x, Ioo_subset_Icc_self hx⟩ =
      ∑' k : ℕ, (intervalNeumannResolverCoeff p (u t) k).re *
        unitIntervalCosineMode k x by simp only [intervalNeumannResolverR],
    hinv'.tsum_eq, hFeqOn x (Ioo_subset_Icc_self hx)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The chemical derivative agrees with the resolver gradient on the closed
unit interval; endpoint equality is the common Neumann value zero. -/
theorem solution_lift_v_deriv_eq_resolverGrad_IccM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (v t)) x = resolverGradReal p (u t) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [(hsol.regularity.2.2.2.2.1 t ht).2.2.1]
    exact (Chemotaxis.Paper2.resolverGradReal_zero p (u t)).symm
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [(hsol.regularity.2.2.2.2.1 t ht).2.2.2]
      exact (Chemotaxis.Paper2.resolverGradReal_one p (u t)).symm
    · have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
      have hUcont : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
        (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
      have hRderiv :=
        intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
          p hUcont hxIoo
      have hEq : intervalDomainLift (v t) =ᶠ[nhds x]
          fun z => intervalDomainLift (intervalNeumannResolverR p (u t)) z := by
        refine eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxIoo) ?_
        intro z hz
        have hzIcc := Ioo_subset_Icc_self hz
        simpa [intervalDomainLift, hzIcc] using
          (solution_v_eq_resolver_pointwiseM hsol ht hz).symm
      rw [hEq.deriv_eq, hRderiv.deriv]
end Chemotaxis.Paper2.IntervalDomainM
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_hasContinuousSlices
    {p : CM2Params} {T a h : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T) :
    HasContinuousSlices h (classicalRestartTrajectoryM a h u) := by
  intro r _ _
  have hfield := restartField_continuous hsol ha hh hahT u (Or.inl rfl)
  have hcomp : Continuous (fun x : intervalDomainPoint =>
      restartField a h u r x.1) :=
    hfield.comp (continuous_const.prodMk continuous_subtype_val)
  have heq : (fun x : intervalDomainPoint => restartField a h u r x.1) =
      classicalRestartTrajectoryM a h u r := by
    funext x
    simp [restartField, classicalRestartTrajectoryM, clamp01_eq_self x.2,
      intervalDomainLift]
  rwa [heq] at hcomp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_hasJointMeasurability
    {p : CM2Params} {T a h : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T) :
    HasJointMeasurability (classicalRestartTrajectoryM a h u) := by
  have hfield := (restartField_continuous hsol ha hh hahT
    u (Or.inl rfl)).measurable
  have heq : (fun q : ℝ × ℝ =>
      intervalDomainLift (classicalRestartTrajectoryM a h u q.1) q.2) =
      fun q : ℝ × ℝ =>
        if q.2 ∈ Icc (0 : ℝ) 1 then restartField a h u q.1 q.2 else 0 := by
    funext q
    by_cases hq : q.2 ∈ Icc (0 : ℝ) 1
    · simp [intervalDomainLift, hq, classicalRestartTrajectoryM,
        restartField, clamp01_eq_self hq]
    · simp [intervalDomainLift, hq]
  unfold HasJointMeasurability
  rw [heq]
  exact Measurable.ite (measurableSet_Icc.preimage measurable_snd)
    hfield measurable_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the physical restart rectangle, the classical general-`m` flux is the
resolver-based flux used by the faithful conjugate mild map. -/
theorem restartFluxM_eq_chemFluxMLifted_restartTrajectoryM
    {p : CM2Params} {T a h r y : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr : r ∈ Icc (0 : ℝ) h) (hy : y ∈ Icc (0 : ℝ) 1) :
    restartFluxM p a h u v r y =
      chemFluxMLifted p (classicalRestartTrajectoryM a h u r) y := by
  have ht : a + r ∈ Ioo (0 : ℝ) T := by
    constructor
    · linarith [hr.1]
    · exact lt_of_le_of_lt
        (by simpa [add_comm] using add_le_add_left hr.2 a) hahT
  have hgrad := solution_lift_v_deriv_eq_resolverGrad_IccM hsol ht hy
  have htraj : classicalRestartTrajectoryM a h u r = u (a + r) :=
    classicalRestartTrajectoryM_eq hr
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · have hzero := Chemotaxis.Paper2.resolverGradReal_zero p (u (a + r))
    unfold restartFluxM chemFluxMLifted
    rw [restartField_eq_physical hr (by constructor <;> norm_num),
      restartChemGrad_eq_deriv hsol ha hh hahT hr (by constructor <;> norm_num),
      hgrad, htraj, hzero]
    simp
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · have hzero := Chemotaxis.Paper2.resolverGradReal_one p (u (a + r))
      unfold restartFluxM chemFluxMLifted
      rw [restartField_eq_physical hr (by constructor <;> norm_num),
        restartChemGrad_eq_deriv hsol ha hh hahT hr (by constructor <;> norm_num),
        hgrad, htraj, hzero]
      simp
    · have hyIoo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy0, hy1⟩
      have hvalue := solution_v_eq_resolver_pointwiseM hsol ht hyIoo
      unfold restartFluxM chemFluxMLifted
      rw [restartField_eq_physical hr hy, restartField_eq_physical hr hy,
        restartChemGrad_eq_deriv hsol ha hh hahT hr hy, hgrad, htraj]
      simp only [intervalDomainLift, hy, dif_pos]
      rw [hvalue]
      simp [intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem restartLogisticM_eq_logisticLifted_restartTrajectoryM
    {p : CM2Params} {a h r y : ℝ}
    {u : ℝ → intervalDomainPoint → ℝ}
    (hr : r ∈ Icc (0 : ℝ) h) (hy : y ∈ Icc (0 : ℝ) 1) :
    restartLogisticM p a h u r y =
      logisticLifted p (classicalRestartTrajectoryM a h u r) y := by
  rw [restartLogisticM_eq_physical hr hy,
    classicalRestartTrajectoryM_eq hr]
  simp [logisticLifted, logisticLiftedM,
    Chemotaxis.IntervalDomainExistence.intervalLogisticSource,
    intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalConjugateKernelOperator_congr_on_IccM
    {t x : ℝ} {f g : ℝ → ℝ} (hfg : EqOn f g (Icc (0 : ℝ) 1)) :
    intervalConjugateKernelOperator t f x =
      intervalConjugateKernelOperator t g x := by
  unfold intervalConjugateKernelOperator
  congr 1
  apply integral_congr_ae
  filter_upwards
    [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ y : ℝ ∂volume.restrict (Icc (0 : ℝ) 1), y ∈ Icc (0 : ℝ) 1)]
    with y hy
  rw [hfg hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalFullSemigroupOperator_congr_on_IccM
    {t x : ℝ} {f g : ℝ → ℝ} (hfg : EqOn f g (Icc (0 : ℝ) 1)) :
    intervalFullSemigroupOperator t f x = intervalFullSemigroupOperator t g x := by
  unfold intervalFullSemigroupOperator
  apply integral_congr_ae
  filter_upwards
    [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ y : ℝ ∂volume.restrict (Icc (0 : ℝ) 1), y ∈ Icc (0 : ℝ) 1)]
    with y hy
  rw [hfg hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The physical restart candidate is the faithful general-`m` conjugate map
evaluated on the clamped relative-time trajectory. -/
theorem semigroupRestartDuhamelM_eq_intervalConjugateDuhamelMapM
    {p : CM2Params} {T a h r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr : r ∈ Icc (0 : ℝ) h) (x : intervalDomainPoint) :
    semigroupRestartDuhamelM p a h u v r x.1 =
      intervalConjugateDuhamelMapM p (u a)
        (classicalRestartTrajectoryM a h u) r x := by
  unfold semigroupRestartDuhamelM restartChemDuhamelM
    restartLogisticDuhamelM intervalConjugateDuhamelMapM
  have hchem :
      (∫ s in (0 : ℝ)..r,
        intervalConjugateKernelOperator (r - s)
          (restartFluxM p a h u v s) x.1) =
      ∫ s in (0 : ℝ)..r,
        intervalConjugateKernelOperator (r - s)
          (chemFluxMLifted p (classicalRestartTrajectoryM a h u s)) x.1 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hr.1] at hs
    apply intervalConjugateKernelOperator_congr_on_IccM
    intro y hy
    exact restartFluxM_eq_chemFluxMLifted_restartTrajectoryM
      hsol ha hh hahT ⟨hs.1, hs.2.trans hr.2⟩ hy
  have hlog :
      (∫ s in (0 : ℝ)..r,
        intervalFullSemigroupOperator (r - s)
          (restartLogisticM p a h u s) x.1) =
      ∫ s in (0 : ℝ)..r,
        intervalFullSemigroupOperator (r - s)
          (logisticLifted p (classicalRestartTrajectoryM a h u s)) x.1 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hr.1] at hs
    apply intervalFullSemigroupOperator_congr_on_IccM
    intro y hy
    exact restartLogisticM_eq_logisticLifted_restartTrajectoryM
      ⟨hs.1, hs.2.trans hr.2⟩ hy
  rw [hchem, hlog]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The a.e. physical restart identity upgrades to pointwise equality on the
closed interval. -/
theorem intervalDomainM_classical_bform_restart_pointwise
    {p : CM2Params} {T a h r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr0 : 0 < r) (hrh : r ≤ h) :
    ∀ x : intervalDomainPoint,
      u (a + r) x =
        intervalConjugateDuhamelMapM p (u a)
          (classicalRestartTrajectoryM a h u) r x := by
  have hae := semigroupRestartDuhamelM_ae_eq_solution
    hsol ha hh hahT hr0 hrh
  rw [MeasureTheory.restrict_Ioc_eq_restrict_Icc] at hae
  have hcand := semigroupRestartDuhamelM_continuousOn_IccM
    hsol ha hh hahT hr0 hrh
  have ht : a + r ∈ Ioo (0 : ℝ) T := by
    constructor
    · linarith
    · exact lt_of_le_of_lt (by linarith [hrh]) hahT
  have huslice : ContinuousOn (intervalDomainLift (u (a + r)))
      (Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 (a + r) ht).1.1.continuousOn
  have heqOn : EqOn (semigroupRestartDuhamelM p a h u v r)
      (intervalDomainLift (u (a + r))) (Icc (0 : ℝ) 1) := by
    refine MeasureTheory.Measure.eqOn_of_ae_eq hae hcand huslice ?_
    rw [interior_Icc, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  intro x
  have hx := heqOn x.2
  have hmap := semigroupRestartDuhamelM_eq_intervalConjugateDuhamelMapM
    hsol ha hh hahT ⟨hr0.le, hrh⟩ x
  rw [hmap] at hx
  simpa [intervalDomainLift, x.2] using hx.symm
end Chemotaxis.Paper2.IntervalDomainM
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
/-- A faithful positive classical branch has a uniform positive lower bound
and a uniform absolute upper bound on every compact positive-time slab. -/
theorem intervalDomainM_u_two_sided_on_compact
    {p : CM2Params} {T s t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs : 0 < s) (hst : s ≤ t) (htT : t < T) :
    ∃ c M : ℝ, 0 < c ∧ c ≤ M ∧
      ∀ τ ∈ Icc s t, ∀ x : intervalDomainPoint,
        c ≤ u τ x ∧ |u τ x| ≤ M := by
  classical
  let K : Set (ℝ × ℝ) := Icc s t ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty :=
    ⟨(s, 0), ⟨Set.left_mem_Icc.mpr hst, by constructor <;> norm_num⟩⟩
  have hsub : K ⊆ Ioo (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1 := by
    rintro ⟨τ, y⟩ ⟨hτ, hy⟩
    exact ⟨⟨hs.trans_le hτ.1, hτ.2.trans_lt htT⟩, hy⟩
  have hfield : ContinuousOn
      (Function.uncurry (fun (τ : ℝ) (y : ℝ) => intervalDomainLift (u τ) y))
      K := (hsol.regularity.2.2.2.2.2.2.1).mono hsub
  obtain ⟨qmin, hqmin, hmin⟩ := hK.exists_isMinOn hKne hfield
  obtain ⟨qmax, hqmax, hmax⟩ := hK.exists_isMaxOn hKne hfield.abs
  set c : ℝ := intervalDomainLift (u qmin.1) qmin.2 with hcdef
  set B : ℝ := |intervalDomainLift (u qmax.1) qmax.2| with hBdef
  set M : ℝ := max c B with hMdef
  have hc : 0 < c := by
    rw [hcdef]
    exact solution_lift_pos_Icc hsol
      ⟨hs.trans_le hqmin.1.1, hqmin.1.2.trans_lt htT⟩ qmin.2 hqmin.2
  have hcM : c ≤ M := by rw [hMdef]; exact le_max_left _ _
  refine ⟨c, M, hc, hcM, ?_⟩
  intro τ hτ x
  have hz : (τ, x.1) ∈ K := ⟨hτ, x.2⟩
  have hlo : c ≤ intervalDomainLift (u τ) x.1 := by
    rw [hcdef]
    exact isMinOn_iff.mp hmin (τ, x.1) hz
  have hup : |intervalDomainLift (u τ) x.1| ≤ M := by
    have hB : |intervalDomainLift (u τ) x.1| ≤ B := by
      rw [hBdef]
      exact isMaxOn_iff.mp hmax (τ, x.1) hz
    exact hB.trans (by rw [hMdef]; exact le_max_right _ _)
  constructor
  · simpa [intervalDomainLift, x.2] using hlo
  · simpa [intervalDomainLift, x.2] using hup
end Chemotaxis.Paper2.IntervalDomainM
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
open Chemotaxis.Paper2
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalPowerSourceGapConstant_pos
    (p : CM2Params) {uStar d : ℝ}
    (huStar : 0 < uStar) (hd : 0 < d) :
    0 < intervalPowerSourceGapConstant p uStar d := by
  unfold intervalPowerSourceGapConstant
  split_ifs with hγ1
  · have hpowStrict : uStar ^ p.γ < (uStar + d) ^ p.γ :=
      Real.rpow_lt_rpow huStar.le (by linarith) p.hγ
    exact mul_pos p.hν (sub_pos.mpr hpowStrict)
  · have hγge : 1 ≤ p.γ := le_of_not_ge hγ1
    have hbase : 0 < uStar + d := by linarith
    exact mul_pos p.hν
      (mul_pos (Real.rpow_pos_of_pos hbase (p.γ - 1)) hd)
end Chemotaxis.Paper3
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.PDE
open Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainSignalGapConstant_pos
    (p : CM2Params) {uStar d : ℝ}
    (huStar : 0 < uStar) (hd : 0 < d) :
    0 < intervalDomainSignalGapConstant p uStar d := by
  exact mul_pos (unitIntervalResolverMassGapConstant_pos p)
    (intervalPowerSourceGapConstant_pos p huStar hd)
end Chemotaxis.Paper3
end
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [local instance] Chemotaxis.Paper3.intervalDomainTailReactionMetricSpace
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A continuous function on the closed unit interval has an interval-
integrable zero extension. -/
theorem intervalDomainLift_intervalIntegrable_of_continuous
    (f : C(intervalDomainPoint, ℝ)) :
    IntervalIntegrable (intervalDomainLift f) volume (0 : ℝ) 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Set.Icc (0 : ℝ) 1).domRestrict (intervalDomainLift f) = f := by
    funext x
    simp [intervalDomainLift]
    rfl
  rw [heq]
  exact f.continuous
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Integration over the concrete unit interval commutes with subtracting a
continuous profile from a constant. -/
theorem intervalDomain_integral_const_sub
    (z : ℝ) (f : C(intervalDomainPoint, ℝ)) :
    intervalDomain.integral (fun x => z - f x) =
      z - intervalDomain.integral f := by
  unfold intervalDomain intervalDomainIntegral
  calc
    (∫ x in (0 : ℝ)..1,
        intervalDomainLift (fun y => z - f y) x) =
        ∫ x in (0 : ℝ)..1, z - intervalDomainLift f x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      simp [intervalDomainLift, hx]
    _ = (∫ _x in (0 : ℝ)..1, z) -
        ∫ x in (0 : ℝ)..1, intervalDomainLift f x := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (intervalDomainLift_intervalIntegrable_of_continuous f)]
    _ = z - ∫ x in (0 : ℝ)..1, intervalDomainLift f x := by simp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
namespace Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalDomainM_abs_le_supNorm
    {f : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (Set.range (fun x : intervalDomainPoint ↦ |f x|)))
    (x : intervalDomainPoint) :
    |f x| ≤ intervalDomainM.supNorm f := by
  change |f x| ≤ intervalDomainSupNorm f
  unfold intervalDomainSupNorm
  exact le_csSup hbdd ⟨x, rfl⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A physical restart of a faithful general-`m` classical solution admits a
positive-strip conjugate mild solution.  Its ceiling is any supplied uniform
tail ceiling; only its floor is selected from the individual compact window. -/
theorem intervalDomainM_tailRestartMildData_exists
    (p : CM2Params)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    {a h M : ℝ} (ha : 0 < a) (hh : 0 < h) (hM : 0 < M)
    (hub : ∀ t, a ≤ t → intervalDomainM.supNorm (u t) ≤ M) :
    ∃ D : ConjugateMildSolutionDataM p (u a),
      D.T = h ∧ D.M = M ∧ D.u = classicalRestartTrajectoryM a h u := by
  let H : ℝ := a + h + 1
  have hH : 0 < H := by dsimp [H]; linarith
  have hahH : a + h < H := by dsimp [H]; linarith
  have hsol : IsPaper2ClassicalSolution intervalDomainM p H u v :=
    hglobal H hH
  obtain ⟨c, _B, hc, _hcB, htwo⟩ :=
    intervalDomainM_u_two_sided_on_compact hsol ha
      (by linarith : a ≤ a + h) hahH
  have hcM : c ≤ M := by
    let x0 : intervalDomainPoint := ⟨0, by constructor <;> norm_num⟩
    have hca : c ≤ u a x0 := (htwo a (by constructor <;> linarith) x0).1
    have hbdd := solution_slice_abs_bddAbove hsol
      (t := a) (by constructor <;> linarith : a ∈ Ioo (0 : ℝ) H)
    have hpoint := intervalDomainM_abs_le_supNorm hbdd x0
    exact hca.trans ((le_abs_self _).trans (hpoint.trans (hub a le_rfl)))
  let w := classicalRestartTrajectoryM a h u
  refine ⟨
    { T := h
      hT := hh
      M := M
      hM := hM
      c := c
      hc := hc
      u := w
      hmild := ?_
      hbound := ?_
      hfloor := ?_
      hcont := ?_
      hmeas := ?_
      datum_bound := ?_ }, rfl, rfl, rfl⟩
  · intro r hr0 hrh x
    have hpoint := intervalDomainM_classical_bform_restart_pointwise
      hsol ha hh.le hahH hr0 hrh x
    have hrmem : r ∈ Icc (0 : ℝ) h := ⟨hr0.le, hrh⟩
    have hw : w r x = u (a + r) x := by
      simpa [w] using congrFun (classicalRestartTrajectoryM_eq hrmem) x
    rw [hw]
    exact hpoint
  · intro r hr0 hrh x
    have hrmem : r ∈ Icc (0 : ℝ) h := ⟨hr0.le, hrh⟩
    have ht : a + r ∈ Ioo (0 : ℝ) H := by
      constructor
      · linarith
      · exact lt_of_le_of_lt (by linarith) hahH
    have hbdd := solution_slice_abs_bddAbove hsol ht
    have hpoint := intervalDomainM_abs_le_supNorm hbdd x
    have hw : w r x = u (a + r) x := by
      simpa [w] using congrFun (classicalRestartTrajectoryM_eq hrmem) x
    rw [hw]
    exact hpoint.trans (hub (a + r) (by linarith))
  · intro r hr0 hrh x
    have hrmem : r ∈ Icc (0 : ℝ) h := ⟨hr0.le, hrh⟩
    have hw : w r x = u (a + r) x := by
      simpa [w] using congrFun (classicalRestartTrajectoryM_eq hrmem) x
    rw [hw]
    exact (htwo (a + r) (by constructor <;> linarith) x).1
  · simpa [w] using classicalRestartTrajectoryM_hasContinuousSlices
      hsol ha hh.le hahH
  · simpa [w] using classicalRestartTrajectoryM_hasJointMeasurability
      hsol ha hh.le hahH
  · intro x
    have hbdd := solution_slice_abs_bddAbove hsol
      (t := a) (by constructor <;> linarith : a ∈ Ioo (0 : ℝ) H)
    exact (intervalDomainM_abs_le_supNorm hbdd x).trans (hub a le_rfl)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every bounded faithful general-`m` global orbit has one common spatial
Holder modulus on its positive-time tail.  The exponent is fixed at `1/2`;
the constant is independent of the window-specific positive floor. -/
theorem intervalDomainM_globalBounded_eventual_holder
    (p : CM2Params)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    ∃ T M G : ℝ, 0 < T ∧ 0 < M ∧ 0 ≤ G ∧
      (∀ t, T ≤ t → intervalDomainM.supNorm (u t) ≤ M) ∧
      ∀ t, T ≤ t → ∀ x y : intervalDomainPoint,
        |u t x - u t y| ≤ G * |x.1 - y.1| ^ ((1 : ℝ) / 2) := by
  rcases huv.bounded with ⟨M₀, hM₀⟩
  rcases eventually_atTop.1 hM₀ with ⟨T₀, hT₀⟩
  let M : ℝ := max M₀ 1
  let T : ℝ := max (T₀ + 1) 2
  let G : ℝ := conjugateMildMHolderConstant p M 1 ((1 : ℝ) / 2) 1
  have hM : 0 < M :=
    lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hT : 0 < T :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right (T₀ + 1) 2)
  have htail : ∀ t, T ≤ t → 0 ≤ G ∧ ∀ x y : intervalDomainPoint,
      |u t x - u t y| ≤ G * |x.1 - y.1| ^ ((1 : ℝ) / 2) := by
    intro t ht
    let a : ℝ := t - 1
    have ha : 0 < a := by
      dsimp [a, T] at *
      linarith [le_max_right (T₀ + 1) (2 : ℝ)]
    have hT₀a : T₀ ≤ a := by
      dsimp [a, T] at *
      linarith [le_max_left (T₀ + 1) (2 : ℝ)]
    have hub : ∀ s, a ≤ s → intervalDomainM.supNorm (u s) ≤ M := by
      intro s has
      exact (hT₀ s (le_trans hT₀a has)).trans (le_max_left M₀ 1)
    obtain ⟨D, hDT, hDM, hDu⟩ :=
      intervalDomainM_tailRestartMildData_exists p huv.classical ha
        (show (0 : ℝ) < 1 by norm_num) hM hub
    have huaBound : ∀ z, |intervalDomainLift (u a) z| ≤ D.M := by
      intro z
      by_cases hz : z ∈ Icc (0 : ℝ) 1
      · simpa [intervalDomainLift, hz, hDM]
          using D.datum_bound ⟨z, hz⟩
      · simp [intervalDomainLift, hz, hDM, hM.le]
    have huaMeas : AEStronglyMeasurable
        (intervalDomainLift (u a)) (intervalMeasure 1) := by
      have hH : 0 < a + 2 := by linarith
      have hsol := huv.classical (a + 2) hH
      exact
        (Chemotaxis.IntervalMildPicardThreshold.intervalDomainLift_measurable_of_continuous_prime
          (solutionSlice_continuous hsol ⟨ha, by linarith⟩)).aestronglyMeasurable
    have hlocal := conjugateMildM_positiveTime_holder_bound
      D huaBound huaMeas
        (θ := (1 : ℝ) / 2) (τ := 1) (by norm_num) (by norm_num) (by norm_num)
    rw [hDT, hDM] at hlocal
    refine ⟨by simpa [G] using hlocal.1, ?_⟩
    intro x y
    have hslice : D.u 1 = u t := by
      rw [hDu, classicalRestartTrajectoryM_eq
        (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)]
      dsimp [a]
      congr 1
      ring
    have hxy := hlocal.2 1 ⟨le_rfl, le_rfl⟩ x y
    simpa [G, hslice] using hxy
  have hG : 0 ≤ G := (htail T le_rfl).1
  have hsup : ∀ t, T ≤ t → intervalDomainM.supNorm (u t) ≤ M := by
    intro t ht
    have hT₀t : T₀ ≤ t := by
      dsimp [T] at ht
      linarith [le_max_left (T₀ + 1) (2 : ℝ)]
    exact (hT₀ t hT₀t).trans (le_max_left M₀ 1)
  have hholder : ∀ t, T ≤ t → ∀ x y : intervalDomainPoint,
      |u t x - u t y| ≤ G * |x.1 - y.1| ^ ((1 : ℝ) / 2) :=
    fun t ht ↦ (htail t ht).2
  exact ⟨T, M, G, hT, hM, hG, hsup, hholder⟩
end
end Chemotaxis.Paper3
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
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.MaxPrincipleAtoms Chemotaxis.MinPersistenceAtoms
open Chemotaxis.Paper2.IntervalDomainMChiNonpos
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise absolute control by the supremum norm for a faithful slice. -/
theorem abs_lift_le_supNorm_M
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |intervalDomainLift (u τ) y| ≤ intervalDomainSupNorm (u τ) := by
  have hcont : ContinuousOn (intervalDomainLift (u τ)) (Set.Icc (0 : ℝ) 1) :=
    Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol hτ
  have hc : Continuous (u τ) := by
    have := hcont.comp_continuous (continuous_subtype_val)
      (fun x : intervalDomainPoint => x.2)
    exact this.congr (fun x => by simp [Function.comp, intervalDomainLift])
  have hbdd : BddAbove
      (Set.range (fun x : intervalDomainPoint => |u τ x|)) := by
    have himg := isCompact_univ.image hc.abs
    rw [Set.image_univ] at himg
    exact himg.bddAbove
  change |intervalDomainLift (u τ) y| ≤ sSup _
  rw [intervalDomainLift, dif_pos hy]
  exact le_csSup hbdd ⟨⟨y, hy⟩, rfl⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Mass bounded by supremum norm for a faithful `u^m` positive classical
slice. -/
theorem intervalDomainM_classicalSolution_mass_le_supNorm
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    intervalDomainM.integral (u t) ≤ intervalDomainM.supNorm (u t) := by
  have hu_cont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol ht
  have hu_int : IntervalIntegrable (intervalDomainLift (u t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hu_cont
  change intervalDomainIntegral (u t) ≤ intervalDomainSupNorm (u t)
  unfold intervalDomainIntegral
  calc ∫ y in (0:ℝ)..1, intervalDomainLift (u t) y
      ≤ ∫ _y in (0:ℝ)..1, intervalDomainSupNorm (u t) := by
        apply intervalIntegral.integral_mono_on (by norm_num) hu_int
          intervalIntegrable_const
        intro y hy
        exact le_trans (le_abs_self _) (abs_lift_le_supNorm_M hsol ht hy)
    _ = intervalDomainSupNorm (u t) := by simp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Faithful `u^m` copy of the supremum-norm Gronwall window bound.  The proof
is kinematic (regularity only); the flux never enters. -/
theorem intervalDomainM_supNorm_gronwall_on_window
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {a b K : ℝ} (hab : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) T)
    (hmaxSlope : ∀ s ∈ Set.Icc a b, ∀ xs ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u s) xs =
          sSup (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) →
      deriv (fun r => intervalDomainLift (u r) xs) s ≤
        K * sSup (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b)
    (ht : t₁ ≤ t₂) :
    intervalDomainM.supNorm (u t₂) ≤
      intervalDomainM.supNorm (u t₁) * Real.exp (K * (t₂ - t₁)) := by
  obtain ⟨_, hTimeReg, _, _, _, hdF6, hSol7⟩ := hsol.regularity
  let F : ℝ → ℝ → ℝ := fun t y => intervalDomainLift (u t) y
  let M : ℝ → ℝ := fun t => intervalDomainM.supNorm (u t)
  have hFab : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    hSol7.1.mono (Set.prod_mono hab (le_refl _))
  have hsupeq : ∀ s ∈ Set.Icc a b,
      M s = sSup (F s '' Set.Icc (0 : ℝ) 1) := by
    intro s hs
    exact supNorm_eq_sSup_lift_image
      (fun q => (hsol.u_pos_prime (hab hs).1 (hab hs).2).le)
  have hslice_cont : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun r => F r y) (Set.Icc a b) := by
    intro y hy
    have hmaps : Set.MapsTo (fun r => (r, y)) (Set.Icc a b)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := fun w hw => ⟨hw, hy⟩
    exact hFab.comp (Continuous.continuousOn (by fun_prop)) hmaps
  have hslice_diff : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun r => F r y) (deriv (fun r => F r y) s) s := by
    intro y hy s hs
    have hsInt : s ∈ Set.Ioo (0 : ℝ) T := hab (Set.Ioo_subset_Icc_self hs)
    have hfun : (fun r => F r y) = fun r => u r ⟨y, hy⟩ := by
      funext r
      change intervalDomainLift (u r) y = u r ⟨y, hy⟩
      rw [intervalDomainLift, dif_pos hy]
    rw [hfun]
    exact ((hTimeReg ⟨y, hy⟩ s hsInt).1.1).hasDerivAt
  have hdFc : ContinuousOn
      (Function.uncurry (fun s y => deriv (fun r => F r y) s))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    hdF6.1.mono (Set.prod_mono hab (le_refl _))
  have hbnd : ∀ s ∈ Set.Icc a b, ∀ xs ∈ Set.Icc (0 : ℝ) 1,
      F s xs = sSup (F s '' Set.Icc (0 : ℝ) 1) →
      deriv (fun r => F r xs) s ≤ K * sSup (F s '' Set.Icc (0 : ℝ) 1) := by
    simpa [F] using hmaxSlope
  have hDini : ∀ x ∈ Set.Ico a b, ∀ r : ℝ, K * M x < r →
      ∃ᶠ z in nhdsWithin x (Set.Ioi x),
        (z - x)⁻¹ * (M z - M x) < r := by
    intro x hx r hr
    have hxIcc : x ∈ Set.Icc a b := Set.Ico_subset_Icc_self hx
    have hdini := sliceMax_dini_of_argmax_bound (Kp := K)
      hFab hslice_cont hslice_diff (sliceMax_continuousOn hFab) hdFc hbnd
      x hx r (by rwa [← hsupeq x hxIcc])
    have hev : ∀ᶠ z in nhdsWithin x (Set.Ioi x), z ∈ Set.Icc a b := by
      have hmem : Set.Ioo x b ∈ nhdsWithin x (Set.Ioi x) := by
        rw [← Set.Ioi_inter_Iio]
        exact inter_mem_nhdsWithin _ (Iio_mem_nhds hx.2)
      filter_upwards [hmem] with z hz
      exact ⟨le_trans hx.1 hz.1.le, hz.2.le⟩
    refine (hdini.and_eventually hev).mono ?_
    rintro z ⟨hzlt, hzmem⟩
    rwa [← hsupeq z hzmem, ← hsupeq x hxIcc] at hzlt
  have hcontM : ContinuousOn M (Set.Icc a b) :=
    (sliceMax_continuousOn hFab).congr hsupeq
  have hsub : Set.Icc t₁ t₂ ⊆ Set.Icc a b := fun s hs =>
    ⟨le_trans ht₁.1 hs.1, le_trans hs.2 ht₂.2⟩
  have hgron := le_gronwallBound_of_liminf_deriv_right_le
    (f := M) (f' := fun s => K * M s)
    (δ := M t₁) (K := K) (ε := 0) (a := t₁) (b := t₂)
    (hcontM.mono hsub)
    (by
      intro x hx r hr
      exact hDini x ⟨le_trans ht₁.1 hx.1, lt_of_lt_of_le hx.2 ht₂.2⟩ r hr)
    (le_refl _) (by intro x _; simp)
  have hbound := hgron t₂ (Set.right_mem_Icc.mpr ht)
  simpa [M, gronwallBound_ε0] using hbound
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Hölder-`1/2` static closeness: mass near capacity plus a supremum bound
force uniform closeness to the equilibrium. -/
theorem intervalDomainM_uniform_close_of_mass_and_upper_of_holder
    {c G ε : ℝ} (hc : 0 < c) (hG : 0 ≤ G) (hε : 0 < ε) :
    ∃ δ > 0, ∀ f : C(intervalDomainPoint, ℝ),
      (∀ x, 0 ≤ f x) →
      (∀ x, f x ≤ c + δ) →
      c - δ ≤ intervalDomain.integral f →
      (∀ x y, |f x - f y| ≤ G * |x.1 - y.1| ^ ((1 : ℝ) / 2)) →
      ∀ x, |f x - c| < ε := by
  have _ := hc
  let ell : ℝ := min (1 / 2 : ℝ) (((2 * ε) / (8 * (G + 1))) ^ 2)
  let L : ℝ := (2 * ε) * ell / 4
  have hG1 : 0 < G + 1 := by linarith
  have hell : 0 < ell := by
    dsimp [ell]; exact lt_min (by norm_num) (by positivity)
  have hL : 0 < L := by dsimp [L]; positivity
  let δ : ℝ := min (ε / 2) (L / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδL : δ ≤ L / 4 := min_le_right _ _
  refine ⟨δ, hδ, fun f _hf_nonneg hf_upper hmass hhol x => ?_⟩
  rw [abs_lt]
  refine ⟨?_, by linarith [hf_upper x]⟩
  by_contra hnot
  have hfx : f x ≤ c - ε := by linarith
  let deficit : C(intervalDomainPoint, ℝ) :=
    ⟨fun y => c + δ - f y, continuous_const.sub f.continuous⟩
  have hdef_nonneg_sub : ∀ y, 0 ≤ deficit y := fun y => by
    dsimp [deficit]; linarith [hf_upper y]
  have hdef_cont : ContinuousOn (intervalDomainLift deficit) (Set.Icc (0 : ℝ) 1) :=
    Chemotaxis.Paper2.IntervalDomainM.lift_continuousOn_Icc_of_continuous deficit.continuous
  have hdef_nonneg : ∀ y, 0 ≤ intervalDomainLift deficit y := by
    intro y
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · rw [intervalDomainLift, dif_pos hy]; exact hdef_nonneg_sub _
    · simp [intervalDomainLift, hy]
  have hdef_hol : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      |intervalDomainLift deficit y - intervalDomainLift deficit z| ≤
        G * |y - z| ^ ((1 : ℝ) / 2) := by
    intro y hy z hz
    have hd := hhol ⟨y, hy⟩ ⟨z, hz⟩
    have hval : |intervalDomainLift deficit y - intervalDomainLift deficit z|
        = |f ⟨y, hy⟩ - f ⟨z, hz⟩| := by
      simp only [intervalDomainLift, hy, hz, dif_pos, deficit, ContinuousMap.coe_mk]
      rw [abs_sub_comm]
      congr 1; ring
    rw [hval]
    simpa using hd
  have hdef_at_x : ε ≤ intervalDomainLift deficit x.1 := by
    have : intervalDomainLift deficit x.1 = c + δ - f x := by
      simp [deficit, intervalDomainLift]
    rw [this]; linarith
  have hbdd : BddAbove (intervalDomainLift deficit '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hdef_cont).bddAbove
  have hsup : (2 * ε) / 2 ≤
      sSup (intervalDomainLift deficit '' Set.Icc (0 : ℝ) 1) :=
    (by linarith : (2 * ε) / 2 ≤ intervalDomainLift deficit x.1).trans
      (le_csSup hbdd ⟨x.1, x.2, rfl⟩)
  have hgeom := interval_holder_mass_lower_of_sSup_ge_half
    (c := 2 * ε) (G := G) (by positivity) hG hdef_cont hdef_nonneg hdef_hol hsup
  have hgeom' : L ≤ intervalDomain.integral deficit := by
    simpa [L, ell, intervalDomain, intervalDomainIntegral] using hgeom
  have hdefIntegral : intervalDomain.integral deficit =
      c + δ - intervalDomain.integral f := by
    exact intervalDomain_integral_const_sub (c + δ) f
  have hdefUpper : intervalDomain.integral deficit ≤ 2 * δ := by
    rw [hdefIntegral]; linarith
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.Paper2.IntervalDomainM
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
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A paper-positive datum is in particular a positive datum. -/
theorem positiveInitialDatum_of_paperPositiveInitialDatumM
    {u₀ : intervalDomainPoint → ℝ}
    (h : PaperPositiveInitialDatum intervalDomainM u₀) :
    PositiveInitialDatum intervalDomainM u₀ := by
  rcases h with ⟨hadm, η, hη, hfloor⟩
  exact ⟨hadm, fun x _hx => lt_of_lt_of_le hη (hfloor x)⟩
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.PDE
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainMChiNonpos
open Chemotaxis.MaxPrincipleAtoms Chemotaxis.MinPersistenceAtoms
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator cosineCoeffs intervalNeumannFullKernel
  intervalNeumannFullKernel_integrable intervalFullSemigroupOperator_const)
open Chemotaxis.PDE (intervalNeumannResolverR)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM)
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainMMinimalMaxDissipationConstant_pos
    (p : CM2Params) {uStar d B : ℝ}
    (hχ : p.χ₀ < 0) (huStar : 0 < uStar) (hd : 0 < d)
    (hB : uStar + d ≤ B) :
    0 < intervalDomainMMinimalMaxDissipationConstant p uStar d B := by
  have hbase : 0 < 1 + p.ν * B ^ p.γ / p.μ := by
    have hB0 : 0 ≤ B := le_trans (by linarith) hB
    have : 0 ≤ p.ν * B ^ p.γ / p.μ :=
      div_nonneg (mul_nonneg p.hν.le (Real.rpow_nonneg hB0 _)) p.hμ.le
    linarith
  unfold intervalDomainMMinimalMaxDissipationConstant
  exact mul_pos (neg_pos.mpr hχ)
    (mul_pos
      (mul_pos
        (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_pos_of_pos hbase _))
      (mul_pos p.hμ (intervalDomainSignalGapConstant_pos p huStar hd)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainM_minimal_supNorm_antitone_positiveTimes
    (p : CM2Params) (ha : p.a = 0) (hb : p.b = 0) (hχ : p.χ₀ ≤ 0)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    intervalDomainM.supNorm (u t) ≤ intervalDomainM.supNorm (u s) := by
  have _ := hb
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hH : 0 < t + 1 := by linarith
  have hsol := huv.classical (t + 1) hH
  have hmono := lemma31_zero_M p hχ ha hH hsol
  exact hmono s ⟨hs, by linarith⟩ t ⟨ht, by linarith⟩ hst
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainM_minimal_chiNeg_supNorm_decay_if_above_mass_add
    (p : CM2Params) (ha : p.a = 0) (hb : p.b = 0) (hχ : p.χ₀ < 0)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    {uStar d t : ℝ} (huStar : 0 < uStar) (hd : 0 < d)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomainM u uStar)
    (ht : 1 ≤ t)
    (habove : uStar + d < intervalDomainM.supNorm (u t)) :
    intervalDomainM.supNorm (u t) ≤
      intervalDomainM.supNorm (u 1) *
        Real.exp
          ((-intervalDomainMMinimalMaxDissipationConstant p uStar d
              (intervalDomainM.supNorm (u 1)) /
                intervalDomainM.supNorm (u 1)) * (t - 1)) := by
  let B : ℝ := intervalDomainM.supNorm (u 1)
  let C : ℝ := intervalDomainMMinimalMaxDissipationConstant p uStar d B
  let K : ℝ := -C / B
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hterminalB : intervalDomainM.supNorm (u t) ≤ B := by
    dsimp [B]
    exact intervalDomainM_minimal_supNorm_antitone_positiveTimes
      p ha hb hχ.le huv (by norm_num) ht
  have hBlevel : uStar + d ≤ B :=
    habove.le.trans hterminalB
  have hBpos : 0 < B := lt_of_lt_of_le (by linarith) hBlevel
  have hCpos : 0 < C := by
    dsimp [C]
    exact intervalDomainMMinimalMaxDissipationConstant_pos
      p hχ huStar hd hBlevel
  have hKneg : K < 0 := by
    dsimp [K]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hCpos) hBpos
  let H : ℝ := t + 1
  have hH : 0 < H := by dsimp [H]; linarith
  have htH : t < H := by dsimp [H]; linarith
  have hsol := huv.classical H hH
  have hwindow : Icc (1 : ℝ) t ⊆ Ioo (0 : ℝ) H := by
    intro s hs
    exact ⟨lt_of_lt_of_le (by norm_num) hs.1,
      lt_of_le_of_lt hs.2 htH⟩
  have hmaxSlope : ∀ s ∈ Icc (1 : ℝ) t,
      ∀ xs ∈ Icc (0 : ℝ) 1,
      intervalDomainLift (u s) xs =
          sSup (intervalDomainLift (u s) '' Icc (0 : ℝ) 1) →
      deriv (fun r => intervalDomainLift (u r) xs) s ≤
        K * sSup (intervalDomainLift (u s) '' Icc (0 : ℝ) 1) := by
    intro s hs xs hxs hargmax
    have hsmem : s ∈ Ioo (0 : ℝ) H := hwindow hs
    have hcontU : ContinuousOn (intervalDomainLift (u s))
        (Icc (0 : ℝ) 1) :=
      ((hsol.regularity.2.2.2.2.1 s hsmem).1.1).continuousOn
    have hbdd : BddAbove
        (intervalDomainLift (u s) '' Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image_of_continuousOn hcontU).bddAbove
    have hmax : ∀ y, u s y ≤ u s ⟨xs, hxs⟩ := by
      intro y
      have huy : u s y = intervalDomainLift (u s) y.1 := by
        rw [intervalDomainLift,
          dif_pos (show (y.1 : ℝ) ∈ Icc (0 : ℝ) 1 from y.2)]
      have huxs : u s ⟨xs, hxs⟩ = intervalDomainLift (u s) xs := by
        rw [intervalDomainLift, dif_pos hxs]
      rw [huy, huxs, hargmax]
      exact le_csSup hbdd (mem_image_of_mem _ y.2)
    have hsupeq : intervalDomainM.supNorm (u s) =
        sSup (intervalDomainLift (u s) '' Icc (0 : ℝ) 1) :=
      supNorm_eq_sSup_lift_image
        (fun q => (hsol.u_pos_prime hsmem.1 hsmem.2).le)
    have hterminal : intervalDomainM.supNorm (u t) ≤
        intervalDomainM.supNorm (u s) :=
      intervalDomainM_minimal_supNorm_antitone_positiveTimes
        p ha hb hχ.le huv hsmem.1 hs.2
    have hlevel : uStar + d ≤ intervalDomainLift (u s) xs := by
      rw [hargmax, ← hsupeq]
      exact habove.le.trans hterminal
    have hsB : intervalDomainM.supNorm (u s) ≤ B := by
      dsimp [B]
      exact intervalDomainM_minimal_supNorm_antitone_positiveTimes
        p ha hb hχ.le huv (by norm_num) hs.1
    have hpointB : intervalDomainLift (u s) xs ≤ B := by
      rw [hargmax, ← hsupeq]
      exact hsB
    have hslope := intervalDomainM_minimal_argmax_uniform_strict_slope
      ha hb hχ hsol hsmem.1 hsmem.2 huStar hd
      (by simpa [intervalDomainM] using hmass s hsmem.1)
      hmax hlevel hpointB
    have htd : intervalDomain.timeDeriv u s ⟨xs, hxs⟩ =
        deriv (fun r => intervalDomainLift (u r) xs) s := by
      change deriv (fun r => u r ⟨xs, hxs⟩) s =
        deriv (fun r => intervalDomainLift (u r) xs) s
      congr 1
      funext r
      rw [intervalDomainLift, dif_pos hxs]
    rw [htd] at hslope
    have hKB : K * B = -C := by
      dsimp [K]
      exact div_mul_cancel₀ (-C) hBpos.ne'
    have hmul := mul_le_mul_of_nonpos_left hsB hKneg.le
    rw [hKB, hsupeq] at hmul
    exact hslope.trans hmul
  have hgron := intervalDomainM_supNorm_gronwall_on_window
    hsol hwindow hmaxSlope (t₁ := (1 : ℝ)) (t₂ := t)
      ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simpa [B, C, K] using hgron
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainM_minimal_chiNeg_eventually_supNorm_le_mass_add
    (p : CM2Params) (ha : p.a = 0) (hb : p.b = 0) (hχ : p.χ₀ < 0)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    {uStar d : ℝ} (huStar : 0 < uStar) (hd : 0 < d)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomainM u uStar) :
    ∀ᶠ t in atTop,
      intervalDomainM.supNorm (u t) ≤ uStar + d := by
  let B : ℝ := intervalDomainM.supNorm (u 1)
  have hH2 : 0 < (2 : ℝ) := by norm_num
  have hsol2 := huv.classical 2 hH2
  have hmass1 : intervalDomainM.integral (u 1) = uStar := by
    simpa [intervalDomainM] using hmass 1 (by norm_num)
  have hmass_le := intervalDomainM_classicalSolution_mass_le_supNorm hsol2
    (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Ioo 0 2)
  have hBmass : uStar ≤ B := by simpa [B, hmass1] using hmass_le
  have hBpos : 0 < B := lt_of_lt_of_le huStar hBmass
  have hBlevel : uStar + d ≤ max B (uStar + d) := le_max_right _ _
  let C₀ : ℝ := intervalDomainMMinimalMaxDissipationConstant
    p uStar d (max B (uStar + d))
  let K₀ : ℝ := -C₀ / max B (uStar + d)
  have hB₀pos : 0 < max B (uStar + d) :=
    lt_of_lt_of_le hBpos (le_max_left _ _)
  have hC₀pos : 0 < C₀ := by
    dsimp [C₀]
    exact intervalDomainMMinimalMaxDissipationConstant_pos
      p hχ huStar hd hBlevel
  have hK₀neg : K₀ < 0 := by
    dsimp [K₀]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hC₀pos) hB₀pos
  have hlin : Tendsto (fun t : ℝ => K₀ * (t - 1)) atTop atBot := by
    have hbase : Tendsto (fun t : ℝ => K₀ * t + (-K₀)) atTop atBot :=
      tendsto_atBot_add_const_right _ (-K₀)
        (tendsto_id.const_mul_atTop_of_neg hK₀neg)
    convert hbase using 1
    funext t
    ring
  have hexp : Tendsto (fun t : ℝ => Real.exp (K₀ * (t - 1)))
      atTop (nhds 0) := Real.tendsto_exp_atBot.comp hlin
  have hdecay : Tendsto
      (fun t : ℝ => B * Real.exp (K₀ * (t - 1))) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hexp
  have hthreshold : 0 < uStar + d := by linarith
  have hevlt : ∀ᶠ t in atTop,
      B * Real.exp (K₀ * (t - 1)) < uStar + d :=
    (tendsto_order.1 hdecay).2 _ hthreshold
  filter_upwards [hevlt, eventually_ge_atTop (1 : ℝ)] with t hright ht
  by_contra hnot
  have habove : uStar + d < intervalDomainM.supNorm (u t) :=
    lt_of_not_ge hnot
  have hBt : intervalDomainM.supNorm (u t) ≤ B := by
    dsimp [B]
    exact intervalDomainM_minimal_supNorm_antitone_positiveTimes
      p ha hb hχ.le huv (by norm_num) ht
  have hBeq : max B (uStar + d) = B := max_eq_left (habove.le.trans hBt)
  have hbound := intervalDomainM_minimal_chiNeg_supNorm_decay_if_above_mass_add
    p ha hb hχ huv huStar hd hmass ht habove
  have : intervalDomainM.supNorm (u t) ≤
      B * Real.exp (K₀ * (t - 1)) := by
    simpa [B, C₀, K₀, hBeq] using hbound
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalDomainM_minimal_chiZero_eventually_supNorm_le_mass_add
    (p : CM2Params) (ha : p.a = 0) (hb : p.b = 0) (hχ : p.χ₀ = 0)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    {uStar d : ℝ} (huStar : 0 < uStar) (hd : 0 < d)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomainM u uStar) :
    ∀ᶠ t in atTop,
      intervalDomainM.supNorm (u t) ≤ uStar + d := by
  let B : ℝ := intervalDomainM.supNorm (u 1)
  let ρ : ℝ := unitWindowHeatKernelFloor
  have hρ : 0 < ρ := unitWindowHeatKernelFloor_pos
  have hρd : 0 < ρ * d := mul_pos hρ hd
  have hmassLower : ∀ t, 0 < t → uStar ≤ intervalDomainM.supNorm (u t) := by
    intro t ht
    have hH : 0 < t + 1 := by linarith
    have hsol := huv.classical (t + 1) hH
    have hle := intervalDomainM_classicalSolution_mass_le_supNorm hsol
      (⟨ht, by linarith⟩ : t ∈ Ioo (0 : ℝ) (t + 1))
    have hm_t : intervalDomainM.integral (u t) = uStar := by
      simpa [intervalDomainM] using hmass t ht
    simpa [hm_t] using hle
  have hentry : ∃ n : ℕ,
      intervalDomainM.supNorm (u (1 + (n : ℝ))) ≤ uStar + d := by
    by_contra hnone
    have hnone' : ∀ n : ℕ, uStar + d <
        intervalDomainM.supNorm (u (1 + (n : ℝ))) := by
      intro n
      exact lt_of_not_ge (fun hle => hnone ⟨n, hle⟩)
    have hind : ∀ n : ℕ,
        intervalDomainM.supNorm (u (1 + (n : ℝ))) ≤
          B - (n : ℝ) * ρ * d := by
      intro n
      induction n with
      | zero => simp [B]
      | succ n ih =>
          have hgap : uStar + d ≤
              intervalDomainM.supNorm (u (1 + (n : ℝ))) :=
            (hnone' n).le
          have hdrop := intervalDomainM_minimal_chiZero_supNorm_unit_drop
            p ha hb hχ huv (a := 1 + (n : ℝ))
              (by positivity) huStar hd hmass hgap
          have hdrop' :
              intervalDomainM.supNorm (u (1 + ((n + 1 : ℕ) : ℝ))) ≤
                intervalDomainM.supNorm (u (1 + (n : ℝ))) - ρ * d := by
            simpa [ρ, Nat.cast_add, Nat.cast_one, add_assoc] using hdrop
          calc
            intervalDomainM.supNorm (u (1 + ((n + 1 : ℕ) : ℝ))) ≤
                intervalDomainM.supNorm (u (1 + (n : ℝ))) - ρ * d := hdrop'
            _ ≤ (B - (n : ℝ) * ρ * d) - ρ * d :=
              sub_le_sub_right ih _
            _ = B - ((n + 1 : ℕ) : ℝ) * ρ * d := by
              norm_num [Nat.cast_add, Nat.cast_one]
              ring
    obtain ⟨n, hn⟩ := exists_nat_gt ((B - uStar) / (ρ * d))
    have hn' : B - uStar < (n : ℝ) * (ρ * d) :=
      (div_lt_iff₀ hρd).mp hn
    have hlower := hmassLower (1 + (n : ℝ)) (by positivity)
    have hupper := hind n
    nlinarith
  obtain ⟨n, hn⟩ := hentry
  refine eventually_atTop.2 ⟨1 + (n : ℝ), ?_⟩
  intro t ht
  exact (intervalDomainM_minimal_supNorm_antitone_positiveTimes
    p ha hb hχ.le huv (by positivity) ht).trans hn
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Static tail rigidity upgrades convergence of the spatial maximum to
uniform convergence whenever the physical mass is fixed. Uses Hölder-1/2
regularity for general `m` (no `hm : p.m = 1` needed). -/
 theorem intervalDomainM_minimal_uniform_u_converges_of_eventual_max
    (p : CM2Params)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    {uStar : ℝ} (huStar : 0 < uStar)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomainM u uStar)
    (hmax : ∀ d, 0 < d → ∀ᶠ t in atTop,
      intervalDomainM.supNorm (u t) ≤ uStar + d) :
    UniformConvergesInSup intervalDomainM u uStar := by
  obtain ⟨Thol, _Mhol, G, hThol, _hMhol, hG, _hsupHol, hhol⟩ :=
    intervalDomainM_globalBounded_eventual_holder p huv
  unfold UniformConvergesInSup
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hstatic⟩ :=
    intervalDomainM_uniform_close_of_mass_and_upper_of_holder
      huStar hG (by linarith : 0 < ε / 2)
  have hmaxδ := hmax δ hδ
  apply eventually_atTop.1
  filter_upwards [hmaxδ,
    eventually_ge_atTop (max Thol (1 : ℝ))] with t hmax_t ht
  have htPos : 0 < t := lt_of_lt_of_le zero_lt_one
    ((le_max_right Thol (1 : ℝ)).trans ht)
  have hH : 0 < t + 1 := by linarith
  have hsol := huv.classical (t + 1) hH
  have htMem : t ∈ Ioo (0 : ℝ) (t + 1) := ⟨htPos, by linarith⟩
  let ft : C(intervalDomainPoint, ℝ) :=
    ⟨u t, IntervalDomainM.solutionSlice_continuous hsol htMem⟩
  have hft_nonneg : ∀ x, 0 ≤ ft x := fun _x =>
    (hsol.u_pos_prime htMem.1 htMem.2).le
  have hft_upper : ∀ x, ft x ≤ uStar + δ := by
    intro x
    have habs := abs_lift_le_supNorm_M hsol htMem x.2
    have hpoint : ft x ≤ intervalDomainM.supNorm (u t) :=
      le_trans (le_abs_self (ft x)) (by
        have hsimpa := habs;
        simp only [intervalDomainLift, Subtype.coe_prop, ↓reduceDIte, ContinuousMap.coe_mk,
                   ge_iff_le, ft] at hsimpa ⊢; exact hsimpa)
    exact hpoint.trans hmax_t
  have hft_mass : uStar - δ ≤ intervalDomain.integral ft := by
    have hm_t : intervalDomainM.integral (u t) = uStar := by
      simpa [intervalDomainM] using hmass t htPos
    have : intervalDomain.integral ft = uStar := hm_t
    linarith [hδ.le]
  have hft_hol : ∀ x y, |ft x - ft y| ≤ G * |x.1 - y.1| ^ ((1 : ℝ) / 2) := by
    intro x y
    exact hhol t ((le_max_left Thol (1 : ℝ)).trans ht) x y
  have hpointClose : ∀ x, |ft x - uStar| < ε / 2 :=
    hstatic ft hft_nonneg hft_upper hft_mass hft_hol
  have hsup_le : intervalDomainM.supNorm (fun x => u t x - uStar) ≤ ε / 2 := by
    change intervalDomain.supNorm (fun x => u t x - uStar) ≤ ε / 2
    exact intervalDomain_supNorm_le_of_pointwise_abs_le
      (fun x => (hpointClose x).le)
  have hsup_nonneg : 0 ≤
      intervalDomainM.supNorm (fun x => u t x - uStar) := by
    change 0 ≤ intervalDomain.supNorm (fun x => u t x - uStar)
    exact intervalDomain_supNorm_nonneg_of_pointwise_abs_bounded
      (fun x => (hpointClose x).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Uniform convergence of the population to its physical mass
for the faithful general-`m` minimal model with χ₀ ≤ 0. -/
theorem intervalDomainM_minimal_chiNonpos_uniform_u_converges
    (p : CM2Params) (ha : p.a = 0) (hb : p.b = 0) (hχ : p.χ₀ ≤ 0)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    {uStar : ℝ} (huStar : 0 < uStar)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomainM u uStar) :
    UniformConvergesInSup intervalDomainM u uStar := by
  have heventualMax : ∀ d, 0 < d → ∀ᶠ t in atTop,
      intervalDomainM.supNorm (u t) ≤ uStar + d := by
    intro d hd
    rcases lt_or_eq_of_le hχ with hneg | hzero
    · exact intervalDomainM_minimal_chiNeg_eventually_supNorm_le_mass_add
        p ha hb hneg huv huStar hd hmass
    · exact intervalDomainM_minimal_chiZero_eventually_supNorm_le_mass_add
        p ha hb hzero huv huStar hd hmass
  exact intervalDomainM_minimal_uniform_u_converges_of_eventual_max
    p huv huStar hmass heventualMax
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
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Unconditional faithful eventual-exponential positive branch of Paper 3
Theorem 2.3 for the general-`m` unit-interval equation. -/
theorem intervalDomainM_Theorem_2_3_positiveEventual
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) :
    ∀ (ha : 0 < p.a) (hb : 0 < p.b),
      let eq := positiveEquilibrium p ⟨ha, hb⟩
      EventuallyGloballyExponentiallyStableNonminimal
        intervalDomainM p intervalDomainMSectorialStabilityNorms
          eq.1 eq.2 := by
  intro ha hb
  dsimp
  exact intervalDomainM_eventualGlobal_of_globallyAsymptotic
    p ha (paper3ConstantEquilibrium_positive p ha hb)
    (unitInterval_positiveEquilibrium_linearlyStable_of_chi_nonpos p hχ ha hb)
    (intervalDomainM_chiNonpos_globallyAsymptoticallyStableNonminimal p hχ ha hb)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Uniform sup convergence on the mass hyperplane, combined with the
general-`m` mass-constrained bootstrap, yields eventual exponential C¹
convergence.  This is the general-`m` analog of
`intervalDomain_minimal_eventualC1_of_uniformSup_of_massGap`. -/
theorem intervalDomainM_minimal_eventualC1_of_uniformSup_of_massGap
    (p : CM2Params) (ha0 : p.a = 0) (hb0 : p.b = 0)
    {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    {gap : ℝ}
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomainM u uStar)
    (hconv : UniformConvergesInSup intervalDomainM u uStar) :
    ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
      EventualExponentialC1ConvergenceWith
        intervalDomainM intervalDomainMSectorialStabilityNorms
          u v uStar vStar C rate t₀ := by
  let sigma : ℝ := 7 / 8
  have hsigmaStrong : 3 / 4 < sigma := by norm_num [sigma]
  have hsigma1 : sigma < 1 := by norm_num [sigma]
  obtain ⟨deltaBasin, hdeltaBasin, T, hT, henter⟩ :=
    intervalDomainMassSupToStrongBasinEntryGeneralM
      p hsigmaStrong hsigma1 ha0 hb0 heq hgap
  have hevent : ∀ᶠ t : ℝ in atTop,
      intervalDomainM.supNorm (fun x => u t x - uStar) < deltaBasin :=
    hconv.eventually (Iio_mem_nhds hdeltaBasin)
  obtain ⟨threshold, hthreshold⟩ := (eventually_atTop.1 hevent)
  let tau₁ : ℝ := max threshold 1
  have htau₁ : 0 < tau₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hclose : SupCloseToConstant intervalDomainM (u tau₁) uStar deltaBasin :=
    hthreshold tau₁ (le_max_left _ _)
  have hsol := huv.classical (tau₁ + 1) (by linarith)
  have hpid : PositiveInitialDatum intervalDomainM (u tau₁) :=
    positiveInitialDatum_of_paperPositiveInitialDatumM
      (classicalSolution_slice_paperPositiveInitialDatumM
        hsol ⟨htau₁, by linarith⟩)
  let us : ℝ → intervalDomainPoint → ℝ := fun t x => u (t + tau₁) x
  let vs : ℝ → intervalDomainPoint → ℝ := fun t x => v (t + tau₁) x
  have hshiftGlobal :
      IsPaper2GlobalClassicalSolution intervalDomainM p us vs := by
    intro T₂ hT₂
    have hsum : 0 < T₂ + tau₁ := by linarith
    have hsolT := huv.classical (T₂ + tau₁) hsum
    have hshift := classicalSolution_timeShiftM hsolT htau₁ (by linarith)
    have hsimpa := hshift; simp only [add_sub_cancel_right] at hsimpa ⊢; exact hsimpa
  have hshiftTrace : InitialTrace intervalDomainM (u tau₁) us := by
    exact timeShiftInitialTraceM hsol htau₁ (by linarith)
  have hshiftMass :
      HasEquilibriumMassOnPositiveTimes intervalDomainM us uStar := by
    intro t ht
    exact hmass (t + tau₁) (by linarith)
  have hentry := henter (u tau₁) hpid hclose us vs
    hshiftGlobal hshiftTrace hshiftMass
  let tauRestart : ℝ := T + tau₁
  have htauRestart : 0 < tauRestart := by dsimp [tauRestart]; linarith
  have hrestart :
      intervalDomainX2SigmaDistance sigma uStar (u tauRestart) ≤
        intervalDomainStrongBootstrapRadiusGeneralM
          p sigma uStar vStar gap heq / 2 := by
    change intervalDomainX2SigmaDistance sigma uStar (u (T + tau₁)) ≤ _
    simpa [us] using hentry.2
  have hresult :=
    intervalDomainM_minimal_eventualC1_of_X2Sigma_restart_of_massGap
      p ha0 hb0 heq hgap huv.1 hmass htauRestart hrestart
  let R := intervalDomainStrongBootstrapRadiusGeneralM
    p sigma uStar vStar gap heq
  let rate := gap / 4
  let Cu := intervalDomainX2SigmaValueTrace sigma +
    intervalDomainX2SigmaDerivativeTrace sigma
  let Cv := 4 * paper3UniformSignalStrongConstant p uStar heq.u_pos *
    intervalDomainX2SigmaC1Envelope sigma
  let C := (1 + Cu + Cv) * R * Real.exp (rate * tauRestart)
  have hR : 0 < R := intervalDomainStrongBootstrapRadiusGeneralM_pos
    p heq hgap.1 (by norm_num [sigma] : 0 < sigma) hsigma1
  have hrate : 0 < rate := by dsimp [rate]; linarith [hgap.1]
  have hCu : 0 ≤ Cu := add_nonneg
    (intervalDomainX2SigmaValueTrace_nonneg sigma)
    (intervalDomainX2SigmaDerivativeTrace_nonneg sigma)
  have hCv : 0 ≤ Cv := mul_nonneg
    (mul_nonneg (by norm_num)
      (paper3UniformSignalStrongConstant_pos p uStar heq.u_pos).le)
    (intervalDomainX2SigmaC1Envelope_pos sigma).le
  have hC : 0 < C := mul_pos
    (mul_pos (by linarith : (0 : ℝ) < 1 + Cu + Cv) hR)
    (Real.exp_pos _)
  exact ⟨C, hC, rate, hrate, tauRestart, htauRestart, hresult⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Qualitative global attraction for the nonpositive-sensitivity minimal
model on its physical-mass hyperplane, for the faithful general-`m` equation.

The `m = 1` version uses heat equation arguments (Fourier decay);
the general-`m` version requires porous medium convergence. -/
theorem intervalDomainM_chiNonpos_globallyAsymptoticallyStableMinimal
    (p : CM2Params)
    (ha0 : p.a = 0) (hb0 : p.b = 0) (hχ : p.χ₀ ≤ 0)
    {uStar : ℝ} (huStar : 0 < uStar) :
    let eq := minimalEquilibrium p uStar
    GloballyAsymptoticallyStableMinimalOnPhysicalMass
      intervalDomainM p eq.1 eq.2 := by
  dsimp
  intro u v huv hmass
  exact intervalDomainM_minimal_chiNonpos_uniform_u_converges
    p ha0 hb0 hχ huv huStar hmass
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Unconditional faithful eventual-exponential minimal branch of Paper 3
Theorem 2.3 for the general-`m` unit-interval equation. -/
theorem intervalDomainM_Theorem_2_3_minimalEventual
    (p : CM2Params) (hχ : p.χ₀ ≤ 0)
    (ha0 : p.a = 0) (hb0 : p.b = 0) :
    ∀ uStar > 0,
      let eq := minimalEquilibrium p uStar
      EventuallyGloballyExponentiallyStableMinimal
        intervalDomainM p intervalDomainMSectorialStabilityNorms
          eq.1 eq.2 := by
  intro uStar huStar
  let eq := minimalEquilibrium p uStar
  have heq : Paper3ConstantEquilibrium p eq.1 eq.2 := by
    simpa [eq] using paper3ConstantEquilibrium_minimal
      p ha0 hb0 uStar huStar
  have hgap : UnitIntervalLinearMassSpectralGap p eq.1 eq.2
      unitIntervalNeumannSpectrum.firstNonzero := by
    simpa [eq] using
      minimalEquilibrium_UnitIntervalLinearMassSpectralGap_of_chi_nonpos
        p hχ ha0 huStar
  have hglobal :
      GloballyAsymptoticallyStableMinimalOnPhysicalMass
        intervalDomainM p eq.1 eq.2 := by
    simpa [eq] using
      intervalDomainM_chiNonpos_globallyAsymptoticallyStableMinimal
        p ha0 hb0 hχ huStar
  refine ⟨hglobal, ?_⟩
  intro u v huv hmass
  exact intervalDomainM_minimal_eventualC1_of_uniformSup_of_massGap
    p ha0 hb0 heq hgap huv hmass (hglobal u v huv hmass)
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) :
    Theorem_2_3_EventualGlobalStability
      intervalDomainM p intervalDomainMSectorialStabilityNorms := by
  intro hχ _hmLower
  constructor
  · exact intervalDomainM_Theorem_2_3_positiveEventual p hχ
  · intro ha0 hb0
    exact intervalDomainM_Theorem_2_3_minimalEventual
      p hχ ha0 hb0
