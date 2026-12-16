-- Prove2me | solution 1 for Chemotaxis.Paper2.intervalDomain_Paper2MassComparisonPrinciple
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:15:56.584136+00:00
-- url     : https://prove2.me/submissions/203bae13-2a67-4c8e-ba79-70844b9a4ae1

import Definitions.hex_51.hex_01.Def_Chemotaxis_PDE_Interval_IntervalDomainExistence
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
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
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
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
 theorem intervalDomainLift_continuousOn_Icc_of_continuous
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
 theorem intervalDomain_solution_lift_continuousOn_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
  ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
 theorem intervalDomain_solution_lift_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  have h := intervalDomainLift_coe_apply (u t) ⟨x, hx⟩
  calc (0 : ℝ) < u t ⟨x, hx⟩ := hsol.u_pos_prime ht.1 ht.2
    _ = intervalDomainLift (u t) x := h.symm
 theorem intervalDomain_solution_slice_abs_bddAbove
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    BddAbove (Set.range (fun x : intervalDomain.Point => |u t x|)) := by
  classical
  have hcont := intervalDomain_solution_lift_continuousOn_Icc hsol ht
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont.abs).bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx := hM ⟨x.1, x.2, rfl⟩
  have hlift : intervalDomainLift (u t) x.1 = u t x :=
    intervalDomainLift_coe_apply (u t) x
  simpa [hlift] using hx
 theorem bddAbove_range_abs_diff_of_bddAbove
    {f g : intervalDomain.Point → ℝ}
    (hf : BddAbove (Set.range (fun x => |f x|)))
    (hg : BddAbove (Set.range (fun x => |g x|))) :
    BddAbove (Set.range (fun x => |f x - g x|)) := by
  obtain ⟨Mf, hMf⟩ := hf
  obtain ⟨Mg, hMg⟩ := hg
  refine ⟨Mf + Mg, ?_⟩
  rintro _ ⟨x, rfl⟩
  calc |f x - g x| ≤ |f x| + |g x| := abs_sub _ _
    _ ≤ Mf + Mg := add_le_add (hMf ⟨x, rfl⟩) (hMg ⟨x, rfl⟩)
 theorem intervalDomain_mass_tendsto_initial
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomain.Point → ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomain u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (htrace : InitialTrace intervalDomain u₀ u) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t < δ → t < T →
      |intervalDomain.integral (u t) - intervalDomain.integral u₀| < ε := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := htrace ε hε
  refine ⟨δ, hδ_pos, ?_⟩
  intro t ht0 htδ htT
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hu_cont := intervalDomain_solution_lift_continuousOn_Icc hsol ht
  have hu0_cont := intervalDomainLift_continuousOn_Icc_of_continuous hu₀.admissible.2
  have hu_int : IntervalIntegrable (intervalDomainLift (u t)) volume 0 1 := by
    have hu_cont_uIcc : ContinuousOn (intervalDomainLift (u t)) (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hu_cont
    exact hu_cont_uIcc.intervalIntegrable
  have hu0_int : IntervalIntegrable (intervalDomainLift u₀) volume 0 1 :=
    by
      have hu0_cont_uIcc : ContinuousOn (intervalDomainLift u₀) (Set.uIcc (0 : ℝ) 1) := by
        simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hu0_cont
      exact hu0_cont_uIcc.intervalIntegrable
  have hbdd_u := intervalDomain_solution_slice_abs_bddAbove hsol ht
  have hbdd_diff :
      BddAbove (Set.range (fun x : intervalDomain.Point => |u t x - u₀ x|)) :=
    bddAbove_range_abs_diff_of_bddAbove hbdd_u hu₀.admissible.1
  have hle := intervalDomain_integral_abs_sub_le_supNorm
    (f := u t) (g := u₀) hu_int hu0_int hbdd_diff
  exact lt_of_le_of_lt hle (hδ t ht0 htδ)
theorem intervalDomain_mass_jensen
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    (intervalDomain.integral (u t)) ^ (1 + p.α) ≤
      intervalDomain.integral (fun x => (u t x) ^ (1 + p.α)) := by
  let f : ℝ → ℝ := intervalDomainLift (u t)
  have hfcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    dsimp [f]
    exact intervalDomain_solution_lift_continuousOn_Icc hsol ht
  have hfpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x := by
    intro x hx
    dsimp [f]
    exact intervalDomain_solution_lift_pos_Icc hsol ht x hx
  have hpone : (1 : ℝ) ≤ 1 + p.α := by linarith [p.hα]
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ (1 + p.α)) :=
    convexOn_rpow hpone
  have hcontpow : ContinuousOn (fun x : ℝ => x ^ (1 + p.α)) (Set.Ici (0 : ℝ)) :=
    (Real.continuous_rpow_const (by linarith [p.hα] : 0 ≤ 1 + p.α)).continuousOn
  have hfs : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), f x ∈ Set.Ici (0 : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun x hx => (hfpos x ⟨le_of_lt hx.1, hx.2⟩).le
  have hfi_on : IntegrableOn f (Set.Ioc (0 : ℝ) 1) volume :=
    hfcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hpowcont_Icc : ContinuousOn (fun x => f x ^ (1 + p.α)) (Set.Icc (0 : ℝ) 1) :=
    hfcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hfpos x hx)))
  have hgi_on : IntegrableOn ((fun x : ℝ => x ^ (1 + p.α)) ∘ f)
      (Set.Ioc (0 : ℝ) 1) volume := by
    change IntegrableOn (fun x => f x ^ (1 + p.α)) (Set.Ioc (0 : ℝ) 1) volume
    exact hpowcont_Icc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hJ := hconv.map_set_average_le (μ := volume) (t := Set.Ioc (0 : ℝ) 1)
    hcontpow isClosed_Ici ?h0 ?htop hfs hfi_on hgi_on
  · have hμ : volume.real (Set.Ioc (0 : ℝ) 1) = 1 := by
      rw [Measure.real, Real.volume_Ioc]
      norm_num
    have hAvg_f :
        (⨍ x in Set.Ioc (0 : ℝ) 1, f x ∂volume) =
          ∫ x in (0 : ℝ)..1, f x := by
      rw [MeasureTheory.setAverage_eq, hμ]
      simp [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hAvg_pow :
        (⨍ x in Set.Ioc (0 : ℝ) 1, f x ^ (1 + p.α) ∂volume) =
          ∫ x in (0 : ℝ)..1, f x ^ (1 + p.α) := by
      rw [MeasureTheory.setAverage_eq, hμ]
      simp [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    rw [hAvg_f, hAvg_pow] at hJ
    have hpow_int_eq :
        (∫ x in (0 : ℝ)..1, f x ^ (1 + p.α)) =
          intervalDomainIntegral (fun x => (u t x) ^ (1 + p.α)) := by
      unfold intervalDomainIntegral
      apply intervalIntegral.integral_congr
      intro x hx
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hx
      simp [f, intervalDomainLift, hxIcc]
    change (∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x) ^ (1 + p.α) ≤
      intervalDomainIntegral (fun x => (u t x) ^ (1 + p.α))
    rwa [hpow_int_eq] at hJ
  · simp [Real.volume_Ioc]
  · simp [Real.volume_Ioc]
theorem intervalDomain_reaction_integral_eq
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    intervalDomain.integral
        (fun x => u t x * (p.a - p.b * (u t x) ^ p.α)) =
      p.a * intervalDomain.integral (u t) -
        p.b * intervalDomain.integral (fun x => (u t x) ^ (1 + p.α)) := by
  let f : ℝ → ℝ := intervalDomainLift (u t)
  have hfcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    dsimp [f]
    exact intervalDomain_solution_lift_continuousOn_Icc hsol ht
  have hfpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x := by
    intro x hx
    dsimp [f]
    exact intervalDomain_solution_lift_pos_Icc hsol ht x hx
  have hf_int : IntervalIntegrable f volume 0 1 := by
    have hfcont_uIcc : ContinuousOn f (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hfcont
    exact hfcont_uIcc.intervalIntegrable
  have hpowα_cont : ContinuousOn (fun x => f x ^ p.α) (Set.Icc (0 : ℝ) 1) :=
    hfcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hfpos x hx)))
  have hpowα_int : IntervalIntegrable (fun x => f x ^ p.α) volume 0 1 :=
    by
      have hpowα_cont_uIcc :
          ContinuousOn (fun x => f x ^ p.α) (Set.uIcc (0 : ℝ) 1) := by
        simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hpowα_cont
      exact hpowα_cont_uIcc.intervalIntegrable
  have hpow1_cont : ContinuousOn (fun x => f x ^ (1 + p.α)) (Set.Icc (0 : ℝ) 1) :=
    hfcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hfpos x hx)))
  have hpow1_int : IntervalIntegrable (fun x => f x ^ (1 + p.α)) volume 0 1 :=
    by
      have hpow1_cont_uIcc :
          ContinuousOn (fun x => f x ^ (1 + p.α)) (Set.uIcc (0 : ℝ) 1) := by
        simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hpow1_cont
      exact hpow1_cont_uIcc.intervalIntegrable
  have hreact_congr :
      intervalDomain.integral
          (fun x => u t x * (p.a - p.b * (u t x) ^ p.α)) =
        ∫ y in (0 : ℝ)..1, f y * (p.a - p.b * f y ^ p.α) := by
    unfold intervalDomain intervalDomainIntegral
    apply intervalIntegral.integral_congr
    intro y hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hy
    simp [f, intervalDomainLift, hyIcc]
  have hpow_congr :
      intervalDomain.integral (fun x => (u t x) ^ (1 + p.α)) =
        ∫ y in (0 : ℝ)..1, f y ^ (1 + p.α) := by
    unfold intervalDomain intervalDomainIntegral
    apply intervalIntegral.integral_congr
    intro y hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hy
    simp [f, intervalDomainLift, hyIcc]
  have hmass_congr :
      intervalDomain.integral (u t) = ∫ y in (0 : ℝ)..1, f y := rfl
  rw [hreact_congr, hpow_congr, hmass_congr]
  have hprod :
      (∫ y in (0 : ℝ)..1, f y * (p.a - p.b * f y ^ p.α)) =
        ∫ y in (0 : ℝ)..1, (p.a * f y - p.b * f y ^ (1 + p.α)) := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hy
    have hfy : 0 < f y := hfpos y hyIcc
    have hpow : f y * (f y ^ p.α) = f y ^ (1 + p.α) := by
      have hpowadd : f y ^ (1 + p.α) = f y ^ 1 * f y ^ p.α := by
        simpa using Real.rpow_add hfy (1 : ℝ) p.α
      simpa [Real.rpow_one] using hpowadd.symm
    calc
      f y * (p.a - p.b * f y ^ p.α)
          = p.a * f y - p.b * (f y * f y ^ p.α) := by ring
      _ = p.a * f y - p.b * f y ^ (1 + p.α) := by rw [hpow]
  rw [hprod]
  rw [intervalIntegral.integral_sub (hf_int.const_mul p.a) (hpow1_int.const_mul p.b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
 theorem intervalDomain_reaction_integral_le_logistic
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    intervalDomain.integral
        (fun x => u t x * (p.a - p.b * (u t x) ^ p.α)) ≤
      intervalDomain.integral (u t) *
        (p.a - p.b * (intervalDomain.integral (u t)) ^ p.α) := by
  set M : ℝ := intervalDomain.integral (u t)
  set P : ℝ := intervalDomain.integral (fun x => (u t x) ^ (1 + p.α))
  have hJ : M ^ (1 + p.α) ≤ P := by
    dsimp [M, P]
    exact intervalDomain_mass_jensen hsol ht
  have hM_pos : 0 < M := by
    dsimp [M]
    unfold intervalDomain intervalDomainIntegral
    exact intervalIntegral.integral_pos (show (0 : ℝ) < 1 by norm_num)
      (intervalDomain_solution_lift_continuousOn_Icc hsol ht)
      (fun y hy => (intervalDomain_solution_lift_pos_Icc hsol ht y
        ⟨le_of_lt hy.1, hy.2⟩).le)
      ⟨(1 : ℝ) / 2, ⟨by norm_num, by norm_num⟩,
        intervalDomain_solution_lift_pos_Icc hsol ht ((1 : ℝ) / 2)
          ⟨by norm_num, by norm_num⟩⟩
  have hM_nonneg : 0 ≤ M := hM_pos.le
  have hEq := intervalDomain_reaction_integral_eq hsol ht
  rw [hEq]
  have hpow_add : M ^ (1 + p.α) = M * M ^ p.α := by
    rw [show (1 + p.α) = 1 + p.α by rfl, Real.rpow_add hM_pos,
      Real.rpow_one]
  have hRle : p.a * M - p.b * P ≤ p.a * M - p.b * (M ^ (1 + p.α)) := by
    nlinarith [mul_le_mul_of_nonneg_left hJ p.hb]
  rw [hpow_add] at hRle
  change p.a * M - p.b * P ≤ M * (p.a - p.b * M ^ p.α)
  nlinarith
end
end Chemotaxis.Paper2
end

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology
open Chemotaxis

theorem solution
    (p : CM2Params) :
    Paper2MassComparisonPrinciple intervalDomain p := by
  intro u₀ hu₀ T hT u v hsol htrace hmassDeriv
  let M : ℝ → ℝ := fun t => intervalDomain.integral (u t)
  have hM_cont : ContinuousOn M (Set.Ioo (0 : ℝ) T) := by
    intro t ht
    exact (hmassDeriv t ht.1 ht.2).continuousAt.continuousWithinAt
  have hM_initial :
      ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t < δ → t < T →
        |M t - intervalDomain.integral u₀| < ε := by
    simpa [M] using intervalDomain_mass_tendsto_initial hu₀ hsol htrace
  refine ⟨?_, ?_⟩
  · intro ha hb t ht0 htT
    have hderiv_zero :
        ∀ s ∈ Set.Ioo (0 : ℝ) T, deriv M s = 0 := by
      intro s hs
      have hder := hmassDeriv s hs.1 hs.2
      have hval :
          intervalDomain.integral
              (fun x => u s x * (p.a - p.b * (u s x) ^ p.α)) = 0 := by
        rw [ha, hb]
        unfold intervalDomain intervalDomainIntegral
        simp
      rw [hder.deriv, hval]
    have hdiff : DifferentiableOn ℝ M (Set.Ioo (0 : ℝ) T) := by
      intro s hs
      exact (hmassDeriv s hs.1 hs.2).differentiableAt.differentiableWithinAt
    have hconst :
        ∀ s₁ ∈ Set.Ioo (0 : ℝ) T, ∀ s₂ ∈ Set.Ioo (0 : ℝ) T,
          M s₁ = M s₂ := fun s₁ hs₁ s₂ hs₂ =>
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        hdiff hderiv_zero hs₁ hs₂
    have h_abs : ∀ ε > 0, |M t - intervalDomain.integral u₀| < ε := by
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := hM_initial ε hε
      set s := min (δ / 2) (T / 2)
      have hs_pos : 0 < s := lt_min (by linarith) (by linarith)
      have hs_lt_δ : s < δ :=
        lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hs_lt_T : s < T :=
        lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have h1 : M t = M s := hconst t ⟨ht0, htT⟩ s ⟨hs_pos, hs_lt_T⟩
      rw [h1]
      exact hδ s hs_pos hs_lt_δ hs_lt_T
    have h_eq : M t = intervalDomain.integral u₀ := by
      have hzero : M t - intervalDomain.integral u₀ = 0 := by
        by_contra hne
        have hpos : 0 < |M t - intervalDomain.integral u₀| := abs_pos.mpr hne
        exact absurd (h_abs _ hpos) (lt_irrefl _)
      linarith
    exact h_eq
  · intro ha hb t ht0 htT
    set K : ℝ := (p.a / p.b) ^ (1 / p.α)
    by_cases hle : M t ≤ K
    · have hvol : intervalDomain.volume = 1 := rfl
      change M t ≤
        max (intervalDomain.integral u₀) (K * intervalDomain.volume)
      rw [hvol, mul_one]
      exact le_trans hle (le_max_right _ _)
    push Not at hle
    have hK_nonneg : 0 ≤ K := by
      dsimp [K]
      exact Real.rpow_nonneg (div_nonneg ha.le hb.le) _
    have hM_deriv_nonpos :
        ∀ s ∈ Set.Ioo (0 : ℝ) T, K < M s →
          ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt M d s := by
      intro s hs hgt
      have hder := hmassDeriv s hs.1 hs.2
      have hle_log := intervalDomain_reaction_integral_le_logistic hsol hs
      have hMpos : 0 < M s := lt_of_le_of_lt hK_nonneg hgt
      have hα_ne : p.α ≠ 0 := ne_of_gt p.hα
      have h_lhs : K ^ p.α = p.a / p.b := by
        rw [show K = (p.a / p.b) ^ (1 / p.α) by rfl,
          ← Real.rpow_mul (div_nonneg ha.le hb.le), one_div_mul_cancel hα_ne,
          Real.rpow_one]
      have hMα_gt : p.a / p.b < (M s) ^ p.α := by
        have hraw := Real.rpow_lt_rpow hK_nonneg hgt p.hα
        rwa [h_lhs] at hraw
      have h_bMα : p.a < p.b * (M s) ^ p.α := by
        have hcalc := mul_lt_mul_of_pos_left hMα_gt hb
        rwa [mul_div_cancel₀ _ (ne_of_gt hb)] at hcalc
      have hreact_neg : p.a - p.b * (M s) ^ p.α < 0 := by linarith
      have hprod_neg : M s * (p.a - p.b * (M s) ^ p.α) < 0 :=
        mul_neg_of_pos_of_neg hMpos hreact_neg
      refine ⟨intervalDomain.integral
          (fun x => u s x * (p.a - p.b * (u s x) ^ p.α)), ?_, ?_⟩
      · exact le_trans hle_log (le_of_lt hprod_neg)
      · exact hder
    have hAbove : ∀ s ∈ Set.Ioc (0 : ℝ) t, K < M s :=
      threshold_persists_below_of_hasDerivAt_nonpos
        ht0 htT hM_cont hM_deriv_nonpos hle
    have hM_antitone : ∀ s ∈ Set.Ioc (0 : ℝ) t, M t ≤ M s := by
      intro s hs
      obtain ⟨hs_pos, hs_le⟩ := hs
      have hIcc_sub_Ioo : Set.Icc s t ⊆ Set.Ioo (0 : ℝ) T :=
        fun s' ⟨h1, h2⟩ =>
          ⟨lt_of_lt_of_le hs_pos h1, lt_of_le_of_lt h2 htT⟩
      have hIcc_sub_Ioc : Set.Icc s t ⊆ Set.Ioc (0 : ℝ) t :=
        fun s' ⟨h1, h2⟩ => ⟨lt_of_lt_of_le hs_pos h1, h2⟩
      have hM_cont_Icc : ContinuousOn M (Set.Icc s t) :=
        hM_cont.mono hIcc_sub_Ioo
      have hM_deriv_Ioo :
          ∀ s' ∈ Set.Ioo s t,
            DifferentiableAt ℝ M s' ∧ deriv M s' ≤ 0 := by
        intro s' hs'
        have hs'_in_Ioo : s' ∈ Set.Ioo (0 : ℝ) T :=
          hIcc_sub_Ioo ⟨hs'.1.le, hs'.2.le⟩
        have hs'_in_Ioc : s' ∈ Set.Ioc (0 : ℝ) t :=
          hIcc_sub_Ioc ⟨hs'.1.le, hs'.2.le⟩
        obtain ⟨d, hd_nonpos, hd⟩ :=
          hM_deriv_nonpos s' hs'_in_Ioo (hAbove s' hs'_in_Ioc)
        exact ⟨hd.differentiableAt, by rw [hd.deriv]; exact hd_nonpos⟩
      have hDiff_Ioo : DifferentiableOn ℝ M (Set.Ioo s t) :=
        fun s' hs' => (hM_deriv_Ioo s' hs').1.differentiableWithinAt
      have hDeriv_nonpos :
          ∀ s' ∈ interior (Set.Icc s t), deriv M s' ≤ 0 := by
        intro s' hs'
        rw [interior_Icc] at hs'
        exact (hM_deriv_Ioo s' hs').2
      have hAntitone : AntitoneOn M (Set.Icc s t) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hM_cont_Icc
        · rw [interior_Icc]; exact hDiff_Ioo
        · exact hDeriv_nonpos
      exact hAntitone (Set.left_mem_Icc.mpr hs_le)
        (Set.right_mem_Icc.mpr hs_le) hs_le
    have hM_t_le_u₀ : M t ≤ intervalDomain.integral u₀ := by
      have h_lt_all : ∀ ε > 0, M t < intervalDomain.integral u₀ + ε := by
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := hM_initial ε hε
        set s := min (δ / 2) (t / 2)
        have hs_pos : 0 < s := lt_min (by linarith) (by linarith)
        have hs_lt_δ : s < δ :=
          lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hs_lt_t : s < t :=
          lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have h1 : M t ≤ M s := hM_antitone s ⟨hs_pos, hs_lt_t.le⟩
        have h2 : |M s - intervalDomain.integral u₀| < ε :=
          hδ s hs_pos hs_lt_δ (lt_trans hs_lt_t htT)
        have h3 : M s < intervalDomain.integral u₀ + ε :=
          by linarith [(abs_sub_lt_iff.mp h2).1]
        exact lt_of_le_of_lt h1 h3
      by_contra hgt
      push Not at hgt
      have := h_lt_all (M t - intervalDomain.integral u₀) (by linarith)
      linarith
    have hvol : intervalDomain.volume = 1 := rfl
    change M t ≤
      max (intervalDomain.integral u₀) (K * intervalDomain.volume)
    rw [hvol, mul_one]
    exact le_trans hM_t_le_u₀ (le_max_left _ _)
