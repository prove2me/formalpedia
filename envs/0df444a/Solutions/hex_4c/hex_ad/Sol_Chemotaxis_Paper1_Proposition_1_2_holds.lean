-- Prove2me | solution 1 for Chemotaxis.Paper1.Proposition_1_2.holds
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:39:57.890259+00:00
-- url     : https://prove2.me/submissions/3392bff0-8f84-4afb-8589-9f766f400887

import Definitions.hex_3a.hex_b7.Def_Chemotaxis_Paper1_Proposition12Consequences
import Definitions.hex_03.hex_b4.Def_Chemotaxis_Paper1_Proposition12PositiveBranchCritical
import Definitions.hex_01.hex_08.Def_Chemotaxis_Paper1_Proposition12PositiveBranchSupercritical
import Definitions.hex_ec.hex_3b.Def_Chemotaxis_Paper1_WholeLineCauchyLongTimeFloor
import Definitions.hex_36.hex_ae.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGlobalStrictPositivityNatural
import Mathlib
import Theorems.hex_3b.hex_15.Thm_Chemotaxis_Paper1_exists_initial_chiPosWholeLineRectangle
import Theorems.hex_2d.hex_fb.Thm_Chemotaxis_Paper1_exists_initial_chiPosWholeLineSupercriticalRectangle
import Theorems.hex_cd.hex_bd.Thm_Chemotaxis_Paper1_exists_next_chiPosWholeLineRectangle
import Theorems.hex_55.hex_33.Thm_Chemotaxis_Paper1_exists_next_chiPosWholeLineSupercriticalRectangle
import Theorems.hex_60.hex_74.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Ico
import Theorems.hex_49.hex_47.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_chiPosEquilibriumDescent_Ico
import Theorems.hex_fc.hex_ea.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Ico
import Theorems.hex_85.hex_f6.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_exp_floor_Ico

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem UniformlyPositive.strictlyPositiveAtLeft
    {u₀ : ℝ → ℝ} (h : UniformlyPositive u₀) :
    StrictlyPositiveAtLeft u₀ := by
  rcases h with ⟨δ, hδ, hδle⟩
  exact ⟨δ, hδ, Eventually.of_forall hδle⟩
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem WholeLineCauchyCeilingRegime.of_nonpositive
    {p : CMParams} (hχ : p.χ ≤ 0) :
    WholeLineCauchyCeilingRegime p :=
  Or.inl hχ
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Norm continuity of a BUC trajectory gives the uniform initial trace
required by the Paper 1 Cauchy-solution interface. -/
theorem wholeLineBUCTrajectoryExtend_hasUniformInitialTrace
    {T : ℝ} (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T)
    (u₀ : WholeLineBUC)
    (hinit : U ⟨0, le_rfl, hT⟩ = u₀) :
    HasUniformInitialTrace
      (fun t x => (wholeLineBUCTrajectoryExtend hT U t).1 x) u₀.1 := by
  intro ε hε
  have hcont : ContinuousAt (wholeLineBUCTrajectoryExtend hT U) 0 :=
    (wholeLineBUCTrajectoryExtend_continuous hT U).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  rcases hcont ε hε with ⟨δ, hδ, hclose⟩
  refine ⟨δ, hδ, ?_⟩
  intro t x ht htδ
  have hdist : dist t 0 < δ := by
    simpa [Real.dist_eq, abs_of_nonneg ht] using htδ
  have hclose' := hclose hdist
  have hext0 : wholeLineBUCTrajectoryExtend hT U 0 = U ⟨0, le_rfl, hT⟩ :=
    wholeLineBUCTrajectoryExtend_eq hT U ⟨le_rfl, hT⟩
  rw [hext0, hinit] at hclose'
  exact (WholeLineBUC.pointwise_abs_sub_le_dist
    (wholeLineBUCTrajectoryExtend hT U t) u₀ x).trans_lt hclose'
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyGlobalBUC_zero
    (p : CMParams) (u₀ : WholeLineBUC) :
    wholeLineCauchyGlobalBUC p u₀ 0 = u₀ := by
  have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ)
      (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨le_rfl, (wholeLineCauchyGlobalSegmentTime_pos p u₀).le⟩
  have heq := wholeLineCauchyGlobalBUC_eq_segment p u₀ (t := 0) le_rfl
  have heq' : wholeLineCauchyGlobalBUC p u₀ 0 =
      wholeLineCauchyGlobalSegment p u₀ 0 ⟨0, hzero⟩ := by
    simpa [wholeLineCauchyGlobalIndex, wholeLineCauchyGlobalLocalTime] using heq
  have hinit : wholeLineCauchyGlobalSegment p u₀ 0 ⟨0, hzero⟩ = u₀ := by
    simpa [wholeLineCauchyGlobalSegment, wholeLineCauchyGlobalDatum] using
      (wholeLineCauchyBUCMildFixedPoint_initial
        p (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le u₀
        (wholeLineCauchyGlobalSegmentTime_rate p u₀) hzero)
  exact heq'.trans hinit
theorem wholeLineCauchyGlobal_hasInitialDatum
    (p : CMParams) (u₀ : WholeLineBUC) :
    HasInitialDatum (wholeLineCauchyGlobalU p u₀) u₀.1 := by
  intro x
  exact congrArg (fun w : WholeLineBUC => w.1 x)
    (wholeLineCauchyGlobalBUC_zero p u₀)
theorem wholeLineCauchyGlobal_hasUniformInitialTrace
    (p : CMParams) (u₀ : WholeLineBUC) :
    HasUniformInitialTrace (wholeLineCauchyGlobalU p u₀) u₀.1 := by
  let U := wholeLineCauchyGlobalSegment p u₀ 0
  have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ)
      (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨le_rfl, (wholeLineCauchyGlobalSegmentTime_pos p u₀).le⟩
  have hinit : U ⟨0, hzero⟩ = u₀ := by
    simpa [U, wholeLineCauchyGlobalSegment, wholeLineCauchyGlobalDatum] using
      (wholeLineCauchyBUCMildFixedPoint_initial
        p (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le u₀
        (wholeLineCauchyGlobalSegmentTime_rate p u₀) hzero)
  have htrace := wholeLineBUCTrajectoryExtend_hasUniformInitialTrace
    (wholeLineCauchyGlobalSegmentTime_pos p u₀).le U u₀ hinit
  intro ε hε
  rcases htrace ε hε with ⟨d, hd, hclose⟩
  refine ⟨min d (wholeLineCauchyGlobalStep p u₀),
    lt_min hd (wholeLineCauchyGlobalStep_pos p u₀), ?_⟩
  intro t x ht htd
  have htstep : t < wholeLineCauchyGlobalStep p u₀ :=
    htd.trans_le (min_le_right _ _)
  have heq := wholeLineCauchyGlobalBUC_eq_preferred_on_cell
    p u₀ 0 (t := t) (by
      simpa using (show t ∈ Set.Ico
        (((0 : ℕ) : ℝ) * wholeLineCauchyGlobalStep p u₀)
        ((((0 : ℕ) : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀) from
          ⟨by simpa using ht, by simpa using htstep⟩))
  have hpoint := congrArg (fun w : WholeLineBUC => w.1 x) heq
  rw [show wholeLineCauchyGlobalU p u₀ t x =
      (wholeLineBUCTrajectoryExtend
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le U t).1 x by
    simpa [wholeLineCauchyGlobalU, U] using hpoint]
  exact hclose t x ht (htd.trans_le (min_le_left _ _))
/-- The glued canonical pair is the paper-faithful global nonnegative Cauchy
solution.  This deliberately does not assert strict positivity, so it also
covers the identically-zero initial datum from Proposition 1.1. -/
theorem wholeLineCauchyGlobal_isGlobalNonnegativeCauchySolutionFrom
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x) :
    IsGlobalNonnegativeCauchySolutionFrom p u₀.1
      (wholeLineCauchyGlobalU p u₀) (wholeLineCauchyGlobalV p u₀) := by
  refine ⟨wholeLineCauchyGlobal_isGlobalClassicalSolution p hregime u₀ hu₀,
    wholeLineCauchyGlobal_hasInitialDatum p u₀,
    wholeLineCauchyGlobal_hasUniformInitialTrace p u₀, ?_⟩
  intro t x ht
  exact wholeLineCauchyGlobal_nonnegative p hregime u₀ hu₀ ht x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyExpCeiling_zero (C : ℝ) :
    wholeLineCauchyExpCeiling C 0 = C := by
  simp [wholeLineCauchyExpCeiling]
theorem wholeLineCauchyExpCeiling_one_le
    {C t : ℝ} (hC : 1 ≤ C) :
    1 ≤ wholeLineCauchyExpCeiling C t := by
  unfold wholeLineCauchyExpCeiling
  have hmul : 0 ≤ (C - 1) * Real.exp (-t) :=
    mul_nonneg (sub_nonneg.mpr hC) (Real.exp_nonneg _)
  linarith
theorem wholeLineCauchyExpCeiling_restart (C a s : ℝ) :
    wholeLineCauchyExpCeiling (wholeLineCauchyExpCeiling C a) s =
      wholeLineCauchyExpCeiling C (a + s) := by
  unfold wholeLineCauchyExpCeiling
  rw [Real.exp_neg, Real.exp_neg, Real.exp_neg, Real.exp_add]
  field_simp
  ring
/-- Time continuity passes the moving ceiling to the closed construction
endpoint. -/
theorem wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Icc
    (p : CMParams) (hχ : p.χ ≤ 0)
    {M T C : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    (hC : 1 ≤ C) (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineBUCTrajectoryExtend hT.le
        (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall) t).1 x ≤
          wholeLineCauchyExpCeiling C t := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall
  have hIco := wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Ico
    p hχ hM hT u₀ hsmall hstrip hC hinit
  have hjoint : Continuous (fun q : ℝ × ℝ =>
      (wholeLineBUCTrajectoryExtend hT.le U q.1).1 q.2) := by
    have hmap : Continuous
        (fun q : ℝ × ℝ => (Set.projIcc 0 T hT.le q.1, q.2)) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    exact (wholeLineBUCTrajectory_jointContinuous U).comp hmap
  intro t ht x
  by_cases htT : t < T
  · simpa [U] using hIco t ⟨ht.1, htT⟩ x
  have hteq : t = T := by linarith [ht.2]
  subst t
  let f : ℝ → ℝ := fun s =>
    (wholeLineBUCTrajectoryExtend hT.le U s).1 x -
      wholeLineCauchyExpCeiling C s
  have hfcont : Continuous f := by
    have hucont : Continuous (fun s =>
        (wholeLineBUCTrajectoryExtend hT.le U s).1 x) :=
      hjoint.comp (continuous_id.prodMk continuous_const)
    have hbcont : Continuous (wholeLineCauchyExpCeiling C) := by
      unfold wholeLineCauchyExpCeiling
      fun_prop
    exact hucont.sub hbcont
  have hlim : Tendsto f (𝓝[<] T) (𝓝 (f T)) :=
    hfcont.continuousAt.tendsto.mono_left inf_le_left
  have hleft : ∀ᶠ s in 𝓝[<] T, s < T := self_mem_nhdsWithin
  have hposNhds : ∀ᶠ s in 𝓝 T, 0 < s := Ioi_mem_nhds hT
  have hpos : ∀ᶠ s in 𝓝[<] T, 0 < s :=
    hposNhds.filter_mono inf_le_left
  have hbound : ∀ᶠ s in 𝓝[<] T, f s ∈ Set.Iic 0 := by
    filter_upwards [hleft, hpos] with s hsT hs0
    exact sub_nonpos.mpr (by
      simpa [U] using hIco s ⟨hs0.le, hsT⟩ x)
  have hfT : f T ≤ 0 := Set.mem_Iic.mp
    (isClosed_Iic.mem_of_tendsto hlim hbound)
  have hfinal := sub_nonpos.mp hfT
  simpa [f, U] using hfinal
theorem wholeLineCauchyStepExpCeiling_one_le
    (p : CMParams) (u₀ : WholeLineBUC) {C : ℝ} (hC : 1 ≤ C) (n : ℕ) :
    1 ≤ wholeLineCauchyStepExpCeiling p u₀ C n :=
  wholeLineCauchyExpCeiling_one_le hC
theorem wholeLineCauchyStepExpCeiling_succ
    (p : CMParams) (u₀ : WholeLineBUC) (C : ℝ) (n : ℕ) :
    wholeLineCauchyExpCeiling
        (wholeLineCauchyStepExpCeiling p u₀ C n)
        (wholeLineCauchyGlobalStep p u₀) =
      wholeLineCauchyStepExpCeiling p u₀ C (n + 1) := by
  rw [wholeLineCauchyStepExpCeiling, wholeLineCauchyExpCeiling_restart]
  unfold wholeLineCauchyStepExpCeiling
  congr 1
  norm_num [Nat.cast_add, Nat.cast_one]
  ring
/-- The exponential ceiling is propagated through every recursive restart
datum and every complete canonical segment. -/
theorem wholeLineCauchyGlobalDatum_segment_le_expCeiling
    (p : CMParams) (hχ : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC : 1 ≤ C) (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ n,
      (∀ x, (wholeLineCauchyGlobalDatum p u₀ n).1 x ≤
        wholeLineCauchyStepExpCeiling p u₀ C n) ∧
      (∀ z x, (wholeLineCauchyGlobalSegment p u₀ n z).1 x ≤
        wholeLineCauchyExpCeiling
          (wholeLineCauchyStepExpCeiling p u₀ C n) z.1) := by
  let hregime : WholeLineCauchyCeilingRegime p :=
    WholeLineCauchyCeilingRegime.of_nonpositive hχ
  intro n
  induction n with
  | zero =>
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ 0).1 x ≤
            wholeLineCauchyStepExpCeiling p u₀ C 0 := by
        intro x
        simpa [wholeLineCauchyGlobalDatum, wholeLineCauchyStepExpCeiling,
          wholeLineCauchyExpCeiling_zero] using
          hinit x
      refine ⟨hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ 0).2.1
      have hclosed := wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Icc
        p hχ (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀)
        (wholeLineCauchyGlobalDatum p u₀ 0)
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
        (wholeLineCauchyStepExpCeiling_one_le p u₀ hC 0) hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ 0) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
  | succ n ih =>
      let δ := wholeLineCauchyGlobalStep p u₀
      let zδ : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
        ⟨δ, (wholeLineCauchyGlobalStep_pos p u₀).le,
          by
            dsimp [δ, wholeLineCauchyGlobalStep]
            linarith [wholeLineCauchyGlobalSegmentTime_pos p u₀]⟩
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ (n + 1)).1 x ≤
            wholeLineCauchyStepExpCeiling p u₀ C (n + 1) := by
        intro x
        rw [← wholeLineCauchyStepExpCeiling_succ p u₀ C n]
        simpa [wholeLineCauchyGlobalDatum, wholeLineCauchyGlobalSegment,
          zδ, δ] using ih.2 zδ x
      refine ⟨by simpa [Nat.succ_eq_add_one] using hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ (n + 1)).2.1
      have hclosed := wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Icc
        p hχ (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀)
        (wholeLineCauchyGlobalDatum p u₀ (n + 1))
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
        (wholeLineCauchyStepExpCeiling_one_le p u₀ hC (n + 1)) hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ (n + 1)) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
/-- Quantitative global decay of the canonical solution toward the carrying
capacity ceiling `1`. -/
theorem wholeLineCauchyGlobal_le_expCeiling_of_chi_nonpos
    (p : CMParams) (hχ : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC : 1 ≤ C) (hinit : ∀ x, u₀.1 x ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wholeLineCauchyGlobalU p u₀ t x ≤ wholeLineCauchyExpCeiling C t := by
  let n := wholeLineCauchyGlobalIndex p u₀ t
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let δ := wholeLineCauchyGlobalStep p u₀
  let z : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨q, wholeLineCauchyGlobalLocalTime_nonneg p u₀ ht,
      (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht).le⟩
  have hbound :=
    (wholeLineCauchyGlobalDatum_segment_le_expCeiling
      p hχ u₀ hu₀ C hC hinit n).2 z x
  have heq := congrArg (fun w : WholeLineBUC => w.1 x)
    (wholeLineCauchyGlobalBUC_eq_segment p u₀ ht)
  have heq' : (wholeLineCauchyGlobalBUC p u₀ t).1 x =
      (wholeLineCauchyGlobalSegment p u₀ n z).1 x := by
    simpa [n, q, z] using heq
  have hrestart := wholeLineCauchyExpCeiling_restart C
    ((n : ℝ) * δ) q
  change (wholeLineCauchyGlobalBUC p u₀ t).1 x ≤
    wholeLineCauchyExpCeiling C t
  rw [heq']
  calc
    (wholeLineCauchyGlobalSegment p u₀ n z).1 x
        ≤ wholeLineCauchyExpCeiling
            (wholeLineCauchyStepExpCeiling p u₀ C n) q := hbound
    _ = wholeLineCauchyExpCeiling C (((n : ℝ) * δ) + q) := by
      simpa [wholeLineCauchyStepExpCeiling, δ] using hrestart
    _ = wholeLineCauchyExpCeiling C t := by
      congr 1
      dsimp [q, n, δ, wholeLineCauchyGlobalLocalTime]
      ring
theorem wholeLineCauchyGlobal_uniformLimsupLe_one_of_chi_nonpos
    (p : CMParams) (hχ : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x) :
    UniformLimsupLe (wholeLineCauchyGlobalU p u₀) 1 := by
  let C : ℝ := max 1 ‖u₀‖
  have hC : 1 ≤ C := le_max_left _ _
  have hinit : ∀ x, u₀.1 x ≤ C := by
    intro x
    exact (WholeLineBUC.apply_le_norm u₀ x).trans (le_max_right _ _)
  have hdecay : Tendsto (fun t : ℝ =>
      (C - 1) * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero
  intro ε hε
  have hepsNhds : Set.Iio ε ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hε
  have hsmall : ∀ᶠ t : ℝ in atTop, (C - 1) * Real.exp (-t) < ε :=
    hdecay.eventually hepsNhds
  filter_upwards [hsmall, eventually_ge_atTop (0 : ℝ)] with t htε ht0
  intro x
  have hbound := wholeLineCauchyGlobal_le_expCeiling_of_chi_nonpos
    p hχ u₀ hu₀ C hC hinit ht0 x
  dsimp [wholeLineCauchyExpCeiling] at hbound
  linarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- The two one-sided uniform envelopes at the same constant combine into
uniform convergence to that constant. -/
theorem uniformConvergesToConstant_of_limsupLe_liminfGe
    {u : ℝ → ℝ → ℝ} {a : ℝ}
    (hub : UniformLimsupLe u a) (hlb : UniformLiminfGe u a) :
    UniformConvergesToConstant u a := by
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  rcases eventually_atTop.1 ((hub (ε / 2) hε2).and (hlb (ε / 2) hε2)) with
    ⟨T, hT⟩
  refine ⟨T, fun t x ht => ?_⟩
  have hup := (hT t ht).1 x
  have hlow := (hT t ht).2 x
  rw [abs_lt]
  constructor <;> linarith
theorem wholeLineCauchyExpFloor_zero (c lam : ℝ) :
    wholeLineCauchyExpFloor c lam 0 = c := by
  simp [wholeLineCauchyExpFloor]
theorem wholeLineCauchyExpFloor_le_one
    {c lam : ℝ} (hc : c ≤ 1) (t : ℝ) :
    wholeLineCauchyExpFloor c lam t ≤ 1 := by
  unfold wholeLineCauchyExpFloor
  have hmul : (c - 1) * Real.exp (-(lam * t)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)
  linarith
theorem wholeLineCauchyExpFloor_ge
    {c lam t : ℝ} (hc : c ≤ 1) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    c ≤ wholeLineCauchyExpFloor c lam t := by
  have hexp : Real.exp (-(lam * t)) ≤ 1 := by
    simpa using
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam ht))
  unfold wholeLineCauchyExpFloor
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hexp)]
theorem wholeLineCauchyExpFloor_pos
    {c lam t : ℝ} (hc0 : 0 < c) (hc : c ≤ 1) (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) :
    0 < wholeLineCauchyExpFloor c lam t :=
  lt_of_lt_of_le hc0 (wholeLineCauchyExpFloor_ge hc hlam ht)
theorem wholeLineCauchyExpFloor_restart (c lam a s : ℝ) :
    wholeLineCauchyExpFloor (wholeLineCauchyExpFloor c lam a) lam s =
      wholeLineCauchyExpFloor c lam (a + s) := by
  unfold wholeLineCauchyExpFloor
  rw [show -(lam * (a + s)) = -(lam * a) + -(lam * s) from by ring,
    Real.exp_add]
  ring
theorem wholeLineCauchyExpFloor_tendsto_one
    {c lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t : ℝ => wholeLineCauchyExpFloor c lam t)
      atTop (𝓝 1) := by
  have hmul : Tendsto (fun t : ℝ => lam * t) atTop atTop :=
    Tendsto.const_mul_atTop hlam tendsto_id
  have hneg : Tendsto (fun t : ℝ => -(lam * t)) atTop atBot :=
    tendsto_neg_atBot_iff.mpr hmul
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(lam * t)))
      atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hneg
  have h1 : Tendsto (fun t : ℝ => 1 + (c - 1) * Real.exp (-(lam * t)))
      atTop (𝓝 (1 + (c - 1) * 0)) :=
    tendsto_const_nhds.add (hexp.const_mul (c - 1))
  simpa [wholeLineCauchyExpFloor] using h1
theorem wholeLineCauchyExpFloor_eventually_ge
    {c lam : ℝ} (hlam : 0 < lam) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, 1 - ε ≤ wholeLineCauchyExpFloor c lam t := by
  have hmem : ∀ᶠ t in atTop,
      wholeLineCauchyExpFloor c lam t ∈ Set.Ioi (1 - ε) :=
    (wholeLineCauchyExpFloor_tendsto_one hlam).eventually_mem
      (Ioi_mem_nhds (by linarith))
  exact hmem.mono fun t ht => le_of_lt ht
theorem Proposition_1_2_negative_branch_of_floor
    (p : CMParams) (hχ : p.χ ≤ 0)
    (u₀ : ℝ → ℝ) (hu₀ : PaperNonnegativeInitialDatum u₀)
    (hfloor : UniformLiminfGe
      (wholeLineCauchyGlobalU p (wholeLineBUCOfPaperCUnifBdd u₀ hu₀.1)) 1)
    (hstrict : ∀ t x : ℝ, 0 < t →
      0 < wholeLineCauchyGlobalU p (wholeLineBUCOfPaperCUnifBdd u₀ hu₀.1) t x) :
    ∃ u v : ℝ → ℝ → ℝ,
      IsGlobalCauchySolutionFrom p u₀ u v ∧
      UniformConvergesToConstant u 1 := by
  let w : WholeLineBUC := wholeLineBUCOfPaperCUnifBdd u₀ hu₀.1
  have hw0 : ∀ x, 0 ≤ w.1 x := by
    intro x
    exact hu₀.2 x
  let hregime : WholeLineCauchyCeilingRegime p :=
    WholeLineCauchyCeilingRegime.of_nonpositive hχ
  have hnonneg :
      IsGlobalNonnegativeCauchySolutionFrom p u₀
        (wholeLineCauchyGlobalU p w) (wholeLineCauchyGlobalV p w) := by
    exact wholeLineCauchyGlobal_isGlobalNonnegativeCauchySolutionFrom
              p hregime w hw0
  have hlimsup : UniformLimsupLe (wholeLineCauchyGlobalU p w) 1 :=
    wholeLineCauchyGlobal_uniformLimsupLe_one_of_chi_nonpos p hχ w hw0
  refine ⟨wholeLineCauchyGlobalU p w, wholeLineCauchyGlobalV p w, ?_, ?_⟩
  · exact ⟨hnonneg.1, hnonneg.2.1, hnonneg.2.2.1, hstrict⟩
  · exact uniformConvergesToConstant_of_limsupLe_liminfGe hlimsup hfloor
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyChiPosCeiling_zero (p : CMParams) (C : ℝ) :
    wholeLineCauchyChiPosCeiling p C 0 = C := by
  simp [wholeLineCauchyChiPosCeiling]
theorem wholeLineCauchyChiPosCeiling_MChi_le
    {p : CMParams} {C : ℝ} (hC : MChi p ≤ C) (t : ℝ) :
    MChi p ≤ wholeLineCauchyChiPosCeiling p C t := by
  unfold wholeLineCauchyChiPosCeiling
  have hmul : 0 ≤ (C - MChi p) * Real.exp (-p.α * t) :=
    mul_nonneg (sub_nonneg.mpr hC) (Real.exp_nonneg _)
  linarith
theorem wholeLineCauchyChiPosCeiling_le
    {p : CMParams} {C t : ℝ} (hC : MChi p ≤ C) (ht : 0 ≤ t) :
    wholeLineCauchyChiPosCeiling p C t ≤ C := by
  have hexp : Real.exp (-p.α * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [p.hα]
  unfold wholeLineCauchyChiPosCeiling
  nlinarith [sub_nonneg.mpr hC, Real.exp_pos (-p.α * t)]
theorem wholeLineCauchyChiPosCeiling_restart (p : CMParams) (C a s : ℝ) :
    wholeLineCauchyChiPosCeiling p (wholeLineCauchyChiPosCeiling p C a) s =
      wholeLineCauchyChiPosCeiling p C (a + s) := by
  simp only [wholeLineCauchyChiPosCeiling]
  have hexp : Real.exp (-p.α * a) * Real.exp (-p.α * s) = Real.exp (-p.α * (a + s)) := by
    rw [← Real.exp_add]; ring_nf
  have : (C - MChi p) * Real.exp (-p.α * a) * Real.exp (-p.α * s) =
         (C - MChi p) * Real.exp (-p.α * (a + s)) := by
    rw [mul_assoc, hexp]
  linarith
/-- Time continuity passes the chiPos ceiling to the closed construction
endpoint.  Mirrors `wholeLineCauchyBUCMildFixedPoint_exp_ceiling_Icc`. -/
theorem wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Icc
    (p : CMParams) (hχ_pos : 0 < p.χ) (hχ_lt : p.χ < 1)
    (halpha : p.α = p.m + p.γ - 1)
    {M T C : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    (hC : MChi p ≤ C) (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineBUCTrajectoryExtend hT.le
        (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall) t).1 x ≤
          wholeLineCauchyChiPosCeiling p C t := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall
  have hIco := wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Ico
    p hχ_pos hχ_lt halpha hM hT u₀ hsmall hstrip hC hinit
  have hjoint : Continuous (fun q : ℝ × ℝ =>
      (wholeLineBUCTrajectoryExtend hT.le U q.1).1 q.2) := by
    have hmap : Continuous
        (fun q : ℝ × ℝ => (Set.projIcc 0 T hT.le q.1, q.2)) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    exact (wholeLineBUCTrajectory_jointContinuous U).comp hmap
  intro t ht x
  by_cases htT : t < T
  · simpa [U] using hIco t ⟨ht.1, htT⟩ x
  have hteq : t = T := by linarith [ht.2]
  subst t
  let f : ℝ → ℝ := fun s =>
    (wholeLineBUCTrajectoryExtend hT.le U s).1 x -
      wholeLineCauchyChiPosCeiling p C s
  have hfcont : Continuous f := by
    have hucont : Continuous (fun s =>
        (wholeLineBUCTrajectoryExtend hT.le U s).1 x) :=
      hjoint.comp (continuous_id.prodMk continuous_const)
    have hbcont : Continuous (wholeLineCauchyChiPosCeiling p C) := by
      change Continuous fun t =>
        MChi p + (C - MChi p) * Real.exp (-p.α * t)
      fun_prop
    exact hucont.sub hbcont
  have hlim : Tendsto f (𝓝[<] T) (𝓝 (f T)) :=
    hfcont.continuousAt.tendsto.mono_left inf_le_left
  have hleft : ∀ᶠ s in 𝓝[<] T, s < T := self_mem_nhdsWithin
  have hposNhds : ∀ᶠ s in 𝓝 T, 0 < s := Ioi_mem_nhds hT
  have hpos : ∀ᶠ s in 𝓝[<] T, 0 < s :=
    hposNhds.filter_mono inf_le_left
  have hbound : ∀ᶠ s in 𝓝[<] T, f s ∈ Set.Iic 0 := by
    filter_upwards [hleft, hpos] with s hsT hs0
    exact sub_nonpos.mpr (by
      simpa [U] using hIco s ⟨hs0.le, hsT⟩ x)
  have hfT : f T ≤ 0 := Set.mem_Iic.mp
    (isClosed_Iic.mem_of_tendsto hlim hbound)
  have hfinal := sub_nonpos.mp hfT
  simpa [f, U] using hfinal
theorem wholeLineCauchyStepChiPosCeiling_MChi_le
    (p : CMParams) (u₀ : WholeLineBUC) {C : ℝ} (hC : MChi p ≤ C) (n : ℕ) :
    MChi p ≤ wholeLineCauchyStepChiPosCeiling p u₀ C n :=
  wholeLineCauchyChiPosCeiling_MChi_le hC _
theorem wholeLineCauchyStepChiPosCeiling_succ
    (p : CMParams) (u₀ : WholeLineBUC) (C : ℝ) (n : ℕ) :
    wholeLineCauchyChiPosCeiling p
        (wholeLineCauchyStepChiPosCeiling p u₀ C n)
        (wholeLineCauchyGlobalStep p u₀) =
      wholeLineCauchyStepChiPosCeiling p u₀ C (n + 1) := by
  rw [wholeLineCauchyStepChiPosCeiling, wholeLineCauchyChiPosCeiling_restart]
  unfold wholeLineCauchyStepChiPosCeiling
  congr 1
  push_cast [Nat.cast_add, Nat.cast_one]
  ring
/-- The chiPos ceiling is propagated through every recursive restart datum and
every complete canonical segment.
Mirrors `wholeLineCauchyGlobalDatum_segment_le_expCeiling`. -/
theorem wholeLineCauchyGlobalDatum_segment_le_chiPosCeiling
    (p : CMParams) (hχ_pos : 0 < p.χ) (hχ_lt : p.χ < 1)
    (halpha : p.α = p.m + p.γ - 1)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC : MChi p ≤ C) (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ n,
      (∀ x, (wholeLineCauchyGlobalDatum p u₀ n).1 x ≤
        wholeLineCauchyStepChiPosCeiling p u₀ C n) ∧
      (∀ z x, (wholeLineCauchyGlobalSegment p u₀ n z).1 x ≤
        wholeLineCauchyChiPosCeiling p
          (wholeLineCauchyStepChiPosCeiling p u₀ C n) z.1) := by
  intro n
  induction n with
  | zero =>
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ 0).1 x ≤
            wholeLineCauchyStepChiPosCeiling p u₀ C 0 := by
        intro x
        simpa [wholeLineCauchyGlobalDatum, wholeLineCauchyStepChiPosCeiling,
          wholeLineCauchyChiPosCeiling_zero] using
          hinit x
      refine ⟨hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ 0).2.1
      have hclosed := wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Icc
        p hχ_pos hχ_lt halpha
        (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀)
        (wholeLineCauchyGlobalDatum p u₀ 0)
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
        (wholeLineCauchyStepChiPosCeiling_MChi_le p u₀ hC 0) hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ 0) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
  | succ n ih =>
      let δ := wholeLineCauchyGlobalStep p u₀
      let zδ : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
        ⟨δ, (wholeLineCauchyGlobalStep_pos p u₀).le,
          by
            dsimp [δ, wholeLineCauchyGlobalStep]
            linarith [wholeLineCauchyGlobalSegmentTime_pos p u₀]⟩
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ (n + 1)).1 x ≤
            wholeLineCauchyStepChiPosCeiling p u₀ C (n + 1) := by
        intro x
        rw [← wholeLineCauchyStepChiPosCeiling_succ p u₀ C n]
        simpa [wholeLineCauchyGlobalDatum, wholeLineCauchyGlobalSegment,
          zδ, δ] using ih.2 zδ x
      refine ⟨by simpa [Nat.succ_eq_add_one] using hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ (n + 1)).2.1
      have hclosed := wholeLineCauchyBUCMildFixedPoint_chiPosCeiling_Icc
        p hχ_pos hχ_lt halpha
        (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀)
        (wholeLineCauchyGlobalDatum p u₀ (n + 1))
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
        (wholeLineCauchyStepChiPosCeiling_MChi_le p u₀ hC (n + 1)) hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ (n + 1)) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
/-- Quantitative global decay of the canonical solution toward the chiPos
ceiling MChi.  Mirrors `wholeLineCauchyGlobal_le_expCeiling_of_chi_nonpos`. -/
theorem wholeLineCauchyGlobal_le_chiPosCeiling_of_chi_pos
    (p : CMParams) (hχ_pos : 0 < p.χ) (hχ_lt : p.χ < 1)
    (halpha : p.α = p.m + p.γ - 1)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC : MChi p ≤ C) (hinit : ∀ x, u₀.1 x ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wholeLineCauchyGlobalU p u₀ t x ≤ wholeLineCauchyChiPosCeiling p C t := by
  let n := wholeLineCauchyGlobalIndex p u₀ t
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let δ := wholeLineCauchyGlobalStep p u₀
  let z : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨q, wholeLineCauchyGlobalLocalTime_nonneg p u₀ ht,
      (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht).le⟩
  have hbound :=
    (wholeLineCauchyGlobalDatum_segment_le_chiPosCeiling
      p hχ_pos hχ_lt halpha hregime u₀ hu₀ C hC hinit n).2 z x
  have heq := congrArg (fun w : WholeLineBUC => w.1 x)
    (wholeLineCauchyGlobalBUC_eq_segment p u₀ ht)
  have heq' : (wholeLineCauchyGlobalBUC p u₀ t).1 x =
      (wholeLineCauchyGlobalSegment p u₀ n z).1 x := by
    simpa [n, q, z] using heq
  have hrestart := wholeLineCauchyChiPosCeiling_restart p C
    ((n : ℝ) * δ) q
  change (wholeLineCauchyGlobalBUC p u₀ t).1 x ≤
    wholeLineCauchyChiPosCeiling p C t
  rw [heq']
  calc
    (wholeLineCauchyGlobalSegment p u₀ n z).1 x
        ≤ wholeLineCauchyChiPosCeiling p
            (wholeLineCauchyStepChiPosCeiling p u₀ C n) q := hbound
    _ = wholeLineCauchyChiPosCeiling p C (((n : ℝ) * δ) + q) := by
      simpa [wholeLineCauchyStepChiPosCeiling, δ] using hrestart
    _ = wholeLineCauchyChiPosCeiling p C t := by
      congr 1
      dsimp [q, n, δ, wholeLineCauchyGlobalLocalTime]
      ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The canonical global solution is bounded by the larger of `MChi p` and
the norm of its initial datum when `0 < p.χ < 1`. -/
theorem wholeLineCauchyGlobal_le_max_of_chi_pos
    (p : CMParams) (hχ_pos : 0 < p.χ) (hχ_lt : p.χ < 1)
    (halpha : p.α = p.m + p.γ - 1)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wholeLineCauchyGlobalU p u₀ t x ≤ max (MChi p) ‖u₀‖ := by
  let C : ℝ := max (MChi p) ‖u₀‖
  have hC : MChi p ≤ C := by
    dsimp [C]
    exact le_max_left _ _
  have hinit : ∀ y, u₀.1 y ≤ C := by
    intro y
    exact (WholeLineBUC.apply_le_norm u₀ y).trans (le_max_right _ _)
  exact
    (wholeLineCauchyGlobal_le_chiPosCeiling_of_chi_pos
      p hχ_pos hχ_lt halpha hregime u₀ hu₀ C hC hinit ht x).trans
      (wholeLineCauchyChiPosCeiling_le hC ht)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Time continuity passes the moving floor to the closed construction
endpoint. -/
theorem wholeLineCauchyBUCMildFixedPoint_exp_floor_Icc
    (p : CMParams) (hχ : p.χ ≤ 0)
    {M T C lam : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    (hlam : 0 < lam) (hlamC : lam ≤ C) (hC1 : C ≤ 1)
    (hα : 1 ≤ p.α) (hinit : ∀ x, C ≤ u₀.1 x) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      wholeLineCauchyExpFloor C lam t ≤
        (wholeLineBUCTrajectoryExtend hT.le
          (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall) t).1 x := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall
  have hIco := wholeLineCauchyBUCMildFixedPoint_exp_floor_Ico
    p hχ hM hT u₀ hsmall hstrip hlam hlamC hC1 hα hinit
  have hjoint : Continuous (fun q : ℝ × ℝ =>
      (wholeLineBUCTrajectoryExtend hT.le U q.1).1 q.2) := by
    have hmap : Continuous
        (fun q : ℝ × ℝ => (Set.projIcc 0 T hT.le q.1, q.2)) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    exact (wholeLineBUCTrajectory_jointContinuous U).comp hmap
  intro t ht x
  by_cases htT : t < T
  · simpa [U] using hIco t ⟨ht.1, htT⟩ x
  have hteq : t = T := by linarith [ht.2]
  subst t
  let f : ℝ → ℝ := fun s =>
    wholeLineCauchyExpFloor C lam s -
      (wholeLineBUCTrajectoryExtend hT.le U s).1 x
  have hfcont : Continuous f := by
    have hucont : Continuous (fun s =>
        (wholeLineBUCTrajectoryExtend hT.le U s).1 x) :=
      hjoint.comp (continuous_id.prodMk continuous_const)
    have hbcont : Continuous (wholeLineCauchyExpFloor C lam) := by
      unfold wholeLineCauchyExpFloor
      fun_prop
    exact hbcont.sub hucont
  have hlim : Tendsto f (𝓝[<] T) (𝓝 (f T)) :=
    hfcont.continuousAt.tendsto.mono_left inf_le_left
  have hleft : ∀ᶠ s in 𝓝[<] T, s < T := self_mem_nhdsWithin
  have hposNhds : ∀ᶠ s in 𝓝 T, 0 < s := Ioi_mem_nhds hT
  have hpos : ∀ᶠ s in 𝓝[<] T, 0 < s :=
    hposNhds.filter_mono inf_le_left
  have hbound : ∀ᶠ s in 𝓝[<] T, f s ∈ Set.Iic 0 := by
    filter_upwards [hleft, hpos] with s hsT hs0
    exact sub_nonpos.mpr (by
      simpa [U] using hIco s ⟨hs0.le, hsT⟩ x)
  have hfT : f T ≤ 0 := Set.mem_Iic.mp
    (isClosed_Iic.mem_of_tendsto hlim hbound)
  have hfinal := sub_nonpos.mp hfT
  simpa [f, U] using hfinal
theorem wholeLineCauchyStepExpFloor_le_one
    (p : CMParams) (u₀ : WholeLineBUC) {C lam : ℝ}
    (hC : C ≤ 1) (n : ℕ) :
    wholeLineCauchyStepExpFloor p u₀ C lam n ≤ 1 :=
  wholeLineCauchyExpFloor_le_one hC _
theorem wholeLineCauchyStepExpFloor_ge
    (p : CMParams) (u₀ : WholeLineBUC) {C lam : ℝ}
    (hC : C ≤ 1) (hlam : 0 ≤ lam) (n : ℕ) :
    C ≤ wholeLineCauchyStepExpFloor p u₀ C lam n := by
  apply wholeLineCauchyExpFloor_ge hC hlam
  exact mul_nonneg (Nat.cast_nonneg n)
    (wholeLineCauchyGlobalStep_pos p u₀).le
theorem wholeLineCauchyStepExpFloor_rate_le
    (p : CMParams) (u₀ : WholeLineBUC) {C lam : ℝ}
    (hlamC : lam ≤ C) (hC : C ≤ 1) (hlam : 0 ≤ lam) (n : ℕ) :
    lam ≤ wholeLineCauchyStepExpFloor p u₀ C lam n :=
  hlamC.trans (wholeLineCauchyStepExpFloor_ge p u₀ hC hlam n)
theorem wholeLineCauchyStepExpFloor_succ
    (p : CMParams) (u₀ : WholeLineBUC) (C lam : ℝ) (n : ℕ) :
    wholeLineCauchyExpFloor
        (wholeLineCauchyStepExpFloor p u₀ C lam n) lam
        (wholeLineCauchyGlobalStep p u₀) =
      wholeLineCauchyStepExpFloor p u₀ C lam (n + 1) := by
  rw [wholeLineCauchyStepExpFloor, wholeLineCauchyExpFloor_restart]
  unfold wholeLineCauchyStepExpFloor
  congr 1
  norm_num [Nat.cast_add, Nat.cast_one]
  ring
/-- The exponential floor propagates through every recursive restart datum
and every complete canonical segment. -/
theorem wholeLineCauchyGlobalDatum_segment_ge_expFloor
    (p : CMParams) (hχ : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C lam : ℝ) (hlam : 0 < lam) (hlamC : lam ≤ C)
    (hC1 : C ≤ 1) (hα : 1 ≤ p.α) (hinit : ∀ x, C ≤ u₀.1 x) :
    ∀ n,
      (∀ x, wholeLineCauchyStepExpFloor p u₀ C lam n ≤
        (wholeLineCauchyGlobalDatum p u₀ n).1 x) ∧
      (∀ z x, wholeLineCauchyExpFloor
          (wholeLineCauchyStepExpFloor p u₀ C lam n) lam z.1 ≤
        (wholeLineCauchyGlobalSegment p u₀ n z).1 x) := by
  let hregime : WholeLineCauchyCeilingRegime p :=
    WholeLineCauchyCeilingRegime.of_nonpositive hχ
  intro n
  induction n with
  | zero =>
      have hdatum : ∀ x,
          wholeLineCauchyStepExpFloor p u₀ C lam 0 ≤
            (wholeLineCauchyGlobalDatum p u₀ 0).1 x := by
        intro x
        simpa [wholeLineCauchyGlobalDatum, wholeLineCauchyStepExpFloor,
          wholeLineCauchyExpFloor_zero] using hinit x
      refine ⟨hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ 0).2.1
      have hclosed := wholeLineCauchyBUCMildFixedPoint_exp_floor_Icc
        p hχ (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀)
        (wholeLineCauchyGlobalDatum p u₀ 0)
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
        hlam
        (wholeLineCauchyStepExpFloor_rate_le p u₀ hlamC hC1 hlam.le 0)
        (wholeLineCauchyStepExpFloor_le_one p u₀ hC1 0)
        hα hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ 0) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
  | succ n ih =>
      let δ := wholeLineCauchyGlobalStep p u₀
      let zδ : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
        ⟨δ, (wholeLineCauchyGlobalStep_pos p u₀).le,
          by
            dsimp [δ, wholeLineCauchyGlobalStep]
            linarith [wholeLineCauchyGlobalSegmentTime_pos p u₀]⟩
      have hdatum : ∀ x,
          wholeLineCauchyStepExpFloor p u₀ C lam (n + 1) ≤
            (wholeLineCauchyGlobalDatum p u₀ (n + 1)).1 x := by
        intro x
        rw [← wholeLineCauchyStepExpFloor_succ p u₀ C lam n]
        simpa [wholeLineCauchyGlobalDatum, wholeLineCauchyGlobalSegment,
          zδ, δ] using ih.2 zδ x
      refine ⟨by simpa [Nat.succ_eq_add_one] using hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ (n + 1)).2.1
      have hclosed := wholeLineCauchyBUCMildFixedPoint_exp_floor_Icc
        p hχ (wholeLineCauchyGlobalClamp_pos p u₀).le
        (wholeLineCauchyGlobalSegmentTime_pos p u₀)
        (wholeLineCauchyGlobalDatum p u₀ (n + 1))
        (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
        hlam
        (wholeLineCauchyStepExpFloor_rate_le
          p u₀ hlamC hC1 hlam.le (n + 1))
        (wholeLineCauchyStepExpFloor_le_one p u₀ hC1 (n + 1))
        hα hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ (n + 1)) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
/-- Quantitative global rise of a uniformly positive canonical solution
toward the carrying-capacity floor `1`. -/
theorem wholeLineCauchyGlobal_ge_expFloor_of_chi_nonpos
    (p : CMParams) (hχ : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) (hinit : ∀ x, c ≤ u₀.1 x)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wholeLineCauchyExpFloor c c t ≤ wholeLineCauchyGlobalU p u₀ t x := by
  let n := wholeLineCauchyGlobalIndex p u₀ t
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let δ := wholeLineCauchyGlobalStep p u₀
  let z : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨q, wholeLineCauchyGlobalLocalTime_nonneg p u₀ ht,
      (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht).le⟩
  have hbound :=
    (wholeLineCauchyGlobalDatum_segment_ge_expFloor
      p hχ u₀ hu₀ c c hc0 le_rfl hc1 p.hα hinit n).2 z x
  have heq := congrArg (fun w : WholeLineBUC => w.1 x)
    (wholeLineCauchyGlobalBUC_eq_segment p u₀ ht)
  have heq' : (wholeLineCauchyGlobalBUC p u₀ t).1 x =
      (wholeLineCauchyGlobalSegment p u₀ n z).1 x := by
    simpa [n, q, z] using heq
  have hrestart := wholeLineCauchyExpFloor_restart c c
    ((n : ℝ) * δ) q
  change wholeLineCauchyExpFloor c c t ≤
    (wholeLineCauchyGlobalBUC p u₀ t).1 x
  rw [heq']
  calc
    wholeLineCauchyExpFloor c c t =
        wholeLineCauchyExpFloor c c (((n : ℝ) * δ) + q) := by
      congr 1
      dsimp [q, n, δ, wholeLineCauchyGlobalLocalTime]
      ring
    _ = wholeLineCauchyExpFloor
          (wholeLineCauchyStepExpFloor p u₀ c c n) c q := by
      simpa [wholeLineCauchyStepExpFloor, δ] using hrestart.symm
    _ ≤ (wholeLineCauchyGlobalSegment p u₀ n z).1 x := hbound
theorem wholeLineCauchyGlobal_uniformLiminfGe_one_of_chi_nonpos
    (p : CMParams) (hχ : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hinit : ∀ x, c ≤ u₀.1 x) :
    UniformLiminfGe (wholeLineCauchyGlobalU p u₀) 1 := by
  intro ε hε
  have hfloor := wholeLineCauchyExpFloor_eventually_ge
    (c := c) (lam := c) hc0 ε hε
  filter_upwards [hfloor, eventually_ge_atTop (0 : ℝ)] with t htFloor ht0
  intro x
  exact htFloor.trans (wholeLineCauchyGlobal_ge_expFloor_of_chi_nonpos
    p hχ u₀ hu₀ c hc0 hc1 hinit ht0 x)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
noncomputable section
namespace Chemotaxis.Paper1
theorem Proposition_1_2_negative_branch
    (p : CMParams) (hχ : p.χ ≤ 0)
    (u₀ : ℝ → ℝ) (hu₀ : PaperNonnegativeInitialDatum u₀)
    (hpos : UniformlyPositive u₀) :
    ∃ u v : ℝ → ℝ → ℝ,
      IsGlobalCauchySolutionFrom p u₀ u v ∧
      UniformConvergesToConstant u 1 := by
  rcases hpos with ⟨δ, hδ, hδle⟩
  have hw0 : ∀ x, 0 ≤ (wholeLineBUCOfPaperCUnifBdd u₀ hu₀.1).1 x := by
    intro x
    exact hu₀.2 x
  have hc0 : 0 < min δ 1 := lt_min hδ one_pos
  have hc1 : min δ 1 ≤ 1 := min_le_right _ _
  have hinit : ∀ x, min δ 1 ≤ (wholeLineBUCOfPaperCUnifBdd u₀ hu₀.1).1 x := by
    intro x
    have hx : min δ 1 ≤ u₀ x := (min_le_left δ 1).trans (hδle x)
    exact hx
  have hfloor :
      UniformLiminfGe
        (wholeLineCauchyGlobalU p (wholeLineBUCOfPaperCUnifBdd u₀ hu₀.1)) 1 :=
    wholeLineCauchyGlobal_uniformLiminfGe_one_of_chi_nonpos
      p hχ (wholeLineBUCOfPaperCUnifBdd u₀ hu₀.1) hw0 (min δ 1) hc0 hc1 hinit
  have hstrict : ∀ t x : ℝ, 0 < t →
      0 < wholeLineCauchyGlobalU p (wholeLineBUCOfPaperCUnifBdd u₀ hu₀.1) t x := by
    intro t x ht
    have hge := wholeLineCauchyGlobal_ge_expFloor_of_chi_nonpos
      p hχ (wholeLineBUCOfPaperCUnifBdd u₀ hu₀.1) hw0 (min δ 1) hc0 hc1 hinit
      ht.le x
    have hbpos : 0 < wholeLineCauchyExpFloor (min δ 1) (min δ 1) t :=
      wholeLineCauchyExpFloor_pos hc0 hc1 hc0.le ht.le
    linarith
  exact Proposition_1_2_negative_branch_of_floor p hχ u₀ hu₀ hfloor hstrict
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Real
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyChiPosSupercriticalRate_pos
    {p : CMParams} (hsuper : p.m + p.γ - 1 < p.α) :
    0 < wholeLineCauchyChiPosSupercriticalRate p := by
  unfold wholeLineCauchyChiPosSupercriticalRate
  linarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
noncomputable section
namespace Chemotaxis.Paper1
/-- Proposition 1.2 reduces to its positive-sensitivity branch: the negative
branch is discharged by the holds `Proposition_1_2_negative_branch`. -/
theorem Proposition_1_2.of_positive_branch
    (hpos : Proposition12PositiveBranch) :
    Proposition_1_2 :=
  ⟨fun p hχ u₀ hu₀ hu₀_pos =>
      Proposition_1_2_negative_branch p hχ u₀ hu₀ hu₀_pos,
    hpos⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Exact paper-facing wrapper: the canonical pair fills the strict positive
conjunct of `IsGlobalCauchySolutionFrom` from nonnegativity plus
`StrictlyPositiveAtLeft`, with no whole-line uniform floor assumption. -/
theorem wholeLineCauchyGlobal_isGlobalCauchySolutionFrom_of_posAtBot
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1) :
    IsGlobalCauchySolutionFrom p u₀.1
      (wholeLineCauchyGlobalU p u₀) (wholeLineCauchyGlobalV p u₀) := by
  refine ⟨wholeLineCauchyGlobal_isGlobalClassicalSolution
      p hregime u₀ hu₀,
    wholeLineCauchyGlobal_hasInitialDatum p u₀,
    wholeLineCauchyGlobal_hasUniformInitialTrace p u₀, ?_⟩
  intro t x ht
  exact wholeLineCauchyGlobal_pos_of_posAtBot
    p hregime u₀ hu₀ hleft ht x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
/-- Scalar absorption: multiplying a straddling power gap by `X^s` is dominated
by the gap at the raised exponent.  This is the core `m > 1` inequality. -/
theorem rpow_mul_gap_le_gap_add
    {L U s a : ℝ}
    (hL : 0 < L) (hL1 : L ≤ 1) (h1U : 1 ≤ U)
    (hs : 0 ≤ s) (ha : 0 ≤ a) :
    U ^ s * (U ^ a - L ^ a) ≤ U ^ (a + s) - L ^ (a + s) := by
  have _ := ha
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one h1U
  have hUadd : U ^ (a + s) = U ^ a * U ^ s := by
    rw [Real.rpow_add hU]
  have hLadd : L ^ (a + s) = L ^ a * L ^ s := by
    rw [Real.rpow_add hL]
  have hLsUs : L ^ s ≤ U ^ s :=
    Real.rpow_le_rpow hL.le (hL1.trans h1U) hs
  have hLa : 0 ≤ L ^ a := Real.rpow_nonneg hL.le _
  have hkey : 0 ≤ L ^ a * (U ^ s - L ^ s) :=
    mul_nonneg hLa (sub_nonneg.mpr hLsUs)
  rw [hUadd, hLadd]
  nlinarith
end
end Chemotaxis.Paper3
end

section
open Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Floor-side absorption: the small-endpoint prefactor is dominated by the
large-endpoint one, then absorbed into the raised-exponent gap. -/
theorem chiPos_floor_prefactor_gap_le
    {L U s a : ℝ}
    (hL : 0 < L) (hL1 : L ≤ 1) (h1U : 1 ≤ U)
    (hs : 0 ≤ s) (ha : 0 ≤ a) :
    L ^ s * (U ^ a - L ^ a) ≤ U ^ (a + s) - L ^ (a + s) := by
  have hLU : L ≤ U := hL1.trans h1U
  have hgap : 0 ≤ U ^ a - L ^ a :=
    sub_nonneg.mpr (Real.rpow_le_rpow hL.le hLU ha)
  have hpre : L ^ s ≤ U ^ s := Real.rpow_le_rpow hL.le hLU hs
  calc
    L ^ s * (U ^ a - L ^ a) ≤ U ^ s * (U ^ a - L ^ a) :=
      mul_le_mul_of_nonneg_right hpre hgap
    _ ≤ U ^ (a + s) - L ^ (a + s) :=
      Chemotaxis.Paper3.rpow_mul_gap_le_gap_add hL hL1 h1U hs ha
/-- One full alternating step of the χ>0 rectangle squeeze contracts the
`α`-power gap by the factor `2χ`, up to twice the step defect.  `ℓ'`/`M'` are
the new floor/ceiling produced from the pair `(ℓ, M)`; the two hypotheses are
the barrier-target inequalities delivered by the floor and ceiling barriers. -/
theorem chiPos_squeeze_gap_step
    {m γ α χ ℓ ℓ' M M' δ : ℝ}
    (hm : 1 ≤ m) (hγ : 1 ≤ γ) (halpha : α = m + γ - 1)
    (hχ : 0 ≤ χ)
    (hℓ : 0 < ℓ) (hℓℓ' : ℓ ≤ ℓ') (hℓ'1 : ℓ' ≤ 1)
    (h1M' : 1 ≤ M') (hM'M : M' ≤ M)
    (hfloor : 1 - ℓ' ^ α ≤ χ * (ℓ' ^ (m - 1) * (M ^ γ - ℓ' ^ γ)) + δ)
    (hceil : M' ^ α - 1 ≤ χ * (M' ^ (m - 1) * (M' ^ γ - ℓ' ^ γ)) + δ) :
    M' ^ α - ℓ' ^ α ≤ 2 * χ * (M ^ α - ℓ ^ α) + 2 * δ := by
  have hℓ' : 0 < ℓ' := hℓ.trans_le hℓℓ'
  have h1M : (1 : ℝ) ≤ M := h1M'.trans hM'M
  have hs : (0 : ℝ) ≤ m - 1 := by linarith
  have ha : (0 : ℝ) ≤ γ := by linarith
  have hexp : γ + (m - 1) = α := by rw [halpha]; ring
  -- floor-side absorption against the OLD ceiling M
  have hbound1 : ℓ' ^ (m - 1) * (M ^ γ - ℓ' ^ γ) ≤ M ^ α - ℓ' ^ α := by
    have := chiPos_floor_prefactor_gap_le hℓ' hℓ'1 h1M hs ha
    rwa [hexp] at this
  -- ceiling-side absorption at the NEW ceiling M', then monotone in M' ≤ M
  have hbound2 : M' ^ (m - 1) * (M' ^ γ - ℓ' ^ γ) ≤ M ^ α - ℓ' ^ α := by
    have habs := Chemotaxis.Paper3.rpow_mul_gap_le_gap_add hℓ' hℓ'1 h1M' hs ha
    rw [hexp] at habs
    have hmono : M' ^ α ≤ M ^ α :=
      Real.rpow_le_rpow (by linarith) hM'M (by rw [halpha]; linarith)
    linarith
  -- old floor dominates through monotonicity
  have hfloorMono : ℓ ^ α ≤ ℓ' ^ α :=
    Real.rpow_le_rpow hℓ.le hℓℓ' (by rw [halpha]; linarith)
  have hgapMono : M ^ α - ℓ' ^ α ≤ M ^ α - ℓ ^ α := by linarith
  have hχb1 : χ * (ℓ' ^ (m - 1) * (M ^ γ - ℓ' ^ γ)) ≤
      χ * (M ^ α - ℓ ^ α) :=
    mul_le_mul_of_nonneg_left (hbound1.trans hgapMono) hχ
  have hχb2 : χ * (M' ^ (m - 1) * (M' ^ γ - ℓ' ^ γ)) ≤
      χ * (M ^ α - ℓ ^ α) :=
    mul_le_mul_of_nonneg_left (hbound2.trans hgapMono) hχ
  nlinarith [hfloor, hceil, hχb1, hχb2]
/-- Widening the exponent of a straddling gap only increases it. -/
theorem rpow_gap_mono_exponent
    {ℓ M β α : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (h1M : 1 ≤ M) (hβα : β ≤ α) :
    M ^ β - ℓ ^ β ≤ M ^ α - ℓ ^ α := by
  have hMpow : M ^ β ≤ M ^ α := Real.rpow_le_rpow_of_exponent_le h1M hβα
  have hℓpow : ℓ ^ α ≤ ℓ ^ β := Real.rpow_le_rpow_of_exponent_ge hℓ hℓ1 hβα
  linarith
/-- Supercritical form of the squeeze step: the critical equality
`α = m + γ - 1` can be relaxed to the paper's inequality `m + γ - 1 ≤ α`,
because widening the exponent only enlarges the straddling gap. -/
theorem chiPos_squeeze_gap_step_of_le
    {m γ α χ ℓ ℓ' M M' δ : ℝ}
    (hm : 1 ≤ m) (hγ : 1 ≤ γ) (hle : m + γ - 1 ≤ α)
    (hχ : 0 ≤ χ)
    (hℓ : 0 < ℓ) (hℓℓ' : ℓ ≤ ℓ') (hℓ'1 : ℓ' ≤ 1)
    (h1M' : 1 ≤ M') (hM'M : M' ≤ M)
    (hfloor : 1 - ℓ' ^ α ≤ χ * (ℓ' ^ (m - 1) * (M ^ γ - ℓ' ^ γ)) + δ)
    (hceil : M' ^ α - 1 ≤ χ * (M' ^ (m - 1) * (M' ^ γ - ℓ' ^ γ)) + δ) :
    M' ^ α - ℓ' ^ α ≤ 2 * χ * (M ^ α - ℓ ^ α) + 2 * δ := by
  have hℓ' : 0 < ℓ' := hℓ.trans_le hℓℓ'
  have h1M : (1 : ℝ) ≤ M := h1M'.trans hM'M
  have hs : (0 : ℝ) ≤ m - 1 := by linarith
  have ha : (0 : ℝ) ≤ γ := by linarith
  have hexp : γ + (m - 1) = m + γ - 1 := by ring
  have hα1 : (1 : ℝ) ≤ α := by linarith
  -- floor side: absorb at the critical exponent, then widen to α
  have hbound1 : ℓ' ^ (m - 1) * (M ^ γ - ℓ' ^ γ) ≤ M ^ α - ℓ' ^ α := by
    have habs := chiPos_floor_prefactor_gap_le hℓ' hℓ'1 h1M hs ha
    rw [hexp] at habs
    exact habs.trans (rpow_gap_mono_exponent hℓ' hℓ'1 h1M hle)
  -- ceiling side: absorb at the new ceiling, widen, then monotone in M' ≤ M
  have hbound2 : M' ^ (m - 1) * (M' ^ γ - ℓ' ^ γ) ≤ M ^ α - ℓ' ^ α := by
    have habs := Chemotaxis.Paper3.rpow_mul_gap_le_gap_add hℓ' hℓ'1 h1M' hs ha
    rw [hexp] at habs
    have hwide := rpow_gap_mono_exponent hℓ' hℓ'1 h1M' hle
    have hmono : M' ^ α ≤ M ^ α :=
      Real.rpow_le_rpow (by linarith) hM'M (by linarith)
    linarith
  have hfloorMono : ℓ ^ α ≤ ℓ' ^ α :=
    Real.rpow_le_rpow hℓ.le hℓℓ' (by linarith)
  have hgapMono : M ^ α - ℓ' ^ α ≤ M ^ α - ℓ ^ α := by linarith
  have hχb1 : χ * (ℓ' ^ (m - 1) * (M ^ γ - ℓ' ^ γ)) ≤
      χ * (M ^ α - ℓ ^ α) :=
    mul_le_mul_of_nonneg_left (hbound1.trans hgapMono) hχ
  have hχb2 : χ * (M' ^ (m - 1) * (M' ^ γ - ℓ' ^ γ)) ≤
      χ * (M ^ α - ℓ ^ α) :=
    mul_le_mul_of_nonneg_left (hbound2.trans hgapMono) hχ
  nlinarith [hfloor, hceil, hχb1, hχb2]
/-- Affine recurrence iterate: a sequence contracting by ratio `r < 1` with
additive defect `c` enters the `c/(1-r)`-neighborhood geometrically. -/
theorem affine_recurrence_iterate_le
    {g : ℕ → ℝ} {r c : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : 0 ≤ c)
    (hstep : ∀ k, g (k + 1) ≤ r * g k + c) (n : ℕ) :
    g n ≤ r ^ n * g 0 + c / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  induction n with
  | zero =>
    have : 0 ≤ c / (1 - r) := div_nonneg hc h1r.le
    simpa using by linarith
  | succ k ih =>
    have hmul : r * g k ≤ r * (r ^ k * g 0 + c / (1 - r)) :=
      mul_le_mul_of_nonneg_left ih hr0
    have hkey : r * (c / (1 - r)) + c = c / (1 - r) := by
      field_simp
      ring
    calc
      g (k + 1) ≤ r * g k + c := hstep k
      _ ≤ r * (r ^ k * g 0 + c / (1 - r)) + c := by linarith
      _ = r ^ (k + 1) * g 0 + (r * (c / (1 - r)) + c) := by ring
      _ = r ^ (k + 1) * g 0 + c / (1 - r) := by rw [hkey]
/-- Endgame: a value squeezed between the rectangle endpoints is within the
`α`-power gap of the equilibrium `1`. -/
theorem abs_sub_one_le_rpow_gap
    {α ℓ M u : ℝ}
    (hα : 1 ≤ α) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (h1M : 1 ≤ M)
    (hℓu : ℓ ≤ u) (huM : u ≤ M) :
    |u - 1| ≤ M ^ α - ℓ ^ α := by
  have hMα : M ≤ M ^ α := by
    have := Real.rpow_le_rpow_of_exponent_le h1M hα
    simpa using this
  have hℓα : ℓ ^ α ≤ ℓ := by
    have := Real.rpow_le_rpow_of_exponent_ge hℓ hℓ1 hα
    simpa using this
  have h1Mα : (1 : ℝ) ≤ M ^ α := by
    calc (1 : ℝ) ≤ M := h1M
    _ ≤ M ^ α := hMα
  have hℓα1 : ℓ ^ α ≤ 1 := hℓα.trans hℓ1
  rw [abs_le]
  constructor <;> nlinarith
end Chemotaxis.Paper1
end
end

section
open Filter Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A sequence satisfying the squeeze recurrence enters every neighborhood
strictly larger than its stationary affine error. -/
theorem exists_index_affine_recurrence_lt
    {g : ℕ → ℝ} {r c epsilon : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : 0 ≤ c)
    (hstep : ∀ k, g (k + 1) ≤ r * g k + c)
    (hepsilon : c / (1 - r) < epsilon) :
    ∃ n, g n < epsilon := by
  have hpow : Tendsto (fun n : ℕ => r ^ n * g 0) atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (g 0)
  have hroom : 0 < epsilon - c / (1 - r) := by linarith
  have hnear : Set.Iio (epsilon - c / (1 - r)) ∈ nhds (0 : ℝ) :=
    Iio_mem_nhds hroom
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hpow.eventually hnear)
  refine ⟨N, ?_⟩
  have hbound := affine_recurrence_iterate_le hr0 hr1 hc hstep N
  linarith [hN N le_rfl]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem chiPosEquilibriumCeiling_one_le
    (p : CMParams) (hχ : 0 ≤ p.χ)
    (hsuper : p.m + p.γ - 1 < p.α) :
    1 ≤ chiPosEquilibriumCeiling p := by
  rw [chiPosEquilibriumCeiling, dif_pos ⟨hχ, hsuper⟩]
  exact (Classical.choose_spec
    (exists_chiPosEquilibriumRoot p hχ hsuper)).1
theorem chiPosEquilibriumCeiling_eq_zero
    (p : CMParams) (hχ : 0 ≤ p.χ)
    (hsuper : p.m + p.γ - 1 < p.α) :
    chiPosEquilibriumEq p (chiPosEquilibriumCeiling p) = 0 := by
  rw [chiPosEquilibriumCeiling, dif_pos ⟨hχ, hsuper⟩]
  exact (Classical.choose_spec
    (exists_chiPosEquilibriumRoot p hχ hsuper)).2.2
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyChiPosEquilibriumDescent_zero
    (p : CMParams) (C : ℝ) :
    wholeLineCauchyChiPosEquilibriumDescent p C 0 = C := by
  simp [wholeLineCauchyChiPosEquilibriumDescent]
theorem wholeLineCauchyChiPosEquilibriumDescent_base_le
    {p : CMParams} {C : ℝ}
    (hC : chiPosEquilibriumCeiling p ≤ C) (t : ℝ) :
    chiPosEquilibriumCeiling p ≤
      wholeLineCauchyChiPosEquilibriumDescent p C t := by
  unfold wholeLineCauchyChiPosEquilibriumDescent
  have hexp : 0 < Real.exp
      (-wholeLineCauchyChiPosSupercriticalRate p * t) := Real.exp_pos _
  nlinarith [sub_nonneg.mpr hC, hexp.le]
theorem wholeLineCauchyChiPosEquilibriumDescent_le
    {p : CMParams} {C t : ℝ}
    (hC : chiPosEquilibriumCeiling p ≤ C)
    (hsuper : p.m + p.γ - 1 < p.α) (ht : 0 ≤ t) :
    wholeLineCauchyChiPosEquilibriumDescent p C t ≤ C := by
  unfold wholeLineCauchyChiPosEquilibriumDescent
  have hrate := wholeLineCauchyChiPosSupercriticalRate_pos hsuper
  have hexp_le : Real.exp
      (-wholeLineCauchyChiPosSupercriticalRate p * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  nlinarith [sub_nonneg.mpr hC]
theorem wholeLineCauchyChiPosEquilibriumDescent_restart
    (p : CMParams) (C a s : ℝ) :
    wholeLineCauchyChiPosEquilibriumDescent p
        (wholeLineCauchyChiPosEquilibriumDescent p C a) s =
      wholeLineCauchyChiPosEquilibriumDescent p C (a + s) := by
  unfold wholeLineCauchyChiPosEquilibriumDescent
  have hexp : Real.exp (-wholeLineCauchyChiPosSupercriticalRate p * a) *
      Real.exp (-wholeLineCauchyChiPosSupercriticalRate p * s) =
      Real.exp (-wholeLineCauchyChiPosSupercriticalRate p * (a + s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hexp]
  ring
/-- Time continuity passes the supercritical ceiling estimate to the closed
construction endpoint. -/
theorem wholeLineCauchyBUCMildFixedPoint_chiPosEquilibriumDescent_Icc
    (p : CMParams) (hχ_pos : 0 < p.χ)
    (hsuper : p.m + p.γ - 1 < p.α)
    {M T C : ℝ} (hM : 0 ≤ M) (hT : 0 < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    (hC : chiPosEquilibriumCeiling p ≤ C)
    (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineBUCTrajectoryExtend hT.le
        (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall) t).1 x ≤
          wholeLineCauchyChiPosEquilibriumDescent p C t := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall
  have hIco :=
    wholeLineCauchyBUCMildFixedPoint_chiPosEquilibriumDescent_Ico
      p hχ_pos hsuper hM hT u₀ hsmall hstrip hC hinit
  have hjoint : Continuous (fun q : ℝ × ℝ =>
      (wholeLineBUCTrajectoryExtend hT.le U q.1).1 q.2) := by
    have hmap : Continuous
        (fun q : ℝ × ℝ => (Set.projIcc 0 T hT.le q.1, q.2)) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    exact (wholeLineBUCTrajectory_jointContinuous U).comp hmap
  intro t ht x
  by_cases htT : t < T
  · simpa [U] using hIco t ⟨ht.1, htT⟩ x
  have hteq : t = T := by linarith [ht.2]
  subst t
  let f : ℝ → ℝ := fun s =>
    (wholeLineBUCTrajectoryExtend hT.le U s).1 x -
      wholeLineCauchyChiPosEquilibriumDescent p C s
  have hfcont : Continuous f := by
    have hucont : Continuous (fun s =>
        (wholeLineBUCTrajectoryExtend hT.le U s).1 x) :=
      hjoint.comp (continuous_id.prodMk continuous_const)
    have hbcont : Continuous
        (wholeLineCauchyChiPosEquilibriumDescent p C) := by
      change Continuous fun t =>
        chiPosEquilibriumCeiling p +
          (C - chiPosEquilibriumCeiling p) *
            Real.exp (-wholeLineCauchyChiPosSupercriticalRate p * t)
      fun_prop
    exact hucont.sub hbcont
  have hlim : Tendsto f (𝓝[<] T) (𝓝 (f T)) :=
    hfcont.continuousAt.tendsto.mono_left inf_le_left
  have hleft : ∀ᶠ s in 𝓝[<] T, s < T := self_mem_nhdsWithin
  have hposNhds : ∀ᶠ s in 𝓝 T, 0 < s := Ioi_mem_nhds hT
  have hpos : ∀ᶠ s in 𝓝[<] T, 0 < s :=
    hposNhds.filter_mono inf_le_left
  have hbound : ∀ᶠ s in 𝓝[<] T, f s ∈ Set.Iic 0 := by
    filter_upwards [hleft, hpos] with s hsT hs0
    exact sub_nonpos.mpr (by
      simpa [U] using hIco s ⟨hs0.le, hsT⟩ x)
  have hfT : f T ≤ 0 := Set.mem_Iic.mp
    (isClosed_Iic.mem_of_tendsto hlim hbound)
  have hfinal := sub_nonpos.mp hfT
  simpa [f, U] using hfinal
theorem wholeLineCauchyStepChiPosEquilibriumDescent_base_le
    (p : CMParams) (u₀ : WholeLineBUC) {C : ℝ}
    (hC : chiPosEquilibriumCeiling p ≤ C) (n : ℕ) :
    chiPosEquilibriumCeiling p ≤
      wholeLineCauchyStepChiPosEquilibriumDescent p u₀ C n :=
  wholeLineCauchyChiPosEquilibriumDescent_base_le hC _
theorem wholeLineCauchyStepChiPosEquilibriumDescent_succ
    (p : CMParams) (u₀ : WholeLineBUC) (C : ℝ) (n : ℕ) :
    wholeLineCauchyChiPosEquilibriumDescent p
        (wholeLineCauchyStepChiPosEquilibriumDescent p u₀ C n)
        (wholeLineCauchyGlobalStep p u₀) =
      wholeLineCauchyStepChiPosEquilibriumDescent p u₀ C (n + 1) := by
  rw [wholeLineCauchyStepChiPosEquilibriumDescent,
    wholeLineCauchyChiPosEquilibriumDescent_restart]
  unfold wholeLineCauchyStepChiPosEquilibriumDescent
  congr 1
  push_cast [Nat.cast_add, Nat.cast_one]
  ring
/-- The supercritical ceiling propagates through every recursive restart datum
and every complete canonical segment. -/
theorem wholeLineCauchyGlobalDatum_segment_le_chiPosEquilibriumDescent
    (p : CMParams) (hχ_pos : 0 < p.χ)
    (hsuper : p.m + p.γ - 1 < p.α)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC : chiPosEquilibriumCeiling p ≤ C)
    (hinit : ∀ x, u₀.1 x ≤ C) :
    ∀ n,
      (∀ x, (wholeLineCauchyGlobalDatum p u₀ n).1 x ≤
        wholeLineCauchyStepChiPosEquilibriumDescent p u₀ C n) ∧
      (∀ z x, (wholeLineCauchyGlobalSegment p u₀ n z).1 x ≤
        wholeLineCauchyChiPosEquilibriumDescent p
          (wholeLineCauchyStepChiPosEquilibriumDescent p u₀ C n) z.1) := by
  intro n
  induction n with
  | zero =>
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ 0).1 x ≤
            wholeLineCauchyStepChiPosEquilibriumDescent p u₀ C 0 := by
        intro x
        simpa [wholeLineCauchyGlobalDatum,
          wholeLineCauchyStepChiPosEquilibriumDescent,
          wholeLineCauchyChiPosEquilibriumDescent_zero] using hinit x
      refine ⟨hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ 0).2.1
      have hclosed :=
        wholeLineCauchyBUCMildFixedPoint_chiPosEquilibriumDescent_Icc
          p hχ_pos hsuper
          (wholeLineCauchyGlobalClamp_pos p u₀).le
          (wholeLineCauchyGlobalSegmentTime_pos p u₀)
          (wholeLineCauchyGlobalDatum p u₀ 0)
          (wholeLineCauchyGlobalSegmentTime_rate p u₀)
          (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
          (wholeLineCauchyStepChiPosEquilibriumDescent_base_le
            p u₀ hC 0)
          hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ 0) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
  | succ n ih =>
      let δ := wholeLineCauchyGlobalStep p u₀
      let zδ : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
        ⟨δ, (wholeLineCauchyGlobalStep_pos p u₀).le,
          by
            dsimp [δ, wholeLineCauchyGlobalStep]
            linarith [wholeLineCauchyGlobalSegmentTime_pos p u₀]⟩
      have hdatum : ∀ x,
          (wholeLineCauchyGlobalDatum p u₀ (n + 1)).1 x ≤
            wholeLineCauchyStepChiPosEquilibriumDescent p u₀ C (n + 1) := by
        intro x
        rw [← wholeLineCauchyStepChiPosEquilibriumDescent_succ p u₀ C n]
        simpa [wholeLineCauchyGlobalDatum, wholeLineCauchyGlobalSegment,
          zδ, δ] using ih.2 zδ x
      refine ⟨by simpa [Nat.succ_eq_add_one] using hdatum, ?_⟩
      intro z x
      have hstrip :=
        (wholeLineCauchyGlobalDatum_segment_bounds
          p hregime u₀ hu₀ (n + 1)).2.1
      have hclosed :=
        wholeLineCauchyBUCMildFixedPoint_chiPosEquilibriumDescent_Icc
          p hχ_pos hsuper
          (wholeLineCauchyGlobalClamp_pos p u₀).le
          (wholeLineCauchyGlobalSegmentTime_pos p u₀)
          (wholeLineCauchyGlobalDatum p u₀ (n + 1))
          (wholeLineCauchyGlobalSegmentTime_rate p u₀)
          (by simpa [wholeLineCauchyGlobalSegment] using hstrip)
          (wholeLineCauchyStepChiPosEquilibriumDescent_base_le
            p u₀ hC (n + 1))
          hdatum
      have hext := wholeLineBUCTrajectoryExtend_eq
        (wholeLineCauchyGlobalSegmentTime_pos p u₀).le
        (wholeLineCauchyGlobalSegment p u₀ (n + 1)) z.2
      rw [← hext]
      simpa [wholeLineCauchyGlobalSegment] using hclosed z.1 z.2 x
/-- Quantitative global decay of the canonical solution toward the
supercritical parameter ceiling. -/
theorem wholeLineCauchyGlobal_le_chiPosEquilibriumDescent_of_chi_pos
    (p : CMParams) (hχ_pos : 0 < p.χ)
    (hsuper : p.m + p.γ - 1 < p.α)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (C : ℝ) (hC : chiPosEquilibriumCeiling p ≤ C)
    (hinit : ∀ x, u₀.1 x ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wholeLineCauchyGlobalU p u₀ t x ≤
      wholeLineCauchyChiPosEquilibriumDescent p C t := by
  let n := wholeLineCauchyGlobalIndex p u₀ t
  let q := wholeLineCauchyGlobalLocalTime p u₀ t
  let δ := wholeLineCauchyGlobalStep p u₀
  let z : Set.Icc (0 : ℝ) (wholeLineCauchyGlobalSegmentTime p u₀) :=
    ⟨q, wholeLineCauchyGlobalLocalTime_nonneg p u₀ ht,
      (wholeLineCauchyGlobalLocalTime_lt_segmentTime p u₀ ht).le⟩
  have hbound :=
    (wholeLineCauchyGlobalDatum_segment_le_chiPosEquilibriumDescent
      p hχ_pos hsuper hregime u₀ hu₀ C hC hinit n).2 z x
  have heq := congrArg (fun w : WholeLineBUC => w.1 x)
    (wholeLineCauchyGlobalBUC_eq_segment p u₀ ht)
  have heq' : (wholeLineCauchyGlobalBUC p u₀ t).1 x =
      (wholeLineCauchyGlobalSegment p u₀ n z).1 x := by
    simpa [n, q, z] using heq
  have hrestart := wholeLineCauchyChiPosEquilibriumDescent_restart p C
    ((n : ℝ) * δ) q
  change (wholeLineCauchyGlobalBUC p u₀ t).1 x ≤
    wholeLineCauchyChiPosEquilibriumDescent p C t
  rw [heq']
  calc
    (wholeLineCauchyGlobalSegment p u₀ n z).1 x
        ≤ wholeLineCauchyChiPosEquilibriumDescent p
            (wholeLineCauchyStepChiPosEquilibriumDescent p u₀ C n) q :=
      hbound
    _ = wholeLineCauchyChiPosEquilibriumDescent p C
        (((n : ℝ) * δ) + q) := by
      simpa [wholeLineCauchyStepChiPosEquilibriumDescent, δ] using hrestart
    _ = wholeLineCauchyChiPosEquilibriumDescent p C t := by
      congr 1
      dsimp [q, n, δ, wholeLineCauchyGlobalLocalTime]
      ring
/-- The canonical global solution is bounded by the larger of the explicit
supercritical parameter ceiling and the norm of its initial datum. -/
theorem wholeLineCauchyGlobal_le_max_equilibriumCeiling_of_chi_pos_supercritical
    (p : CMParams) (hχ_pos : 0 < p.χ)
    (hsuper : p.m + p.γ - 1 < p.α)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wholeLineCauchyGlobalU p u₀ t x ≤
      max (chiPosEquilibriumCeiling p) ‖u₀‖ := by
  let hregime : WholeLineCauchyCeilingRegime p :=
    Or.inr ⟨hχ_pos.le, Or.inl hsuper⟩
  let C : ℝ := max (chiPosEquilibriumCeiling p) ‖u₀‖
  have hC : chiPosEquilibriumCeiling p ≤ C := by
    dsimp [C]
    exact le_max_left _ _
  have hinit : ∀ y, u₀.1 y ≤ C := by
    intro y
    exact (WholeLineBUC.apply_le_norm u₀ y).trans (le_max_right _ _)
  exact
    (wholeLineCauchyGlobal_le_chiPosEquilibriumDescent_of_chi_pos
      p hχ_pos hsuper hregime u₀ hu₀ C hC hinit ht x).trans
      (wholeLineCauchyChiPosEquilibriumDescent_le hC hsuper ht)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real Function
noncomputable section
namespace Chemotaxis.Paper1
/-- One PDE rectangle round has the affine gap estimate proved in the scalar
squeeze algebra. -/
theorem ChiPosWholeLineRectangleStep.gap_le
    {p : CMParams} {u : ℝ → ℝ → ℝ} {δ : ℝ}
    {old new : ChiPosWholeLineRectangle p u}
    (h : ChiPosWholeLineRectangleStep p δ old new)
    (hcritical : p.α = p.m + p.γ - 1) (hchi : 0 ≤ p.χ) :
    new.M ^ p.α - new.ell ^ p.α ≤
      2 * p.χ * (old.M ^ p.α - old.ell ^ p.α) + 2 * δ := by
  exact chiPos_squeeze_gap_step p.hm p.hγ hcritical hchi
    old.ell_pos h.ell_le new.ell_lt_one.le new.one_lt_M.le h.M_le
    h.floor_budget h.ceiling_budget
/-- Abstract endgame: if every strict-margin rectangle admits another
coupled round, the fixed-defect iteration proves uniform convergence. -/
theorem uniformConvergesToConstant_one_of_rectangle_successors
    (p : CMParams) {u : ℝ → ℝ → ℝ}
    (hchi : 0 ≤ p.χ) (hchi_half : p.χ < 1 / 2)
    (hcritical : p.α = p.m + p.γ - 1)
    (seed : ChiPosWholeLineRectangle p u)
    (hsuccessor : ∀ δ, 0 < δ → ∀ old : ChiPosWholeLineRectangle p u,
      Nonempty {new : ChiPosWholeLineRectangle p u //
        ChiPosWholeLineRectangleStep p δ old new}) :
    UniformConvergesToConstant u 1 := by
  intro epsilon hepsilon
  let r : ℝ := 2 * p.χ
  let δ : ℝ := epsilon * (1 - r) / 4
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let next : ChiPosWholeLineRectangle p u →
      ChiPosWholeLineRectangle p u := fun old =>
    (Classical.choice (hsuccessor δ hδ old)).1
  have hnext : ∀ old : ChiPosWholeLineRectangle p u,
      ChiPosWholeLineRectangleStep p δ old (next old) := by
    intro old
    exact (Classical.choice (hsuccessor δ hδ old)).2
  let rectangles : ℕ → ChiPosWholeLineRectangle p u := fun n =>
    next^[n] seed
  have hrectangleStep : ∀ n,
      ChiPosWholeLineRectangleStep p δ (rectangles n) (rectangles (n + 1)) := by
    intro n
    simpa [rectangles, Function.iterate_succ_apply'] using hnext (rectangles n)
  let gap : ℕ → ℝ := fun n =>
    (rectangles n).M ^ p.α - (rectangles n).ell ^ p.α
  have hgapStep : ∀ n, gap (n + 1) ≤ r * gap n + 2 * δ := by
    intro n
    simpa [gap, r] using
      (hrectangleStep n).gap_le hcritical hchi
  have hstationary : (2 * δ) / (1 - r) < epsilon := by
    have hne : 1 - r ≠ 0 := ne_of_gt h1r
    have heq : (2 * δ) / (1 - r) = epsilon / 2 := by
      dsimp [δ]
      field_simp
      ring
    rw [heq]
    linarith
  obtain ⟨n, hgap⟩ := exists_index_affine_recurrence_lt
    hr0 hr1 (mul_nonneg (by norm_num) hδ.le) hgapStep hstationary
  refine ⟨(rectangles n).start, ?_⟩
  intro t x ht
  have hrect := (rectangles n).bounds t ht x
  have habs := abs_sub_one_le_rpow_gap p.hα
    (rectangles n).ell_pos (rectangles n).ell_lt_one.le
    (rectangles n).one_lt_M.le hrect.1 hrect.2
  exact habs.trans_lt hgap
/-- In the critical branch `α = m + γ - 1`, the whole-line canonical
solution from uniformly positive BUC data converges uniformly to one whenever
`0 < χ < 1/2` and the canonical ceiling regime is available. -/
theorem
    wholeLineCauchyGlobal_uniformConvergesToConstant_one_of_chi_pos_half
    (p : CMParams) (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2)
    (hcritical : p.α = p.m + p.γ - 1)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hpositive : UniformlyPositive u₀.1) :
    UniformConvergesToConstant (wholeLineCauchyGlobalU p u₀) 1 := by
  have hchi_lt : p.χ < 1 := by linarith
  obtain ⟨seed⟩ := exists_initial_chiPosWholeLineRectangle
    p hchi hchi_half hcritical hregime u₀ hu₀ hpositive
  let G : ℝ := max (MChi p) ‖u₀‖
  have hG : 0 ≤ G :=
    (MChi_pos_of_chi_lt_one p hchi_lt).le.trans
      (le_max_left (MChi p) ‖u₀‖)
  have hglobal : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x,
      wholeLineCauchyGlobalU p u₀ t x ≤ G := by
    intro t ht x
    exact wholeLineCauchyGlobal_le_max_of_chi_pos
      p hchi hchi_lt hcritical hregime u₀ hu₀ ht x
  apply uniformConvergesToConstant_one_of_rectangle_successors
    p hchi.le hchi_half hcritical seed
  intro δ hδ old
  exact exists_next_chiPosWholeLineRectangle
    p hchi hchi_lt hcritical hregime u₀ hu₀
      hpositive.strictlyPositiveAtLeft hG hglobal hδ old
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
noncomputable section
namespace Chemotaxis.Paper1
/-- The canonical whole-line solution closes the critical positive branch of
Proposition 1.2 under the explicit ceiling regime. -/
theorem Proposition_1_2_positive_branch_critical :
    Proposition12PositiveBranchCritical := by
  intro p hχ hχhalf hcritical hregime u₀ hu₀ hpositive
  let w : WholeLineBUC := wholeLineBUCOfPaperCUnifBdd u₀ hu₀.1
  have hw0 : ∀ x, 0 ≤ w.1 x := by
    intro x
    exact hu₀.2 x
  have hwpositive : UniformlyPositive w.1 := by
    rcases hpositive with ⟨δ, hδ, hδle⟩
    refine ⟨δ, hδ, ?_⟩
    intro x
    exact hδle x
  have hconverges :
      UniformConvergesToConstant (wholeLineCauchyGlobalU p w) 1 :=
    wholeLineCauchyGlobal_uniformConvergesToConstant_one_of_chi_pos_half
      p hχ hχhalf hcritical hregime w hw0 hwpositive
  refine ⟨wholeLineCauchyGlobalU p w, wholeLineCauchyGlobalV p w, ?_, hconverges⟩
  exact (wholeLineCauchyGlobal_isGlobalCauchySolutionFrom_of_posAtBot
            p hregime w hw0 hwpositive.strictlyPositiveAtLeft)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real Function
noncomputable section
namespace Chemotaxis.Paper1
theorem chiPosEquilibriumCeiling_lt
    {p : CMParams} (hχ : 0 < p.χ)
    (hsuper : p.m + p.γ - 1 < p.α) :
    1 < chiPosEquilibriumCeiling p := by
  have hM1 := chiPosEquilibriumCeiling_one_le p hχ.le hsuper
  have heq := chiPosEquilibriumCeiling_eq_zero p hχ.le hsuper
  have hne : chiPosEquilibriumCeiling p ≠ 1 := by
    intro hEq
    rw [hEq, chiPosEquilibriumEq_one] at heq
    linarith
  exact lt_of_le_of_ne hM1 hne.symm
/-- The ordinary numerical step estimate remains valid in the
supercritical regime after forgetting the additional ceiling invariant. -/
theorem chiPosWholeLineSupercriticalRectangleStep_gap_le
    {p : CMParams} {u : ℝ → ℝ → ℝ} {δ : ℝ}
    {old new : ChiPosWholeLineSupercriticalRectangle p u}
    (h : ChiPosWholeLineRectangleStep p δ
      old.toChiPosWholeLineRectangle new.toChiPosWholeLineRectangle)
    (hle : p.m + p.γ - 1 ≤ p.α) (hchi : 0 ≤ p.χ) :
    new.M ^ p.α - new.ell ^ p.α ≤
      2 * p.χ * (old.M ^ p.α - old.ell ^ p.α) + 2 * δ := by
  exact chiPos_squeeze_gap_step_of_le p.hm p.hγ hle hchi
    old.ell_pos h.ell_le new.ell_lt_one.le new.one_lt_M.le h.M_le
    h.floor_budget h.ceiling_budget
/-- Abstract fixed-defect iteration for supercritical rectangles.  The
extra invariant is used only to construct successors; the affine gap
recurrence is the same one as in the critical argument. -/
theorem uniformConvergesToConstant_one_of_supercritical_rectangle_successors
    (p : CMParams) {u : ℝ → ℝ → ℝ}
    (hchi : 0 ≤ p.χ) (hchi_half : p.χ < 1 / 2)
    (hle : p.m + p.γ - 1 ≤ p.α)
    (seed : ChiPosWholeLineSupercriticalRectangle p u)
    (hsuccessor : ∀ δ, 0 < δ →
      ∀ old : ChiPosWholeLineSupercriticalRectangle p u,
        Nonempty {new : ChiPosWholeLineSupercriticalRectangle p u //
          ChiPosWholeLineRectangleStep p δ
            old.toChiPosWholeLineRectangle
            new.toChiPosWholeLineRectangle}) :
    UniformConvergesToConstant u 1 := by
  intro epsilon hepsilon
  let r : ℝ := 2 * p.χ
  let δ : ℝ := epsilon * (1 - r) / 4
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let next : ChiPosWholeLineSupercriticalRectangle p u →
      ChiPosWholeLineSupercriticalRectangle p u := fun old =>
    (Classical.choice (hsuccessor δ hδ old)).1
  have hnext : ∀ old : ChiPosWholeLineSupercriticalRectangle p u,
      ChiPosWholeLineRectangleStep p δ
        old.toChiPosWholeLineRectangle
        (next old).toChiPosWholeLineRectangle := by
    intro old
    exact (Classical.choice (hsuccessor δ hδ old)).2
  let rectangles : ℕ → ChiPosWholeLineSupercriticalRectangle p u := fun n =>
    next^[n] seed
  have hrectangleStep : ∀ n,
      ChiPosWholeLineRectangleStep p δ
        (rectangles n).toChiPosWholeLineRectangle
        (rectangles (n + 1)).toChiPosWholeLineRectangle := by
    intro n
    simpa [rectangles, Function.iterate_succ_apply'] using hnext (rectangles n)
  let gap : ℕ → ℝ := fun n =>
    (rectangles n).M ^ p.α - (rectangles n).ell ^ p.α
  have hgapStep : ∀ n, gap (n + 1) ≤ r * gap n + 2 * δ := by
    intro n
    simpa [gap, r] using
      chiPosWholeLineSupercriticalRectangleStep_gap_le
        (hrectangleStep n) hle hchi
  have hstationary : (2 * δ) / (1 - r) < epsilon := by
    have hne : 1 - r ≠ 0 := ne_of_gt h1r
    have heq : (2 * δ) / (1 - r) = epsilon / 2 := by
      dsimp [δ]
      field_simp
      ring
    rw [heq]
    linarith
  obtain ⟨n, hgap⟩ := exists_index_affine_recurrence_lt
    hr0 hr1 (mul_nonneg (by norm_num) hδ.le) hgapStep hstationary
  refine ⟨(rectangles n).start, ?_⟩
  intro t x ht
  have hrect := (rectangles n).bounds t ht x
  have habs := abs_sub_one_le_rpow_gap p.hα
    (rectangles n).ell_pos (rectangles n).ell_lt_one.le
    (rectangles n).one_lt_M.le hrect.1 hrect.2
  exact habs.trans_lt hgap
/-- In the strictly supercritical positive-sensitivity branch, every
uniformly positive datum converges uniformly to the constant equilibrium
one. -/
theorem wholeLineCauchyGlobal_uniformConvergesToConstant_one_of_chi_pos_half_supercritical
    (p : CMParams) (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hpositive : UniformlyPositive u₀.1) :
    UniformConvergesToConstant (wholeLineCauchyGlobalU p u₀) 1 := by
  obtain ⟨seed⟩ := exists_initial_chiPosWholeLineSupercriticalRectangle
    p hchi hchi_half hsuper hregime u₀ hu₀ hpositive
  let Mstar : ℝ := chiPosEquilibriumCeiling p
  let G : ℝ := max Mstar ‖u₀‖
  have hMstar1 : 1 < Mstar := by
    dsimp [Mstar]
    exact chiPosEquilibriumCeiling_lt hchi hsuper
  have hG : 0 ≤ G :=
    (zero_lt_one.trans hMstar1).le.trans (le_max_left Mstar ‖u₀‖)
  have hglobal : ∀ t : ℝ, 0 ≤ t → ∀ x,
      wholeLineCauchyGlobalU p u₀ t x ≤ G := by
    intro t ht x
    exact wholeLineCauchyGlobal_le_max_equilibriumCeiling_of_chi_pos_supercritical
      p hchi hsuper u₀ hu₀ ht x
  apply uniformConvergesToConstant_one_of_supercritical_rectangle_successors
    p hchi.le hchi_half hsuper.le seed
  intro δ hδ old
  exact exists_next_chiPosWholeLineSupercriticalRectangle
    p hchi hchi_half hsuper hregime u₀ hu₀
      hpositive.strictlyPositiveAtLeft hG hglobal hδ old
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
noncomputable section
namespace Chemotaxis.Paper1
/-- The canonical whole-line solution closes the strictly supercritical
positive branch under the explicit ceiling regime. -/
theorem Proposition_1_2_positive_branch_supercritical :
    Proposition12PositiveBranchSupercritical := by
  intro p hχ hχhalf hsuper hregime u₀ hu₀ hpositive
  let w : WholeLineBUC := wholeLineBUCOfPaperCUnifBdd u₀ hu₀.1
  have hw0 : ∀ x, 0 ≤ w.1 x := by
    intro x
    exact hu₀.2 x
  have hwpositive : UniformlyPositive w.1 := by
    rcases hpositive with ⟨δ, hδ, hδle⟩
    refine ⟨δ, hδ, ?_⟩
    intro x
    exact hδle x
  have hconverges :
      UniformConvergesToConstant (wholeLineCauchyGlobalU p w) 1 :=
    wholeLineCauchyGlobal_uniformConvergesToConstant_one_of_chi_pos_half_supercritical
      p hχ hχhalf hsuper hregime w hw0 hwpositive
  refine ⟨wholeLineCauchyGlobalU p w, wholeLineCauchyGlobalV p w, ?_, hconverges⟩
  exact (wholeLineCauchyGlobal_isGlobalCauchySolutionFrom_of_posAtBot
            p hregime w hw0 hwpositive.strictlyPositiveAtLeft)
/-- Proposition 1.2's full positive branch, obtained by splitting its exponent
inequality into the strict supercritical and critical cases. -/
theorem Proposition_1_2_positive_branch :
    Proposition12PositiveBranch := by
  intro p hχ hχhalf hle u₀ hu₀ hpositive
  rcases lt_or_eq_of_le hle with hsuper | heq
  · let hregime : WholeLineCauchyCeilingRegime p :=
      Or.inr ⟨hχ.le, Or.inl hsuper⟩
    exact Proposition_1_2_positive_branch_supercritical
      p hχ hχhalf hsuper hregime u₀ hu₀ hpositive
  · have hχ_lt : p.χ < 1 := by linarith
    let hregime : WholeLineCauchyCeilingRegime p :=
      Or.inr ⟨hχ.le, Or.inr ⟨hχ_lt, heq.symm⟩⟩
    exact Proposition_1_2_positive_branch_critical
      p hχ hχhalf heq.symm hregime u₀ hu₀ hpositive
end Chemotaxis.Paper1
end
end

open Chemotaxis
open Chemotaxis.Paper1

theorem solution : Proposition_1_2 :=
  Proposition_1_2.of_positive_branch Proposition_1_2_positive_branch
