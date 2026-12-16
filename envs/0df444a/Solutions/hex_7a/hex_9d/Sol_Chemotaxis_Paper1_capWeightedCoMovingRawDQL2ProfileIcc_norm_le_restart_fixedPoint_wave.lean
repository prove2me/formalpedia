-- Prove2me | solution 1 for Chemotaxis.Paper1.capWeightedCoMovingRawDQL2ProfileIcc_norm_le_restart_fixedPoint_wave
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:45:12.00684+00:00
-- url     : https://prove2.me/submissions/e6ad35ef-dced-4113-b0ed-ff09fd3cecdd

import Definitions.hex_41.hex_f9.Def_Chemotaxis_Paper1_WavePositiveLeftEndpoint
import Mathlib
import Theorems.hex_2c.hex_14.Thm_Chemotaxis_Paper1_capWeightedCoMovingRawDQL2ProfileIcc_norm_le_restart_of_weighted_identity
import Theorems.hex_a3.hex_27.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_restart_rawSpatialDQ_identity

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
theorem frozenElliptic_deriv_comp_add_const
    (p : CMParams) {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hU0 : ∀ x, 0 ≤ U x) (a x : ℝ) :
    deriv (frozenElliptic p (fun y => U (y + a))) x =
      deriv (frozenElliptic p U) (x + a) := by
  rw [frozenElliptic_comp_add_const_fun p hU hU0 a]
  exact deriv_comp_add_const (frozenElliptic p U) a x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyFluxSourceTrajectory_eq_physical_of_strip
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M)
    (s : ℝ) :
    (wholeLineCauchyFluxSourceTrajectory p hM hT U s).1 =
      wholeLineChemotaxisFlux p
        (wholeLineBUCTrajectoryExtend hT U s).1 := by
  change wholeLineCauchyTruncatedFlux p M
      (wholeLineBUCTrajectoryExtend hT U s).1 = _
  apply wholeLineCauchyTruncatedFlux_eq_of_mem_Icc p hM
  intro x
  exact hstrip (Set.projIcc 0 T hT s) x
theorem wholeLineCauchyReactionSourceTrajectory_eq_physical_of_strip
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M)
    (s : ℝ) :
    (wholeLineCauchyReactionSourceTrajectory p hM hT U s).1 =
      wholeLineCauchyShiftedReaction p
        (wholeLineBUCTrajectoryExtend hT U s).1 := by
  change wholeLineCauchyTruncatedReaction p M
      (wholeLineBUCTrajectoryExtend hT U s).1 = _
  apply wholeLineCauchyTruncatedReaction_eq_of_mem_Icc p hM
  intro x
  exact hstrip (Set.projIcc 0 T hT s) x
theorem wholeLineCauchyCoMovingFluxSource_eq_physical_of_strip
    (p : CMParams) (c : ℝ) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M) (s : ℝ) :
    wholeLineCauchyCoMovingFluxSource p c hM hT U s =
      fun x => wholeLineChemotaxisFlux p
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s) := by
  funext x
  unfold wholeLineCauchyCoMovingFluxSource
  rw [wholeLineCauchyFluxSourceTrajectory_eq_physical_of_strip
    p hM hT U hstrip s]
theorem wholeLineCauchyCoMovingReactionSource_eq_physical_of_strip
    (p : CMParams) (c : ℝ) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M) (s : ℝ) :
    wholeLineCauchyCoMovingReactionSource p c hM hT U s =
      fun x => wholeLineCauchyShiftedReaction p
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s) := by
  funext x
  unfold wholeLineCauchyCoMovingReactionSource
  rw [wholeLineCauchyReactionSourceTrajectory_eq_physical_of_strip
    p hM hT U hstrip s]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Translation covariance of the genuine chemotaxis flux. -/
theorem wholeLineChemotaxisFlux_comp_add_const
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu0 : ∀ x, 0 ≤ u x) (a y : ℝ) :
    wholeLineChemotaxisFlux p (fun x => u (x + a)) y =
      wholeLineChemotaxisFlux p u (y + a) := by
  unfold wholeLineChemotaxisFlux
  rw [frozenElliptic_deriv_comp_add_const p hu hu0 a y]
/-- Translation covariance of the shifted logistic reaction. -/
theorem wholeLineCauchyShiftedReaction_comp_add_const
    (p : CMParams) (u : ℝ → ℝ) (a y : ℝ) :
    wholeLineCauchyShiftedReaction p (fun x => u (x + a)) y =
      wholeLineCauchyShiftedReaction p u (y + a) := by
  rfl
/-- On the physical strip, the canonical co-moving flux source is exactly
the genuine flux of the co-moving population slice. -/
theorem wholeLineCauchyCoMovingFluxSource_eq_genuineFlux_of_strip
    (p : CMParams) (c : ℝ) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M) (s : ℝ) :
    wholeLineCauchyCoMovingFluxSource p c hM hT U s =
      wholeLineChemotaxisFlux p (fun x =>
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)) := by
  rw [wholeLineCauchyCoMovingFluxSource_eq_physical_of_strip
    p c hM hT U hstrip s]
  funext x
  symm
  apply wholeLineChemotaxisFlux_comp_add_const
  · exact WholeLineBUC.isCUnifBdd
      (wholeLineBUCTrajectoryExtend hT U s)
  · intro y
    change 0 ≤ (U (Set.projIcc 0 T hT s)).1 y
    exact (hstrip (Set.projIcc 0 T hT s) y).1
/-- On the physical strip, the canonical co-moving reaction source is
exactly the shifted reaction of the co-moving population slice. -/
theorem wholeLineCauchyCoMovingReactionSource_eq_genuineReaction_of_strip
    (p : CMParams) (c : ℝ) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M) (s : ℝ) :
    wholeLineCauchyCoMovingReactionSource p c hM hT U s =
      wholeLineCauchyShiftedReaction p (fun x =>
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)) := by
  rw [wholeLineCauchyCoMovingReactionSource_eq_physical_of_strip
    p c hM hT U hstrip s]
  funext x
  symm
  exact wholeLineCauchyShiftedReaction_comp_add_const p
    (wholeLineBUCTrajectoryExtend hT U s).1 (c * s) x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- The exact raw spatial-difference-quotient restart after multiplication by
the square root of a cap weight.  The cap radius `R` is independent of the
reaction bound `B`; no weighted regularity assumption is needed for this
pointwise algebraic identity. -/
theorem coMovingWavePerturbation_restart_capWeightedRawSpatialDQ_identity
    (p : CMParams) {M T a q eta R c d x D E F FD B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (ha : 0 < a) (hq : 0 < q) (haq : a + q ≤ T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ y,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 y ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ F)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int_x : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q)
    (hgrad_int_xd : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) (x + d)) volume 0 q) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let za : Set.Icc (0 : ℝ) T :=
      ⟨a, ha.le, (le_add_of_nonneg_right hq.le).trans haq⟩
    let zaq : Set.Icc (0 : ℝ) T :=
      ⟨a + q, (add_pos ha hq).le, haq⟩
    let us : ℝ → ℝ → ℝ := fun s y =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s)
    capWeightSqrt eta R x *
        rawSpatialDifferenceQuotient eta d
          (fun y => (Traj zaq).1 (y + c * (a + q)) - Uw y) x =
      capWeightSqrt eta R x *
          movingFrameHeatOp c q
            (rawSpatialDifferenceQuotient eta d
              (fun y => (Traj za).1 (y + c * a) - Uw y)) x +
      (-p.χ) * (∫ s in a..(a + q),
        capWeightSqrt eta R x *
          movingFrameHeatGradOp c (a + q - s)
            (rawSpatialDifferenceQuotient eta d (fun y =>
              wholeLineChemotaxisFlux p (us s) y -
                wholeLineChemotaxisFlux p Uw y)) x) +
      ∫ s in a..(a + q),
        capWeightSqrt eta R x *
          movingFrameHeatOp c (a + q - s)
            (rawSpatialDifferenceQuotient eta d (fun y =>
              wholeLineCauchyShiftedReaction p (us s) y -
                wholeLineCauchyShiftedReaction p Uw y)) x := by
  dsimp only
  have hraw :=
    wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_restart_rawSpatialDQ_identity
      p hM hT u₀ hsmall ha hq haq hstrip hTW hbound hreg
      hD hFD hB hUd hUdd hUddcont hflux hfluxd hflux_has
      hfluxd_cont hreact hreact_cont hgrad_int_x hgrad_int_xd
      (c := c) (eta := eta) (d := d) (x := x)
  dsimp only at hraw
  rw [hraw]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
@[simp] theorem wholeLineTravelingWavePopulationBUC_apply
    (p : CMParams) {c x : ℝ} {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw) :
    (wholeLineTravelingWavePopulationBUC p hTW hbound hreg).1 x = Uw x := rfl
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval RealInnerProductSpace
open Chemotaxis

theorem solution
    (p : CMParams)
    {M T Brel DU eta R c h a r X0 F D E Kflux FD B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    (hh : h ≠ 0) (habs : |h| ≤ 1)
    (ha : 0 < a) (har : a < r) (hrT : r ≤ T)
    (hX0 : 0 ≤ X0) (hF : 0 ≤ F)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hMChi : MChi p ≤ M)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ x, IntervalIntegrable
      (fun q : ℝ => movingFrameHeatGradOp c q
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 (r - a))
    (hbase : ∀ x, |(Uw (x + h) - Uw x) / h| ≤ DU)
    (hrelative : ∀ x, ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      |(Uw (x + h) - Uw x) / h| ≤
        Brel * (theta * Uw (x + h) + (1 - theta) * Uw x))
    (hvalue : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
              (x + c * s) - Uw x| ^ 2))
    (hraw : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (x + c * s) - Uw x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (y + c * s) - Uw y) x| ^ 2))
    (hraw_energy : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (x + c * s) - Uw x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (y + c * s) - Uw y) x| ^ 2) ≤ X0 ^ 2)
    (hvalue_energy : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
              (x + c * s) - Uw x| ^ 2) ≤ F ^ 2) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let W := wholeLineTravelingWavePopulationBUC p hTW hbound hreg
    let hr0 : 0 ≤ r := ha.le.trans har.le
    let hraw' : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x : ℝ =>
        capWeight eta R x *
          |rawSpatialDifferenceQuotient eta h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2) volume := by
      intro s hs
      exact hraw s hs
    let hP2 := capWeightedCoMovingRawDQBUCHistoryIcc_sq_integrable
      hT hr0 eta R c h heta0 Traj W hraw'
    let P := capWeightedCoMovingRawDQL2ProfileIcc
      hT hr0 eta R c h heta0 Traj W hP2
    ‖P r‖ ≤ rawDQHomogeneousMajorant eta c T (r - a) F +
      |p.χ| * (∫ s in a..r,
        rawDQFluxMajorant p M Brel DU eta c T h ‖P s‖ F (r - s)) +
      ∫ s in a..r,
        rawDQReactionMajorant p M DU eta c T ‖P s‖ F := by
  dsimp only
  let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let W := wholeLineTravelingWavePopulationBUC p hTW hbound hreg
  have hWmem : ∀ x, W.1 x ∈ Set.Icc (0 : ℝ) M := by
    intro x
    exact ⟨(hbound.pos x).le, (hbound.le_MChi x).trans hMChi⟩
  have hWpos : ∀ x, 0 < W.1 x := by
    intro x
    exact hbound.pos x
  have hbaseW : ∀ x, |(W.1 (x + h) - W.1 x) / h| ≤ DU := by
    simpa only [W, wholeLineTravelingWavePopulationBUC_apply] using hbase
  have hrelativeW : ∀ x, ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      |(W.1 (x + h) - W.1 x) / h| ≤
        Brel * (theta * W.1 (x + h) + (1 - theta) * W.1 x) := by
    simpa only [W, wholeLineTravelingWavePopulationBUC_apply] using hrelative
  have hvalueW : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2) := by
    simpa only [Traj, W, wholeLineTravelingWavePopulationBUC_apply] using hvalue
  have hrawW : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2) := by
    simpa only [Traj, W, wholeLineTravelingWavePopulationBUC_apply] using hraw
  have hrawEnergyW : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2) ≤ X0 ^ 2 := by
    simpa only [Traj, W, wholeLineTravelingWavePopulationBUC_apply] using
      hraw_energy
  have hvalueEnergyW : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2) ≤ F ^ 2 := by
    simpa only [Traj, W, wholeLineTravelingWavePopulationBUC_apply] using
      hvalue_energy
  have hidentity : ∀ x,
      capWeightSqrt eta R x *
          rawSpatialDifferenceQuotient eta h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj r).1 (y + c * r) -
              W.1 y) x =
        capWeightSqrt eta R x *
          movingFrameHeatOp c (r - a)
            (rawSpatialDifferenceQuotient eta h (fun y =>
              (wholeLineBUCTrajectoryExtend hT Traj a).1 (y + c * a) -
                W.1 y)) x +
        (-p.χ) * (∫ s in a..r,
          capWeightSqrt eta R x *
            movingFrameHeatGradOp c (r - s)
              (rawSpatialDifferenceQuotient eta h (fun y =>
                wholeLineCauchyCoMovingFluxSource p c hM hT Traj s y -
                  wholeLineChemotaxisFlux p W.1 y)) x) +
        ∫ s in a..r,
          capWeightSqrt eta R x *
            movingFrameHeatOp c (r - s)
              (rawSpatialDifferenceQuotient eta h (fun y =>
                wholeLineCauchyCoMovingReactionSource p c hM hT Traj s y -
                  wholeLineCauchyShiftedReaction p W.1 y)) x := by
    intro x
    have hq : 0 < r - a := sub_pos.mpr har
    have haq : a + (r - a) ≤ T := by linarith
    have haT : a ∈ Set.Icc (0 : ℝ) T :=
      ⟨ha.le, (har.le.trans hrT)⟩
    have hrmem : r ∈ Set.Icc (0 : ℝ) T :=
      ⟨ha.le.trans har.le, hrT⟩
    have hCF (s : ℝ) :
        wholeLineCauchyCoMovingFluxSource p c hM hT Traj s =
          fun y => wholeLineChemotaxisFlux p
            (fun z => (wholeLineBUCTrajectoryExtend hT Traj s).1
              (z + c * s)) y := by
      simpa only using
        wholeLineCauchyCoMovingFluxSource_eq_genuineFlux_of_strip
          p c hM hT Traj hstrip s
    have hCR (s : ℝ) :
        wholeLineCauchyCoMovingReactionSource p c hM hT Traj s =
          fun y => wholeLineCauchyShiftedReaction p
            (fun z => (wholeLineBUCTrajectoryExtend hT Traj s).1
              (z + c * s)) y := by
      simpa only using
        wholeLineCauchyCoMovingReactionSource_eq_genuineReaction_of_strip
          p c hM hT Traj hstrip s
    have hw :=
      coMovingWavePerturbation_restart_capWeightedRawSpatialDQ_identity
        p hM hT u₀ hsmall ha hq haq hstrip hTW hbound hreg
          hD hFD hB hUd hUdd hUddcont hflux hfluxd hflux_has
          hfluxd_cont hreact hreact_cont (hgrad_int x) (hgrad_int (x + h))
          (eta := eta) (R := R) (c := c) (d := h) (x := x)
    dsimp only at hw
    rw [wholeLineBUCTrajectoryExtend_eq hT Traj haT,
      wholeLineBUCTrajectoryExtend_eq hT Traj hrmem]
    have hsimpa := hw; simp only [show a + (r - a) = r by ring, W,
      wholeLineTravelingWavePopulationBUC_apply, hCF, hCR] at hsimpa ⊢; exact hsimpa
  exact capWeightedCoMovingRawDQL2ProfileIcc_norm_le_restart_of_weighted_identity
    p hM hT hBrel hDU heta0 heta1 hh habs ha.le har hrT hX0 hF
      Traj hstrip W hWmem hWpos hbaseW hrelativeW hvalueW hrawW
      hrawEnergyW hvalueEnergyW hidentity
