-- Prove2me | solution 1 for Chemotaxis.Paper1.weightedMovingHeatGradientEta_history_local_prod_integrable
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:38:32.985618+00:00
-- url     : https://prove2.me/submissions/12700f32-8780-4c36-9cb4-c9895bfb8911

import Definitions.hex_e1.hex_6c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityHeatGradientL2
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- Kernel representative of the `L²` heat-gradient lift. -/
theorem weightedMovingHeatGradientL2CLM_kernel_coe_ae
    {eta c t : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    (((weightedMovingHeatGradientL2CLM eta c t ht) Z : WholeLineRealL2) :
        ℝ → ℝ) =ᵐ[volume]
      fun x => ∫ y : ℝ,
        weightedMovingHeatGradientKernel eta c t x y * Z y := by
  exact (weightedMovingHeatGradientSchurData eta c t ht).toL2Fun_coe_ae Z
/-- The `L²` lift has exactly the scalar heat-gradient representative. -/
theorem weightedMovingHeatGradientL2CLM_coe_ae
    {eta c t : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    (((weightedMovingHeatGradientL2CLM eta c t ht) Z : WholeLineRealL2) :
        ℝ → ℝ) =ᵐ[volume]
      weightedMovingHeatGradientEta eta c t (Z : ℝ → ℝ) := by
  have hrep := weightedMovingHeatGradientL2CLM_kernel_coe_ae
    (eta := eta) (c := c) ht Z
  filter_upwards [hrep] with x hx
  rw [hx]
  unfold weightedMovingHeatGradientKernel weightedMovingHeatGradientEta
  rw [show (fun y : ℝ => weightedMovingHeatGrowth eta c t *
      deriv (fun z : ℝ => heatKernel t z)
        (x + (c - 2 * eta) * t - y) * Z y) =
      fun y => weightedMovingHeatGrowth eta c t *
        (deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y) * Z y) by
    funext y
    ring]
  rw [integral_const_mul]
theorem weightedMovingHeatL2Gradient_of_pos
    {eta c r : ℝ} (hr : 0 < r) :
    weightedMovingHeatL2Gradient eta c r =
      weightedMovingHeatGradientL2CLM eta c r hr := by
  simp only [weightedMovingHeatL2Gradient, dif_pos hr]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The scalar weighted heat-gradient depends only on the almost-everywhere
class of its `L²` datum. -/
theorem weightedMovingHeatGradientEta_congr_ae
    {eta c t : ℝ} {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume] g) (x : ℝ) :
    weightedMovingHeatGradientEta eta c t f x =
      weightedMovingHeatGradientEta eta c t g x := by
  unfold weightedMovingHeatGradientEta
  congr 1
  apply integral_congr_ae
  filter_upwards [hfg] with y hy
  rw [hy]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Joint measurability of a scalar source passes through the moving
weighted heat-gradient kernel.  The global closed form of the Gaussian
derivative handles the totalized nonpositive-lag branch, so no exceptional
time slice has to be removed by hand. -/
theorem weightedMovingHeatGradientEta_history_stronglyMeasurable_of_joint_measurable
    {eta c tau : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    StronglyMeasurable
      (fun z : ℝ × ℝ =>
        weightedMovingHeatGradientEta eta c (tau - z.1) (f z.1) z.2) := by
  let raw : (ℝ × ℝ) × ℝ → ℝ := fun z =>
    deriv (fun w : ℝ => heatKernel (tau - z.1.1) w)
        (z.1.2 + (c - 2 * eta) * (tau - z.1.1) - z.2) *
      f z.1.1 z.2
  have hraw : StronglyMeasurable raw := by
    apply Measurable.stronglyMeasurable
    have hfraw : Measurable (fun z : (ℝ × ℝ) × ℝ =>
        f z.1.1 z.2) :=
      hf.comp (measurable_fst.fst.prodMk measurable_snd)
    dsimp only [raw]
    simp_rw [Chemotaxis.IntervalNeumannFullKernel.deriv_heatKernel_global]
    unfold heatKernel
    fun_prop
  have hint : StronglyMeasurable
      (fun z : ℝ × ℝ => ∫ y : ℝ, raw (z, y)) :=
    hraw.integral_prod_right'
  have hgrowth : Continuous (fun z : ℝ × ℝ =>
      weightedMovingHeatGrowth eta c (tau - z.1)) := by
    dsimp only [weightedMovingHeatGrowth]
    fun_prop
  have hprod := hgrowth.stronglyMeasurable.mul hint
  exact hprod
end Chemotaxis.Paper1
end
end

open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
open Chemotaxis

theorem solution
    {eta c a r : ℝ} (har : a ≤ r)
    {f : ℝ → ℝ → ℝ} {F : ℝ → WholeLineRealL2}
    (hFrep : ∀ q ∈ Set.Ioc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q))
    (hDint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Gradient eta c (r - q) (F q))
      volume a r)
    (hjoint : Measurable (Function.uncurry f)) :
    ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun z : ℝ × ℝ => A.indicator
          (weightedMovingHeatGradientEta eta c (r - z.1) (f z.1)) z.2)
        ((volume.restrict (Set.Ioc a r)).prod volume) := by
  intro A hA hAfin
  let mu : Measure ℝ := volume.restrict (Set.Ioc a r)
  let D : ℝ → WholeLineRealL2 := fun q =>
    weightedMovingHeatL2Gradient eta c (r - q) (F q)
  let g : ℝ × ℝ → ℝ := fun z => A.indicator
    (weightedMovingHeatGradientEta eta c (r - z.1) (f z.1)) z.2
  have hscalar : AEStronglyMeasurable
      (fun z : ℝ × ℝ =>
        weightedMovingHeatGradientEta eta c (r - z.1) (f z.1) z.2)
      (mu.prod volume) :=
    (weightedMovingHeatGradientEta_history_stronglyMeasurable_of_joint_measurable
      (eta := eta) (c := c) (tau := r) hjoint).aestronglyMeasurable
  have hgmeas : AEStronglyMeasurable g (mu.prod volume) := by
    have hpre : MeasurableSet {z : ℝ × ℝ | z.2 ∈ A} :=
      hA.preimage measurable_snd
    exact (hscalar.indicator hpre).congr (Eventually.of_forall fun z => by
      by_cases hz : z.2 ∈ A <;> simp [g, hz])
  have hDrep : ∀ᵐ q ∂mu,
      (((D q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedMovingHeatGradientEta eta c (r - q) (f q)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (Measure.ae_ne volume r).filter_mono ae_restrict_le] with q hq hqr
    have hlag : 0 < r - q := sub_pos.mpr (lt_of_le_of_ne hq.2 hqr)
    dsimp only [D]
    rw [weightedMovingHeatL2Gradient_of_pos hlag]
    exact (weightedMovingHeatGradientL2CLM_coe_ae hlag (F q)).trans
      (Eventually.of_forall fun x =>
        weightedMovingHeatGradientEta_congr_ae (hFrep q hq) x)
  have hsections : ∀ᵐ q ∂mu, Integrable (fun x => g (q, x)) volume := by
    filter_upwards [hDrep] with q hrep
    have hDon : IntegrableOn ((D q : WholeLineRealL2) : ℝ → ℝ) A
        volume :=
      integrableOn_Lp_of_measure_ne_top (D q)
        fact_one_le_two_ennreal.elim hAfin.ne
    have hDind : Integrable
        (A.indicator ((D q : WholeLineRealL2) : ℝ → ℝ)) volume :=
      (integrable_indicator_iff hA).2 hDon
    refine hDind.congr ?_
    filter_upwards [hrep] with x hx
    by_cases hxA : x ∈ A
    · simp [g, hxA, hx]
    · simp [g, hxA]
  let I : WholeLineRealL2 :=
    indicatorConstLp 2 hA hAfin.ne (1 : ℝ)
  have hDmu : Integrable D mu := by
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le har).mp hDint)
  have hmajor : Integrable (fun q => ‖I‖ * ‖D q‖) mu :=
    hDmu.norm.const_mul ‖I‖
  have hinnerMeas : AEStronglyMeasurable
      (fun q => ∫ x, ‖g (q, x)‖ ∂volume) mu :=
    hgmeas.norm.integral_prod_right'
  have hinnerBound : ∀ᵐ q ∂mu,
      (∫ x, ‖g (q, x)‖ ∂volume) ≤ ‖I‖ * ‖D q‖ := by
    filter_upwards [hDrep] with q hrep
    have hImem : MemLp (I : ℝ → ℝ) (ENNReal.ofReal (2 : ℝ)) volume := by
      simpa using Lp.memLp I
    have hDmem : MemLp (D q : ℝ → ℝ) (ENNReal.ofReal (2 : ℝ)) volume := by
      simpa using Lp.memLp (D q)
    have hholder := integral_mul_norm_le_Lp_mul_Lq
      (p := (2 : ℝ)) (q := (2 : ℝ)) (μ := volume)
      (f := (I : ℝ → ℝ))
      (g := ((D q : WholeLineRealL2) : ℝ → ℝ))
      Real.HolderConjugate.two_two hImem hDmem
    have hleft : (∫ x, ‖g (q, x)‖ ∂volume) =
        ∫ x, ‖(I : ℝ → ℝ) x‖ * ‖(D q : ℝ → ℝ) x‖ ∂volume := by
      apply integral_congr_ae
      filter_upwards [indicatorConstLp_coeFn
          (p := 2) (hs := hA) (hμs := hAfin.ne) (c := (1 : ℝ)), hrep]
        with x hIx hDx
      by_cases hxA : x ∈ A
      · have hIx' : (I : ℝ → ℝ) x = 1 := by
          simpa only [Set.indicator_of_mem hxA] using hIx
        rw [hDx, hIx']
        simp [g, hxA]
      · have hIx' : (I : ℝ → ℝ) x = 0 := by
          simpa only [I, Set.indicator_of_notMem hxA] using hIx
        rw [hIx']
        simp [g, hxA]
    rw [hleft]
    calc
      (∫ x, ‖(I : ℝ → ℝ) x‖ * ‖(D q : ℝ → ℝ) x‖ ∂volume) ≤
          (∫ x, ‖(I : ℝ → ℝ) x‖ ^ (2 : ℝ) ∂volume) ^
              (1 / (2 : ℝ)) *
            (∫ x, ‖(D q : ℝ → ℝ) x‖ ^ (2 : ℝ) ∂volume) ^
              (1 / (2 : ℝ)) := hholder
      _ = ‖I‖ * ‖D q‖ := by
        rw [show (∫ x, ‖(I : ℝ → ℝ) x‖ ^ (2 : ℝ) ∂volume) =
            ‖I‖ ^ 2 by
          simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using
            (wholeLineRealL2_norm_sq_eq_integral I).symm,
          show (∫ x, ‖(D q : ℝ → ℝ) x‖ ^ (2 : ℝ) ∂volume) =
            ‖D q‖ ^ 2 by
          simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using
            (wholeLineRealL2_norm_sq_eq_integral (D q)).symm,
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          Real.sqrt_sq (norm_nonneg I), Real.sqrt_sq (norm_nonneg (D q))]
  simpa only [mu, g] using (integrable_prod_iff hgmeas).2
    ⟨hsections, hmajor.mono' hinnerMeas (by
      filter_upwards [hinnerBound] with q hq
      rw [Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hq)⟩
