-- Prove2me | solution 1 for FiniteEnergyPlane.disk_dbar_contDiffOn_ball_of_tendstoLocallyUniformlyOn
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T22:02:47.59336+00:00
-- url     : https://prove2.me/submissions/a32f30fc-a3a6-4fff-baa3-9ae04cf447e1

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_17.hex_44.Thm_FiniteEnergyPlane_disk_dbar_exists_weakPartials_ball_of_tendstoLocallyUniformlyOn
import Theorems.hex_22.hex_10.Thm_JHolomorphic_contDiffOn_of_hasWeakPartialsOn_of_add_add_eq_zero
import Theorems.hex_b3.hex_a7.Thm_JHolomorphic_HasWeakPartialsOn_ae_eq
import Theorems.hex_a0.hex_f9.Thm_JHolomorphic_HasWeakPartialsOn_of_contDiffOn
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology JHolomorphic
open scoped ContDiff ENNReal NNReal Real

theorem disk_dbar_contDiffOn_ball_of_tendstoLocallyUniformlyOn_aux (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (ball 0 1)) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (ball 0 1)) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (ball 0 1))
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoLocallyUniformlyOn w v atTop (ball 0 1)) :
    ContDiffOn ℝ ∞ v (ball 0 1) ∧
      ∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + A ζ (v ζ) = f ζ := by
  have hw1 : ∀ n, ContDiffOn ℝ 1 (w n) (ball 0 1) := fun n =>
    (hw n).of_le (by exact_mod_cast le_top)
  have hvc : ContinuousOn v (ball 0 1) :=
    hv.continuousOn (Eventually.of_forall fun n => (hw n).continuousOn).frequently
  have hloc : ∀ r : ℝ, 0 < r → r < 1 → ContDiffOn ℝ ∞ v (ball 0 r) ∧
      ∀ ζ ∈ ball (0 : ℂ) r, ds v ζ + Complex.I * dt v ζ + A ζ (v ζ) = f ζ := by
    intro r hr0 hr1
    obtain ⟨vs, vt, hW, hvs, hvt, heq⟩ :=
      disk_dbar_exists_weakPartials_ball_of_tendstoLocallyUniformlyOn A hA.continuousOn p hp f
        hf.continuousOn w hw1 hres v hv r hr1
    have hrB : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr1.le
    -- a cutoff equal to `1` on `ball 0 r`, supported in `ball 0 1`
    let χ : ContDiffBump (0 : ℂ) := ⟨(r + 1) / 2, (r + 3) / 4, by linarith, by linarith⟩
    have hχB : tsupport χ ⊆ ball 0 1 := by
      rw [χ.tsupport_eq]; exact closedBall_subset_ball (by show (r + 3) / 4 < 1; linarith)
    have hχ1 : ∀ z ∈ ball (0 : ℂ) r, χ z = 1 := fun z hz =>
      χ.one_of_mem_closedBall (show z ∈ closedBall (0 : ℂ) ((r + 1) / 2) from
        ball_subset_closedBall (ball_subset_ball (by linarith) hz))
    have hcut : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℂ → F),
        ContDiffOn ℝ ∞ g (ball 0 1) → ContDiff ℝ ∞ (fun z => χ z • g z) := by
      intro F _ _ g hg
      rw [contDiff_iff_contDiffAt]; intro z
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · exact χ.contDiff.contDiffAt.smul (hg.contDiffAt (isOpen_ball.mem_nhds hz))
      · have : z ∉ tsupport (fun z => χ z • g z) := fun h =>
          hz (hχB ((tsupport_smul_subset_left _ _) h))
        exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
          (notMem_tsupport_iff_eventuallyEq.1 this)
    obtain ⟨m, hm_def⟩ : ∃ m : ℂ → ℂ → ℂ, m = fun z y => (χ z • A z) y - χ z • f z := ⟨_, rfl⟩
    have hm : ContDiff ℝ ∞ (fun x : ℂ × ℂ => m x.1 x.2) := by
      rw [hm_def]
      exact (((hcut A hA).comp contDiff_fst).clm_apply contDiff_snd).sub
        ((hcut f hf).comp contDiff_fst)
    have hJ : ∀ y : ℂ, (Complex.I • ContinuousLinearMap.id ℝ ℂ)
        ((Complex.I • ContinuousLinearMap.id ℝ ℂ) y) = -y := fun y => by
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [← mul_assoc, Complex.I_mul_I]; ring
    have hsm : ContDiffOn ℝ ∞ v (ball 0 r) := by
      refine contDiffOn_of_hasWeakPartialsOn_of_add_add_eq_zero
        (Complex.I • ContinuousLinearMap.id ℝ ℂ) hJ m hm p hp (ball 0 r) isOpen_ball v vs vt
        (hvc.mono hrB) hW (fun K hK _ => ⟨hvs.mono_measure (Measure.restrict_mono hK le_rfl),
          hvt.mono_measure (Measure.restrict_mono hK le_rfl)⟩) ?_
      filter_upwards [heq, ae_restrict_mem measurableSet_ball] with z hz hzr
      rw [hm_def]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        hχ1 z hzr, one_smul]
      rw [← hz]; ring
    refine ⟨hsm, ?_⟩
    have hsm1 : ContDiffOn ℝ 1 v (ball 0 r) := hsm.of_le (by exact_mod_cast le_top)
    have hcl := HasWeakPartialsOn.of_contDiffOn isOpen_ball hsm1
    have hfd : ContinuousOn (fderiv ℝ v) (ball 0 r) :=
      hsm1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
    have hfin : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) r)) := by
      refine ⟨?_⟩; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hvsi : IntegrableOn vs (ball 0 r) := hvs.integrable hp1
    have hvti : IntegrableOn vt (ball 0 r) := hvt.integrable hp1
    have hae := HasWeakPartialsOn.ae_eq isOpen_ball hcl hW (fun K hK hKc =>
      ⟨((hfd.clm_apply continuousOn_const).mono hK).integrableOn_compact hKc,
        ((hfd.clm_apply continuousOn_const).mono hK).integrableOn_compact hKc,
        hvsi.mono_set hK, hvti.mono_set hK⟩)
    have hcont1 : ContinuousOn (fun ζ => ds v ζ + Complex.I * dt v ζ + A ζ (v ζ)) (ball 0 r) :=
      ((hfd.clm_apply continuousOn_const).add
        (continuousOn_const.mul (hfd.clm_apply continuousOn_const))).add
          ((hA.continuousOn.mono hrB).clm_apply (hvc.mono hrB))
    have hEq := Measure.eqOn_open_of_ae_eq (μ := volume) (U := ball (0 : ℂ) r)
      (f := fun ζ => ds v ζ + Complex.I * dt v ζ + A ζ (v ζ)) (g := f) ?_ isOpen_ball hcont1
      (hf.continuousOn.mono hrB)
    · exact fun ζ hζ => hEq hζ
    filter_upwards [hae, heq] with z hz1 hz2
    simp only [ds, dt]
    rw [hz1.1, hz1.2]; exact hz2
  refine ⟨contDiffOn_of_locally_contDiffOn fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · have hζ' : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
    refine ⟨ball 0 ((‖ζ‖ + 1) / 2), isOpen_ball, mem_ball_zero_iff.2 (by linarith), ?_⟩
    exact (hloc _ (by positivity) (by linarith)).1.mono Set.inter_subset_right
  · have hζ' : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
    exact (hloc ((‖ζ‖ + 1) / 2) (by positivity) (by linarith)).2 ζ
      (mem_ball_zero_iff.2 (by linarith))

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (ball 0 1)) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (ball 0 1)) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (ball 0 1))
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoLocallyUniformlyOn w v atTop (ball 0 1)) :
    ContDiffOn ℝ ∞ v (ball 0 1) ∧
      ∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + A ζ (v ζ) = f ζ :=
  disk_dbar_contDiffOn_ball_of_tendstoLocallyUniformlyOn_aux A hA p hp f hf w hw hres v hv
