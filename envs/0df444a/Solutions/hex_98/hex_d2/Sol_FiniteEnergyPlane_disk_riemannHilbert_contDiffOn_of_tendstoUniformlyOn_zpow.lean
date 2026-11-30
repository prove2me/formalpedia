-- Prove2me | solution 1 for FiniteEnergyPlane.disk_riemannHilbert_contDiffOn_of_tendstoUniformlyOn_zpow
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T21:24:43.100622+00:00
-- url     : https://prove2.me/submissions/6995b8e4-6b33-4b17-b43d-8dbc1ffeaf49

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_b5.hex_23.Thm_FiniteEnergyPlane_disk_dbar_contDiffOn_ball_of_tendstoLocallyUniformlyOn
import Theorems.hex_82.hex_5e.Thm_FiniteEnergyPlane_disk_riemannHilbert_exists_angularDeriv_of_tendstoUniformlyOn
import Theorems.hex_fe.hex_a6.Thm_FiniteEnergyPlane_contDiffOn_closedBall_succ_of_fderiv_I_mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

lemma reggc_uniqueDiffOn : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1) (by
    rw [interior_closedBall 0 one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)

/-- The angular derivative at an interior point of differentiability. -/
lemma reggc_angular (k : ℤ) (v : ℂ → ℂ) (z u : ℂ) (hv : DifferentiableAt ℝ v z)
    (hu : HasDerivAt (fun α : ℝ => Complex.exp (-((k : ℂ) * α) * Complex.I) *
          v (Complex.exp ((α : ℂ) * Complex.I) * z)) u 0) :
    fderiv ℝ v z (Complex.I * z) = u + Complex.I * k * v z := by
  have hr : HasDerivAt (fun α : ℝ => (α : ℂ)) 1 0 := by
    simpa using HasDerivAt.ofReal_comp (hasDerivAt_id (0 : ℝ))
  have h1 : HasDerivAt (fun α : ℝ => Complex.exp (-((k : ℂ) * α) * Complex.I))
      (Complex.exp (-((k : ℂ) * ((0 : ℝ) : ℂ)) * Complex.I) * (-((k : ℂ) * 1) * Complex.I)) 0 :=
    HasDerivAt.cexp (HasDerivAt.mul_const (HasDerivAt.neg (HasDerivAt.const_mul (k : ℂ) hr))
      Complex.I)
  have h2 : HasDerivAt (fun α : ℝ => Complex.exp ((α : ℂ) * Complex.I) * z)
      (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (1 * Complex.I) * z) 0 :=
    HasDerivAt.mul_const (HasDerivAt.cexp (HasDerivAt.mul_const hr Complex.I)) z
  have h3 : HasDerivAt (fun α : ℝ => v (Complex.exp ((α : ℂ) * Complex.I) * z))
      (fderiv ℝ v z (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (1 * Complex.I) * z)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hv.hasFDerivAt h2 (by simp)
  have h4 := HasDerivAt.mul h1 h3
  have := HasDerivAt.unique hu h4
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul,
    mul_one] at this
  rw [this]; ring

theorem reggc_aux : ∀ m : ℕ, ∀ (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (k : ℤ) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ m f (closedBall 0 1)) (hf' : ContDiffOn ℝ ∞ f (ball 0 1))
    (w : ℕ → ℂ → ℂ) (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • ccwLoop 1 t ^ k)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoUniformlyOn w v atTop (closedBall 0 1)),
    ContDiffOn ℝ m v (closedBall 0 1) := by
  intro m
  induction m with
  | zero =>
    intro A hA k p hp f hf hf' w hw hbd hres v hv
    have : ContinuousOn v (closedBall 0 1) :=
      hv.continuousOn (Filter.Eventually.frequently
        (Filter.Eventually.of_forall fun n => (hw n).continuousOn))
    simpa using this
  | succ m ih =>
    intro A hA k p hp f hf hf' w hw hbd hres v hv
    have hfm : ContDiffOn ℝ m f (closedBall 0 1) := hf.of_le (by exact_mod_cast Nat.le_succ m)
    have hf1 : ContDiffOn ℝ 1 f (closedBall 0 1) :=
      hf.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    have hvm := ih A hA k p hp f hfm hf' w hw hbd hres v hv
    obtain ⟨hvb, heq⟩ := disk_dbar_contDiffOn_ball_of_tendstoLocallyUniformlyOn A
      (hA.mono ball_subset_closedBall) p hp f hf' w (fun n => (hw n).mono ball_subset_closedBall)
      hres v (hv.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
    obtain ⟨u, hu, hud, w', hw', hbd', hres', hu'⟩ :=
      disk_riemannHilbert_exists_angularDeriv_of_tendstoUniformlyOn A hA k p hp f hf1 hf' w hw hbd
        hres v hv
    have huniq := reggc_uniqueDiffOn
    have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by push_cast; rfl
    have hfd : ContDiffOn ℝ m (fderivWithin ℝ f (closedBall 0 1)) (closedBall 0 1) := by
      rw [hcast] at hf
      exact ((contDiffOn_succ_iff_fderivWithin huniq).1 hf).2.2
    have hAd : ContDiffOn ℝ m (fderivWithin ℝ A (closedBall 0 1)) (closedBall 0 1) :=
      hA.fderivWithin huniq (by exact_mod_cast le_top)
    have hAm : ContDiffOn ℝ m A (closedBall 0 1) := hA.of_le (by exact_mod_cast le_top)
    have hIz : ContDiffOn ℝ m (fun z : ℂ => Complex.I * z) (closedBall 0 1) :=
      contDiffOn_const.mul contDiffOn_id
    have hF : ContDiffOn ℝ m (fun ζ => fderivWithin ℝ f (closedBall 0 1) ζ (Complex.I * ζ) -
              Complex.I * ((k : ℂ) + 1) * (f ζ - A ζ (v ζ)) -
              fderivWithin ℝ A (closedBall 0 1) ζ (Complex.I * ζ) (v ζ) -
              A ζ (Complex.I * (k : ℂ) * v ζ)) (closedBall 0 1) := by
      refine (((hfd.clm_apply hIz).sub (contDiffOn_const.mul (hfm.sub (hAm.clm_apply hvm)))).sub
        ((hAd.clm_apply hIz).clm_apply hvm)).sub (hAm.clm_apply (contDiffOn_const.mul hvm))
    have hF' : ContDiffOn ℝ ∞ (fun ζ => fderivWithin ℝ f (closedBall 0 1) ζ (Complex.I * ζ) -
              Complex.I * ((k : ℂ) + 1) * (f ζ - A ζ (v ζ)) -
              fderivWithin ℝ A (closedBall 0 1) ζ (Complex.I * ζ) (v ζ) -
              A ζ (Complex.I * (k : ℂ) * v ζ)) (ball 0 1) := by
      have hAb : ContDiffOn ℝ ∞ A (ball 0 1) := hA.mono ball_subset_closedBall
      have hfdb : ContDiffOn ℝ ∞ (fderiv ℝ f) (ball 0 1) :=
        hf'.fderiv_of_isOpen isOpen_ball (by simp)
      have hAdb : ContDiffOn ℝ ∞ (fderiv ℝ A) (ball 0 1) :=
        hAb.fderiv_of_isOpen isOpen_ball (by simp)
      have hIzb : ContDiffOn ℝ ∞ (fun z : ℂ => Complex.I * z) (ball 0 1) :=
        contDiffOn_const.mul contDiffOn_id
      have : ContDiffOn ℝ ∞ (fun ζ => fderiv ℝ f ζ (Complex.I * ζ) -
              Complex.I * ((k : ℂ) + 1) * (f ζ - A ζ (v ζ)) -
              fderiv ℝ A ζ (Complex.I * ζ) (v ζ) -
              A ζ (Complex.I * (k : ℂ) * v ζ)) (ball 0 1) := (((hfdb.clm_apply hIzb).sub (contDiffOn_const.mul (hf'.sub (hAb.clm_apply hvb)))).sub
        ((hAdb.clm_apply hIzb).clm_apply hvb)).sub (hAb.clm_apply (contDiffOn_const.mul hvb))
      refine this.congr (fun ζ hζ => ?_)
      have hn : closedBall (0 : ℂ) 1 ∈ 𝓝 ζ :=
        mem_of_superset (isOpen_ball.mem_nhds hζ) ball_subset_closedBall
      simp only [fderivWithin_of_mem_nhds hn]
    have hum := ih A hA k p hp _ hF hF' w' hw' hbd' hres' u hu'
    refine contDiffOn_closedBall_succ_of_fderiv_I_mul m v (fun z => u z + Complex.I * k * v z)
      (fun z => f z - A z (v z)) hvm.continuousOn hvb (hum.add (contDiffOn_const.mul hvm))
      (hfm.sub (hAm.clm_apply hvm)) (fun z hz => ?_) (fun z hz => ?_)
    · have hdz : DifferentiableAt ℝ v z :=
        (hvb.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
      exact reggc_angular k v z (u z) hdz (hud z (ball_subset_closedBall hz))
    · have := heq z hz
      rw [← this]; ring

theorem disk_riemannHilbert_contDiffOn_of_tendstoUniformlyOn_zpow_aux (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (k : ℤ) (p : ℝ) (hp : 2 < p) (m : ℕ) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ m f (closedBall 0 1)) (hf' : ContDiffOn ℝ ∞ f (ball 0 1))
    (w : ℕ → ℂ → ℂ) (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • ccwLoop 1 t ^ k)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoUniformlyOn w v atTop (closedBall 0 1)) :
    ContDiffOn ℝ m v (closedBall 0 1) :=
  reggc_aux m A hA k p hp f hf hf' w hw hbd hres v hv

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (k : ℤ) (p : ℝ) (hp : 2 < p) (m : ℕ) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ m f (closedBall 0 1)) (hf' : ContDiffOn ℝ ∞ f (ball 0 1))
    (w : ℕ → ℂ → ℂ) (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • ccwLoop 1 t ^ k)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoUniformlyOn w v atTop (closedBall 0 1)) :
    ContDiffOn ℝ m v (closedBall 0 1) :=
  disk_riemannHilbert_contDiffOn_of_tendstoUniformlyOn_zpow_aux A hA k p hp m f hf hf' w hw hbd hres v hv
