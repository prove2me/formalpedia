-- Prove2me | solution 1 for Noba2018.Periodic.classical_candidate_generator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:58:09.831885+00:00
-- url     : https://prove2.me/submissions/c9bd0fec-406d-4508-ae38-1c25550dc1c6

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_f3.hex_46.Thm_Noba2018_Periodic_remark3_2
import Theorems.hex_82.hex_30.Thm_Noba2018_Periodic_Bridges_classicalScaleDerivativePositiveFromMixture
import Theorems.hex_11.hex_60.Thm_Noba2018_Periodic_Bridges_classicalBarrierMinimalSlope
import Theorems.hex_66.hex_93.Thm_Noba2018_Periodic_Bridges_classicalCandidateC2FromScale
import Theorems.hex_dd.hex_31.Thm_Noba2018_Periodic_Bridges_classicalCandidateGeneratorFromHarmonic
import Theorems.hex_7f.hex_bd.Thm_Noba2018_Periodic_Bridges_actualScaleHarmonicNoStanding
import Theorems.hex_1e.hex_f4.Thm_Noba2018_Periodic_Bridges_standingOfDensityFiniteMean
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    cstar W < ⊤ ∧
    (0 < L.σ ∨ L.BoundedVariation ∨ ContDiffOn ℝ 2 (vcstar W) (Ioi 0)) ∧
    (∀ x > classicalBarrier W, L.GeneratorIntegrable (vcstar W) x ∧
      discountedGenerator L q (vcstar W) x ≤ 0) ∧
    (Integrable (L.X 1) P → L.Standing) := by
  obtain ⟨_,_,hWreg,_,hZero,_,hCFin,_,hPos2⟩ :=
    Noba2018.Periodic.remark3_2 L hL q r hq hr W V hW hV hcm
  obtain ⟨hGrad,hZeroPos⟩ := Noba2018.Periodic.Bridges.classicalScaleDerivativePositiveFromMixture
    L hL q hq W hW hcm
  have hWinfty : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W (Ioi 0) := hWreg.of_le le_top
  have hR := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 hWinfty
  have hW1 (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ W t :=
    (hR.1 t ht).differentiableAt (Ioi_mem_nhds ht)
  have hD (t : ℝ) (ht : 0 < t) : HasDerivAt (deriv W) (iteratedDeriv 2 W t) t := by
    have H := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 hR.2
    rw [show iteratedDeriv 2 W = deriv (deriv W) by
      simpa only [iteratedDeriv_one] using (iteratedDeriv_succ (n := 1) (f := W))]
    exact ((H.1 t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  obtain ⟨⟨d,hd,hFit,hGradMin⟩,hM⟩ :=
    Noba2018.Periodic.Bridges.classicalBarrierMinimalSlope W hCFin hR.2.continuousOn hD
      hPos2 hGrad hZeroPos
  have hC2 := Noba2018.Periodic.Bridges.classicalCandidateC2FromScale W hWreg hGrad
  have hν : L.ν ≪ volume := by
    obtain ⟨f,hf,_⟩ := hcm
    rw [hf.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hH := Noba2018.Periodic.Bridges.actualScaleHarmonicNoStanding L hL q hq W hW
    hν (hWreg.of_le (by simp))
  refine ⟨hCFin,Or.inr (Or.inr hC2),
    Noba2018.Periodic.Bridges.classicalCandidateGeneratorFromHarmonic L q hq.le W hW
      d hd hFit hGradMin hW1 (fun t ht => (hPos2 t ht).le) hM hH,?_⟩
  exact Noba2018.Periodic.Bridges.standingOfDensityFiniteMean L hL hcm
