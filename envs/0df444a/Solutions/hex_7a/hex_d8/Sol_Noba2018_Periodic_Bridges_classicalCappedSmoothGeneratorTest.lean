-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalCappedSmoothGeneratorTest
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:57:38.163986+00:00
-- url     : https://prove2.me/submissions/f49a2b38-97c2-4955-92b3-4dd7bed653e7

import Theorems.hex_e5.hex_87.Thm_Noba2018_Periodic_Bridges_classicalMonotoneSmoothUpperCap
import Theorems.hex_43.hex_19.Thm_Noba2018_Periodic_discounted_capped_transition_of_shift
import Theorems.hex_c3.hex_f9.Thm_Noba2018_Periodic_discounted_generator_continuous_on_smooth_local_band
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Metric AvramDividend.Classical Noba2018.Periodic Noba2018.Periodic.Bridges
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- Turn an unbounded smooth, nonnegative monotone test into a bounded
one without changing its local positive generator or unit gradient on the
chosen band. The smooth plateau identifies the actual transition with
the capped transition used by the available uniform expansion. -/
theorem solution
    (X : SpectrallyNegativeLevy P 𝓕) (g : ℝ → ℝ)
    (q a δ R : ℝ) (hq : 0 ≤ q) (ha : 0 < a) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hg : ContDiff ℝ 2 g) (hgM : Monotone g) (hg0 : ∀ t, 0 ≤ g t)
    (hz : ∀ t ≤ -a, g t = 0)
    (hg' : ∀ t ≥ 0, 1 ≤ deriv g t)
    (hΓg : ∀ t ≥ 0, Noba2018.Periodic.discountedGenerator X q g t ≤ 0) :
    ∃ (w G : ℝ → ℝ) (M : ℝ),
      ContDiff ℝ 2 w ∧ Monotone w ∧ (∀ t, 0 ≤ w t) ∧ (∀ z, ‖w z‖ ≤ M) ∧
      (∀ t ≤ R+δ, w t = g t) ∧
      (∀ t ∈ Icc 0 (R+δ), 1 ≤ deriv w t) ∧
      ContinuousOn G (Icc 0 (R+δ)) ∧ Measurable G ∧
      (∀ t ∈ Icc δ (R+δ), G t ≤ 0) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc 0 (R+δ),
        |Real.exp (-q*h) * (∫ η, w (z+X.X h.toNNReal η) ∂P) - w z - h*G z| ≤ h*ε := by
  let B := R+δ+1
  have hB : 0 < B := by dsimp [B]; linarith
  obtain ⟨c,hc,hcM,hcl,_,hcr⟩ := classicalMonotoneSmoothUpperCap B
  let w := fun t => g (c t)
  have hw : ContDiff ℝ 2 w := hg.comp hc
  have hwM : Monotone w := hgM.comp hcM
  have hw0 (t : ℝ) : 0 ≤ w t := hg0 _
  have hwPlateau (t : ℝ) : w (min t (B+1)) = w t := by simp only [w,← hcr]
  have hwBound (t : ℝ) : ‖w t‖ ≤ w (B+1) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hw0 _),← hwPlateau t]
    exact hwM (min_le_right _ _)
  have hwLeft (t : ℝ) (ht : t ≤ B) : w t = g t := by simp [w,hcl t ht]
  have hwZero (t : ℝ) (ht : t ≤ -a) : w t = 0 :=
    (hwLeft t (by linarith)).trans (hz t ht)
  have hBoth {x : ℝ} (hx : x < B) : w =ᶠ[𝓝 x] g := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact hwLeft y (show y < B from hy).le
  have hEqΓ (x : ℝ) (hx : x < B) :
      Noba2018.Periodic.discountedGenerator X q w x =
        Noba2018.Periodic.discountedGenerator X q g x := by
    unfold Noba2018.Periodic.discountedGenerator SpectrallyNegativeLevy.generator
    rw [(hBoth hx).deriv_eq,(hBoth hx).iteratedDeriv_eq 2,hwLeft x hx.le]
    congr 2
    apply setIntegral_congr_fun measurableSet_Iio
    intro z hz
    unfold SpectrallyNegativeLevy.generatorIntegrand
    rw [(hBoth hx).deriv_eq,hwLeft x hx.le,hwLeft (x+z) (by linarith [show z < 0 from hz])]
  let F := Noba2018.Periodic.discountedGenerator X q w
  have hF : ContinuousOn F (Icc 0 B) :=
    Noba2018.Periodic.discounted_generator_continuous_on_smooth_local_band X q a B ha hB.le w hw hwZero
  let G := (Icc (0 : ℝ) B).piecewise F (fun _ => 0)
  have hG (x : ℝ) (hx : x ∈ Icc 0 B) : G x = F x := by simp [G,hx]
  have hSub : Icc (0 : ℝ) (R+δ) ⊆ Icc 0 B := fun x hx =>
    ⟨hx.1,hx.2.trans (by dsimp [B]; linarith)⟩
  have hGC : ContinuousOn G (Icc 0 (R+δ)) :=
    (hF.mono hSub).congr (fun t ht => hG t (hSub ht))
  have hGM : Measurable G := hF.measurable_piecewise continuousOn_const measurableSet_Icc
  refine ⟨w,G,w (B+1),hw,hwM,hw0,hwBound,
    (fun t ht => hwLeft t (ht.trans (by dsimp [B]; linarith))),?_,hGC,hGM,?_,?_⟩
  · intro t ht
    rw [(hBoth (by dsimp [B]; linarith [ht.2])).deriv_eq]
    exact hg' t ht.1
  · intro t ht
    rw [hG t (hSub ⟨hδ.trans ht.1,ht.2⟩)]
    change Noba2018.Periodic.discountedGenerator X q w t ≤ 0
    rw [hEqΓ t (by dsimp [B]; linarith [ht.2])]
    exact hΓg t (hδ.trans ht.1)
  · intro ε hε
    filter_upwards [Noba2018.Periodic.discounted_capped_transition_of_shift
      X q a B hq ha hB w hw hwZero ε hε] with h hh
    intro z hz
    simpa only [hwPlateau,hG z (hSub hz),F,neg_mul] using hh z (hSub hz)
