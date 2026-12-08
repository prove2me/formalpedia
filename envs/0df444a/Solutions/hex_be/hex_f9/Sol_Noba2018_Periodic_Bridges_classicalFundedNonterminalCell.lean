-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalFundedNonterminalCell
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:59:53.40571+00:00
-- url     : https://prove2.me/submissions/cb6aef31-942e-40ae-a587-0fbd1edbd06f

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

private theorem at_le_rightLimit
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (s : ℝ≥0) : D s ω ≤ rightLimit D s ω := by
  letI : Nonempty (Ioi s) := ⟨⟨s + 1, by simp⟩⟩
  unfold rightLimit
  exact le_ciInf (fun u => hD.2.1 ω u.property.le)

private theorem rightLimit_le_later
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) {s t : ℝ≥0} (hst : s < t) :
    rightLimit D s ω ≤ D t ω := by
  unfold rightLimit
  exact ciInf_le ⟨D s ω, by
    rintro _ ⟨u, rfl⟩
    exact hD.2.1 ω u.property.le⟩ (⟨t, hst⟩ : Ioi s)

theorem solution
    (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ) (x : ℝ)
    (hD : IsAdmissible X x D) (ω : Ω) (s t : ℝ≥0) (hst : s ≤ t)
    (ht : t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω)
    (δ R q : ℝ) (hδ : 0 ≤ δ) (hR : x + δ + X.X t ω ≤ R)
    (w : ℝ → ℝ) (hw : Differentiable ℝ w)
    (hw' : ∀ z ∈ Icc 0 R, 1 ≤ deriv w z) :
    let a := rightLimit D s ω
    let b := rightLimit D t ω
    let pre := x + δ + X.X t ω - a
    let post := x + δ + X.X t ω - b
    0 ≤ a ∧ a ≤ b ∧ post ∈ Icc 0 R ∧ pre ∈ Icc 0 R ∧
      Real.exp (-(q * (t : ℝ))) * (b - a) ≤
        Real.exp (-(q * (t : ℝ))) * (w pre - w post) := by
  dsimp only
  have ha0 : 0 ≤ rightLimit D s ω := by
    calc
      0 = D 0 ω := (hD.1.1 ω).symm
      _ ≤ D s ω := hD.1.2.1 ω (by positivity)
      _ ≤ rightLimit D s ω := at_le_rightLimit D hD.1 ω s
  have hab : rightLimit D s ω ≤ rightLimit D t ω := by
    rcases eq_or_lt_of_le hst with rfl | hst'
    · exact le_rfl
    · exact (rightLimit_le_later D hD.1 ω hst').trans
        (at_le_rightLimit D hD.1 ω t)
  have hfund := hD.2 ω t ht
  change rightLimit D t ω - D t ω ≤ x + X.X t ω - D t ω at hfund
  have hpost0 : 0 ≤ x + δ + X.X t ω - rightLimit D t ω := by linarith
  have hpostpre : x + δ + X.X t ω - rightLimit D t ω ≤
      x + δ + X.X t ω - rightLimit D s ω := by linarith
  have hpreR : x + δ + X.X t ω - rightLimit D s ω ≤ R := by linarith
  have hpost : x + δ + X.X t ω - rightLimit D t ω ∈ Icc 0 R :=
    ⟨hpost0,hpostpre.trans hpreR⟩
  have hpre : x + δ + X.X t ω - rightLimit D s ω ∈ Icc 0 R :=
    ⟨hpost0.trans hpostpre,hpreR⟩
  have hsec := (convex_Icc 0 R).mul_sub_le_image_sub_of_le_deriv
    hw.continuous.continuousOn hw.differentiableOn
    (fun z hz => hw' z (interior_subset hz)) _ hpost _ hpre hpostpre
  refine ⟨ha0,hab,hpost,hpre,mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)⟩
  rw [one_mul] at hsec
  linarith


