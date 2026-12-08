-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalFrozenPaidMonoCapV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:45:30.006105+00:00
-- url     : https://prove2.me/submissions/98be91b9-08df-4136-a5ff-c73756afa86c

import Definitions.hex_cf.hex_e8.Def_Noba2018_Periodic_classicalFrozenPaid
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

/-- Actual frozen payouts are monotone and are bounded by the chosen
uncontrolled band, even when the last reserve has a large negative jump. -/
theorem solution
    (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ) (x B : ℝ)
    (hD : IsAdmissible X x D) (ω : Ω) (θ : ℝ≥0)
    (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hB : ∀ t ≤ θ, x + X.X t ω ≤ B) :
    Monotone (classicalFrozenPaid X D x ω θ) ∧
      ∀ t, 0 ≤ classicalFrozenPaid X D x ω θ t ∧
        classicalFrozenPaid X D x ω θ t ≤ B := by
  let endpoint := if θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω
    then rightLimit D θ ω else D θ ω
  have hD0 (t : ℝ≥0) : 0 ≤ D t ω := by
    simpa [hD.1.1 ω] using hD.1.2.1 ω (show (0 : ℝ≥0) ≤ t by positivity)
  have hbefore (t : ℝ≥0) (ht : t < θ) :
      0 ≤ rightLimit D t ω ∧ rightLimit D t ω ≤ B := by
    have hh := hD.2 ω t
      (Or.inr ((ENNReal.coe_lt_coe.mpr ht).trans_le hθ))
    change rightLimit D t ω - D t ω ≤ x + X.X t ω - D t ω at hh
    exact ⟨(hD0 t).trans (at_le_rightLimit D hD.1 ω t),
      (by linarith [hB t ht.le])⟩
  have hEnd : 0 ≤ endpoint ∧ endpoint ≤ B := by
    dsimp only [endpoint]
    split_ifs with h
    · have hfund := hD.2 ω θ h
      change rightLimit D θ ω - D θ ω ≤ x + X.X θ ω - D θ ω at hfund
      exact ⟨(hD0 θ).trans (at_le_rightLimit D hD.1 ω θ),
        (by linarith [hB θ le_rfl])⟩
    · have hp : (0 : ℝ≥0) < θ := pos_of_ne_zero (fun hh => h (Or.inl hh))
      haveI : (𝓝[<] θ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hp⟩
      have hleft : Tendsto (fun s : ℝ≥0 => D s ω) (𝓝[<] θ) (𝓝 (D θ ω)) :=
        (hD.1.2.2.1 ω θ).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
      refine ⟨hD0 θ,le_of_tendsto hleft ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (at_le_rightLimit D hD.1 ω s).trans (hbefore s hs).2
  have hEndD : D θ ω ≤ endpoint := by
    dsimp only [endpoint]
    split_ifs
    · exact at_le_rightLimit D hD.1 ω θ
    · exact le_rfl
  change Monotone (fun t => if t < θ then rightLimit D t ω else endpoint) ∧ _
  refine ⟨?_,?_⟩
  · intro s t hst
    change (if s < θ then rightLimit D s ω else endpoint) ≤
      (if t < θ then rightLimit D t ω else endpoint)
    by_cases ht : t < θ
    · rw [if_pos (hst.trans_lt ht),if_pos ht]
      rcases eq_or_lt_of_le hst with rfl | hs
      · exact le_rfl
      · exact (rightLimit_le_later D hD.1 ω hs).trans
          (at_le_rightLimit D hD.1 ω t)
    · rw [if_neg ht]
      split_ifs with hs
      · exact (rightLimit_le_later D hD.1 ω hs).trans hEndD
      · exact le_rfl
  · intro t
    change 0 ≤ (if t < θ then rightLimit D t ω else endpoint) ∧
      (if t < θ then rightLimit D t ω else endpoint) ≤ B
    split_ifs with ht
    · exact hbefore t ht
    · exact hEnd



