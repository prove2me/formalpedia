-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_exponent_atTop
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T23:58:34.820154+00:00
-- url     : https://prove2.me/submissions/6f5cb9a0-86bd-4b8b-b358-22ad0f3a42bc

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch08
open Kyprianou.Ch08.StageB

namespace Cap7A

/-- **Dense transfer of antitonicity.**

If a path `f : ℝ≥0 → ℝ` is right-continuous and is antitone when restricted to the *rational*
times, then `f` is antitone everywhere.

Indeed, suppose `f a < f b` with `a ≤ b`.  Right-continuity at `a` produces a rational time
`q` just to the right of `a` (and to the left of `b`) whose value is still below
`f a + (f b - f a)/3`, and right-continuity at `b` produces a rational time `r` just to the
right of `b` whose value is above `f b - (f b - f a)/3`.  Since `q < r`, the hypothesis
`hrat` is violated. -/
lemma antitone_of_rat_antitone
    (f : ℝ≥0 → ℝ)
    (hrc : ∀ t : ℝ≥0, ContinuousWithinAt f (Ici t) t)
    (hrat : ∀ (q r : ℚ) (hq : (0:ℝ) ≤ (q:ℝ)) (hr : (0:ℝ) ≤ (r:ℝ)) (hqr : (q:ℝ) < (r:ℝ)),
            f (NNReal.mk (q:ℝ) hq) ≥ f (NNReal.mk (r:ℝ) hr)) :
    Antitone f := by
  intro a b hab
  by_contra hcon
  have hvlt : f a < f b := lt_of_not_ge hcon
  have hne : a ≠ b := by
    intro h
    subst h
    exact lt_irrefl _ hvlt
  have htlt : a < b := lt_of_le_of_ne hab hne
  have hεpos : 0 < (f b - f a) / 3 := by positivity
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hrc a) ((f b - f a) / 3) hεpos
  obtain ⟨δ', hδ'pos, hδ'⟩ := Metric.continuousWithinAt_iff.mp (hrc b) ((f b - f a) / 3) hεpos
  -- `Metric.continuousWithinAt_iff` produces a real-valued radius `δ > 0`
  have hδpos' : (0:ℝ) < δ := hδpos
  have hδ'pos' : (0:ℝ) < δ' := hδ'pos
  have ha0 : (0:ℝ) ≤ (a:ℝ) := NNReal.zero_le_coe
  have hb0 : (0:ℝ) ≤ (b:ℝ) := NNReal.zero_le_coe
  -- a rational time `q` strictly between `a` and `min b (a + δ)`
  have hmin : (a:ℝ) < min ((b:ℝ)) ((a:ℝ) + (δ:ℝ)) := by
    refine lt_min (NNReal.coe_lt_coe.mpr htlt) (lt_add_of_pos_right (a:ℝ) hδpos')
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hmin
  have hq0 : (0:ℝ) ≤ (q:ℝ) := le_trans ha0 (le_of_lt hq1)
  have hqval : (NNReal.mk (q:ℝ) hq0 : ℝ) = (q:ℝ) := NNReal.coe_mk _ _
  have hqa : a ≤ NNReal.mk (q:ℝ) hq0 := by
    have hqale : (a:ℝ) ≤ (NNReal.mk (q:ℝ) hq0 : ℝ) := by
      rw [hqval]
      exact le_of_lt hq1
    exact NNReal.coe_le_coe.mp hqale
  have hdist : dist (NNReal.mk (q:ℝ) hq0) a < δ := by
    have hqdist : dist (q:ℝ) (a:ℝ) < δ := by
      rw [Real.dist_eq]
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hq1))]
      have hqlt' : (q:ℝ) < (a:ℝ) + (δ:ℝ) := lt_of_lt_of_le hq2 (min_le_right _ _)
      linarith
    exact hqdist
  have h1 : dist (f (NNReal.mk (q:ℝ) hq0)) (f a) < (f b - f a) / 3 := hδ hqa hdist
  have hqa' : f (NNReal.mk (q:ℝ) hq0) < f a + (f b - f a) / 3 := by
    have habs := abs_lt.mp h1
    linarith
  -- a rational time `r` strictly between `b` and `b + δ'`
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right (b:ℝ) hδ'pos')
  have hr0 : (0:ℝ) ≤ (r:ℝ) := le_trans hb0 (le_of_lt hr1)
  have hrval : (NNReal.mk (r:ℝ) hr0 : ℝ) = (r:ℝ) := NNReal.coe_mk _ _
  have hrb : b ≤ NNReal.mk (r:ℝ) hr0 := by
    have hrble : (b:ℝ) ≤ (NNReal.mk (r:ℝ) hr0 : ℝ) := by
      rw [hrval]
      exact le_of_lt hr1
    exact NNReal.coe_le_coe.mp hrble
  have hdist2 : dist (NNReal.mk (r:ℝ) hr0) b < δ' := by
    have hrdist : dist (r:ℝ) (b:ℝ) < δ' := by
      rw [Real.dist_eq]
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hr1))]
      linarith
    exact hrdist
  have h2 : dist (f (NNReal.mk (r:ℝ) hr0)) (f b) < (f b - f a) / 3 := hδ' hrb hdist2
  have hrb' : f b - (f b - f a) / 3 < f (NNReal.mk (r:ℝ) hr0) := by
    have habs := abs_lt.mp h2
    linarith
  have hlt' : f (NNReal.mk (q:ℝ) hq0) < f (NNReal.mk (r:ℝ) hr0) := by linarith
  have hqr : (q:ℝ) < (r:ℝ) :=
    lt_trans (lt_of_lt_of_le hq2 (min_le_left _ _)) hr1
  exact False.elim ((not_le_of_gt hlt') (hrat q r hq0 hr0 hqr))

/-- The path of a spectrally negative model is antitone on the rational times, as a property
of `ω`. -/
def RatAnti {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ω : Ω) (qr : ℚ × ℚ) : Prop :=
  ∀ (hq : (0:ℝ) ≤ (qr.1:ℝ)) (hr : (0:ℝ) ≤ (qr.2:ℝ)) (hqr : (qr.1:ℝ) < (qr.2:ℝ)),
    D.X (NNReal.mk (qr.1:ℝ) hq) ω ≥ D.X (NNReal.mk (qr.2:ℝ) hr) ω

end Cap7A

/-- **Source Laplace exponent grows to infinity.**

For a spectrally negative model whose paths are not almost surely antitone, the Laplace
exponent of the model tends to `+∞` as the real parameter tends to `+∞`.

Proof.  The model hypothesis `excludesNegativeSubordinator` says that the paths are *not*
almost surely antitone.  By the dense-transfer lemma, antitonicity is detected on the
countable family of rational time pairs; hence there are rational times `q < r` at which the
path rises on a set of positive measure.  Stationary increments then transfer that rise to
the increment over the lag `r - q`, so the event "the increment over the lag is positive"
has positive probability, and therefore it also has positive probability to exceed some
fixed threshold `ε > 0`.  The Laplace identity, which reads the Laplace exponent as the
logarithm of the Laplace transform of the increment divided by the lag, combined with the
lower bound of that transform by `exp (β ε)` times the probability of the threshold event,
gives a lower bound on `ψ β` that grows linearly in `β`; hence `ψ β` diverges as `β` tends
to `+∞`. -/
theorem solution : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ),
  IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
  Tendsto ψ atTop atTop := by
  intro Ω instΩ P instP D ψ hLap
  -- (1) The Laplace identity, read off the hypothesis.
  have hLap' : ∀ (β : ℝ) (t : ℝ≥0), 0 ≤ β → 0 < t →
      Integrable (fun ω => Real.exp (β * D.X t ω)) P ∧
      ψ β = Real.log (∫ ω, Real.exp (β * D.X t ω) ∂P) / (t : ℝ) := by
    intro β t hβ ht
    exact hLap β t hβ ht
  -- (2) The paths are almost everywhere measurable.
  have haem : ∀ t : ℝ≥0, AEMeasurable (D.X t) P := by
    intro t
    have hid := D.levy.stationary_increments (0 : ℝ≥0) t
    have h2 : AEMeasurable (fun ω => D.X t ω - D.X (0 : ℝ≥0) ω) P := hid.aemeasurable_snd
    rw [D.levy.start_zero] at h2
    simpa using h2
  -- (3) KEY STEP: some rational pair of times witnesses a rise on a set of positive measure.
  have hkey : ∃ (q r : ℚ) (hq : (0:ℝ) ≤ (q:ℝ)) (hr : (0:ℝ) ≤ (r:ℝ)) (hqr : (q:ℝ) < (r:ℝ)),
      ¬ (∀ᵐ ω ∂P, D.X (NNReal.mk (q:ℝ) hq) ω ≥ D.X (NNReal.mk (r:ℝ) hr) ω) := by
    by_contra hcon
    have hall : ∀ (q r : ℚ) (hq : (0:ℝ) ≤ (q:ℝ)) (hr : (0:ℝ) ≤ (r:ℝ)) (hqr : (q:ℝ) < (r:ℝ)),
        (∀ᵐ ω ∂P, D.X (NNReal.mk (q:ℝ) hq) ω ≥ D.X (NNReal.mk (r:ℝ) hr) ω) := by
      intro q r hq hr hqr
      by_contra hc
      exact hcon ⟨q, r, hq, hr, hqr, hc⟩
    -- the countable conjunction over all rational pairs
    have hconj : (∀ᵐ ω ∂P, ∀ qr : ℚ × ℚ, Cap7A.RatAnti D ω qr) := by
      refine ae_all_iff.mpr ?_
      intro qr
      by_cases hq : (0:ℝ) ≤ (qr.1:ℝ)
      · by_cases hr : (0:ℝ) ≤ (qr.2:ℝ)
        · by_cases hqr : (qr.1:ℝ) < (qr.2:ℝ)
          · filter_upwards [hall qr.1 qr.2 hq hr hqr] with ω hω
            intro hq' hr' hqr'
            exact hω
          · filter_upwards [] with ω
            intro hq' hr' hqr'
            exact absurd hqr' hqr
        · filter_upwards [] with ω
          intro hq' hr' hqr'
          exact absurd hr' hr
      · filter_upwards [] with ω
        intro hq' hr' hqr'
        exact absurd hq' hq
    -- the paths are càdlàg almost everywhere, hence right-continuous
    have hcad : (∀ᵐ ω ∂P, ProbabilityTheory.IsCadlag (fun t : ℝ≥0 => D.X t ω)) :=
      D.levy.cadlag_ae
    -- so the paths are antitone almost everywhere, contradicting the model hypothesis
    have hanti : (∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 => D.X t ω)) := by
      filter_upwards [hconj, hcad] with ω hω hcadω
      exact Cap7A.antitone_of_rat_antitone _ (fun t => (hcadω t).1)
        (fun q r hq hr hqr => hω (q, r) hq hr hqr)
    exact D.excludesNegativeSubordinator hanti
  obtain ⟨q, r, hq, hr, hqr, hnot⟩ := hkey
  -- (4) The rise occurs on a set of positive measure.
  have hpos : P {ω | ¬ (D.X (NNReal.mk (q:ℝ) hq) ω ≥ D.X (NNReal.mk (r:ℝ) hr) ω)} ≠ 0 := by
    by_contra hc
    have hae : (∀ᵐ ω ∂P, D.X (NNReal.mk (q:ℝ) hq) ω ≥ D.X (NNReal.mk (r:ℝ) hr) ω) := by
      rw [ae_iff]
      exact hc
    exact hnot hae
  -- (5) The lag `r - q` and the stationary increment law.
  have hlag : (0:ℝ) < (r:ℝ) - (q:ℝ) := by linarith
  have hlag0 : (0:ℝ) ≤ (r:ℝ) - (q:ℝ) := le_of_lt hlag
  -- the lag time, and its numerical value; the value is read off with `NNReal.coe_mk`
  have htimeval : (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0 : ℝ) = (r:ℝ) - (q:ℝ) := NNReal.coe_mk _ _
  have htimepos : 0 < (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) := by
    have h1 : (0:ℝ) < ((r:ℝ) - (q:ℝ)) := hlag
    exact NNReal.coe_lt_coe.mp h1
  have htimepos' : (0:ℝ) < ((r:ℝ) - (q:ℝ)) := hlag
  have hsumNN : ((NNReal.mk (q:ℝ) hq : ℝ≥0) + (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0)) = (NNReal.mk (r:ℝ) hr : ℝ≥0) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add]
    rw [htimeval]
    have hq' : (↑(NNReal.mk (q:ℝ) hq) : ℝ) = (q:ℝ) := NNReal.coe_mk _ _
    have hr' : (↑(NNReal.mk (r:ℝ) hr) : ℝ) = (r:ℝ) := NNReal.coe_mk _ _
    rw [hq', hr']
    linarith
  have hmap : Measure.map (fun ω => D.X (NNReal.mk (r:ℝ) hr) ω - D.X (NNReal.mk (q:ℝ) hq) ω) P
      = Measure.map (fun ω => D.X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) ω) P := by
    have hid := D.levy.stationary_increments (NNReal.mk (q:ℝ) hq) (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0)
    have h1 : Measure.map (fun ω => D.X ((NNReal.mk (q:ℝ) hq : ℝ≥0) + (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0)) ω - D.X (NNReal.mk (q:ℝ) hq) ω) P
        = Measure.map (fun ω => D.X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) ω - D.X (0 : ℝ≥0) ω) P := hid.map_eq
    rw [hsumNN] at h1
    have hzeroeq : (fun ω => D.X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) ω - D.X (0 : ℝ≥0) ω) = (fun ω => D.X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) ω) := by
      funext ω
      rw [D.levy.start_zero]
      simp
    rw [hzeroeq] at h1
    exact h1
  -- (6) The law of `X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0)` puts positive mass above zero.
  have haemdiff : AEMeasurable (fun ω => D.X (NNReal.mk (r:ℝ) hr) ω - D.X (NNReal.mk (q:ℝ) hq) ω) P :=
    (haem (NNReal.mk (r:ℝ) hr)).sub (haem (NNReal.mk (q:ℝ) hq))
  have hset : {ω | ¬ (D.X (NNReal.mk (q:ℝ) hq) ω ≥ D.X (NNReal.mk (r:ℝ) hr) ω)}
      = {ω | 0 < D.X (NNReal.mk (r:ℝ) hr) ω - D.X (NNReal.mk (q:ℝ) hq) ω} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      exact sub_pos.mpr (lt_of_not_ge h)
    · intro h
      exact fun hle => lt_irrefl _ (lt_of_le_of_lt hle (sub_pos.mp h))
  have hA : P {ω | 0 < D.X (NNReal.mk (r:ℝ) hr) ω - D.X (NNReal.mk (q:ℝ) hq) ω}
      ≤ Measure.map (fun ω => D.X (NNReal.mk (r:ℝ) hr) ω - D.X (NNReal.mk (q:ℝ) hq) ω) P (Ioi (0 : ℝ)) := by
    exact Measure.le_map_apply haemdiff (Ioi (0 : ℝ))
  have hpos' : 0 < P {ω | 0 < D.X (NNReal.mk (r:ℝ) hr) ω - D.X (NNReal.mk (q:ℝ) hq) ω} := by
    have h1 : P {ω | 0 < D.X (NNReal.mk (r:ℝ) hr) ω - D.X (NNReal.mk (q:ℝ) hq) ω} ≠ 0 := by
      rw [← hset]
      exact hpos
    exact lt_of_le_of_ne (bot_le) (Ne.symm h1)
  have hpos2 : Measure.map (fun ω => D.X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) ω) P (Ioi (0 : ℝ)) ≠ 0 := by
    rw [← hmap]
    intro hz
    have h3 : P {ω | 0 < D.X (NNReal.mk (r:ℝ) hr) ω - D.X (NNReal.mk (q:ℝ) hq) ω} = 0 :=
      le_antisymm (hA.trans hz.le) (bot_le)
    rw [← hset] at h3
    exact hpos h3
  -- (7) A measurable representative of `X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0)`, and the pushforward law `ν`.
  have hAEtime := haem (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0)
  let g : Ω → ℝ := hAEtime.mk
  have hgmeas : Measurable g := hAEtime.measurable_mk
  have hgeq : (fun ω => D.X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) ω) =ᵐ[P] g := hAEtime.ae_eq_mk
  have hν : Measure.map g P = Measure.map (fun ω => D.X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) ω) P := (Measure.map_congr hgeq).symm
  -- (8) Some `ε > 0` carries positive mass.
  have hε : ∃ (ε : ℝ), 0 < ε ∧ Measure.map g P (Ioi (ε : ℝ)) ≠ 0 := by
    by_contra hcon
    have hcon' : ∀ (ε : ℝ), 0 < ε → Measure.map g P (Ioi (ε : ℝ)) = 0 := by
      intro ε hεpos
      by_contra hc
      exact hcon ⟨ε, hεpos, hc⟩
    have hzero : Measure.map g P (⋃ q : ℚ, if 0 < (q:ℝ) then Set.Ioi ((q:ℝ)) else ∅) = 0 := by
      refine measure_iUnion_null (fun q => ?_)
      by_cases hq : 0 < (q:ℝ)
      · rw [if_pos hq]
        exact hcon' (q:ℝ) hq
      · rw [if_neg hq]
        rw [Measure.map_apply_of_aemeasurable hgmeas.aemeasurable MeasurableSet.empty]
        simp
    have hcover : Measure.map g P (Ioi (0 : ℝ))
        ≤ Measure.map g P (⋃ q : ℚ, if 0 < (q:ℝ) then Set.Ioi ((q:ℝ)) else ∅) := by
      refine measure_mono ?_
      intro x hx
      simp only [Set.mem_Ioi] at hx
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hx
      refine Set.mem_iUnion.2 ⟨q, ?_⟩
      by_cases hq' : 0 < (q:ℝ)
      · rw [if_pos hq']
        exact Set.mem_Ioi.mpr hq2
      · rw [if_neg hq']
        exact absurd hq1 hq'
    have hne : Measure.map g P (Ioi (0 : ℝ)) ≠ 0 := by
      rw [hν]
      exact hpos2
    have hpos' : 0 < Measure.map g P (Ioi (0 : ℝ)) := lt_of_le_of_ne (bot_le) (Ne.symm hne)
    have h1 : Measure.map g P (Ioi (0 : ℝ)) ≤ 0 := hcover.trans_eq hzero
    have h2 : Measure.map g P (Ioi (0 : ℝ)) = 0 := le_antisymm h1 (bot_le)
    rw [h2] at hpos'
    exact lt_irrefl _ hpos'
  obtain ⟨ε, hεpos, hεne⟩ := hε
  -- (9) The set `{ω | ε < g ω}` is measurable and has positive measure.
  have hpre : {ω | (ε:ℝ) < g ω} = g ⁻¹' (Ioi (ε : ℝ)) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi]
  have hs : MeasurableSet {ω | (ε:ℝ) < g ω} := by
    rw [hpre]
    exact hgmeas measurableSet_Ioi
  have hPS : 0 < P.real {ω | (ε:ℝ) < g ω} := by
    have h1 : Measure.map g P (Ioi (ε : ℝ)) = P (g ⁻¹' (Ioi (ε : ℝ))) :=
      Measure.map_apply_of_aemeasurable hgmeas.aemeasurable measurableSet_Ioi
    have h2 : P (g ⁻¹' (Ioi (ε : ℝ))) ≠ 0 := by
      rw [← h1]
      exact hεne
    have h3 : P.real (g ⁻¹' (Ioi (ε : ℝ))) ≠ 0 := by
      rw [MeasureTheory.measureReal_ne_zero_iff]
      exact h2
    rw [← hpre] at h3
    exact lt_of_le_of_ne MeasureTheory.measureReal_nonneg (Ne.symm h3)
  -- (10) The integral is bounded below by `exp (β ε) · P.real {ω | ε < g ω}`.
  have hbound : ∀ (β : ℝ) (hβ : 0 ≤ β),
      (∫ ω, Real.exp (β * D.X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) ω) ∂P)
        ≥ Real.exp (β * ε) * P.real {ω | (ε:ℝ) < g ω} := by
    intro β hβ
    have hInt : Integrable (fun ω => Real.exp (β * D.X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) ω)) P :=
      (hLap' β (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) hβ htimepos).1
    have hIntg : Integrable (fun ω => Real.exp (β * g ω)) P :=
      hInt.congr (hgeq.fun_comp (fun y => Real.exp (β * y)))
    have hA : (∫ ω, Set.indicator {ω | (ε:ℝ) < g ω} (fun ω => Real.exp (β * g ω)) ω ∂P)
        ≤ ∫ ω, Real.exp (β * g ω) ∂P := by
      refine MeasureTheory.integral_mono_of_nonneg ?_ hIntg ?_
      · filter_upwards [] with ω
        by_cases hmem : ω ∈ {ω | (ε:ℝ) < g ω}
        · rw [Set.indicator_of_mem hmem]
          exact le_of_lt (Real.exp_pos _)
        · rw [Set.indicator_of_notMem hmem]
          exact le_rfl
      · filter_upwards [] with ω
        by_cases hmem : ω ∈ {ω | (ε:ℝ) < g ω}
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]
          exact le_of_lt (Real.exp_pos _)
    have hB : (∫ ω, Set.indicator {ω | (ε:ℝ) < g ω} (fun ω => Real.exp (β * g ω)) ω ∂P)
        = ∫ ω in {ω | (ε:ℝ) < g ω}, Real.exp (β * g ω) ∂P :=
      MeasureTheory.integral_indicator hs
    -- on the set `{ω | ε < g ω}` the integrand is at least `exp (β ε)`
    have hle : (fun _ : Ω => Real.exp (β * ε))
        ≤ᵐ[P.restrict {ω | (ε:ℝ) < g ω}] (fun ω => Real.exp (β * g ω)) := by
      filter_upwards [ae_restrict_mem hs] with ω hω
      have hεg : (ε:ℝ) ≤ g ω := le_of_lt hω
      have hmul' : β * ε ≤ β * g ω := mul_le_mul_of_nonneg_left hεg hβ
      exact Real.exp_le_exp.mpr hmul'
    have hIntc : Integrable (fun _ : Ω => Real.exp (β * ε)) P :=
      MeasureTheory.integrable_const _
    have hf : IntegrableOn (fun _ : Ω => Real.exp (β * ε)) {ω | (ε:ℝ) < g ω} P :=
      hIntc.integrableOn
    have hg : IntegrableOn (fun ω => Real.exp (β * g ω)) {ω | (ε:ℝ) < g ω} P :=
      hIntg.integrableOn
    have hC : (∫ ω in {ω | (ε:ℝ) < g ω}, Real.exp (β * ε) ∂P)
        ≤ ∫ ω in {ω | (ε:ℝ) < g ω}, Real.exp (β * g ω) ∂P :=
      MeasureTheory.setIntegral_mono_ae_restrict hf hg hle
    have hD : (∫ ω in {ω | (ε:ℝ) < g ω}, Real.exp (β * ε) ∂P)
        = Real.exp (β * ε) * P.real {ω | (ε:ℝ) < g ω} := by
      rw [MeasureTheory.setIntegral_const (Real.exp (β * ε)), smul_eq_mul, mul_comm]
    have hE : Real.exp (β * ε) * P.real {ω | (ε:ℝ) < g ω}
        ≤ ∫ ω, Real.exp (β * g ω) ∂P := by
      rw [← hD]
      exact hC.trans (le_trans hB.symm.le hA)
    have hIeq : (∫ ω, Real.exp (β * D.X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) ω) ∂P) = ∫ ω, Real.exp (β * g ω) ∂P :=
      MeasureTheory.integral_congr_ae (hgeq.fun_comp (fun y => Real.exp (β * y)))
    have hfinal : Real.exp (β * ε) * P.real {ω | (ε:ℝ) < g ω}
        ≤ ∫ ω, Real.exp (β * D.X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) ω) ∂P := by
      rw [hIeq]
      exact hE
    exact hfinal
  -- (11) `ψ β → +∞` as `β → +∞`.
  apply Filter.tendsto_atTop.2
  intro M
  filter_upwards [Filter.eventually_ge_atTop (max 0 ((M * ((r:ℝ) - (q:ℝ)) - Real.log (P.real {ω | (ε:ℝ) < g ω})) / ε))] with β hβ
  have hβ0 : 0 ≤ β := le_trans (le_max_left _ _) hβ
  have hβB : (M * ((r:ℝ) - (q:ℝ)) - Real.log (P.real {ω | (ε:ℝ) < g ω})) / ε ≤ β :=
    le_trans (le_max_right _ _) hβ
  have hnum : M * ((r:ℝ) - (q:ℝ)) - Real.log (P.real {ω | (ε:ℝ) < g ω}) ≤ β * ε :=
    (div_le_iff₀ hεpos).mp hβB
  have hmul : M * ((r:ℝ) - (q:ℝ)) ≤ β * ε + Real.log (P.real {ω | (ε:ℝ) < g ω}) := by
    linarith
  have hψ : ψ β = Real.log (∫ ω, Real.exp (β * D.X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) ω) ∂P) / ((r:ℝ) - (q:ℝ)) :=
    (hLap' β (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) hβ0 htimepos).2
  have hIb : Real.exp (β * ε) * P.real {ω | (ε:ℝ) < g ω}
      ≤ ∫ ω, Real.exp (β * D.X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) ω) ∂P :=
    hbound β hβ0
  have hIpos : 0 < ∫ ω, Real.exp (β * D.X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) ω) ∂P := by
    have h1 : 0 < Real.exp (β * ε) * P.real {ω | (ε:ℝ) < g ω} :=
      mul_pos (Real.exp_pos _) hPS
    linarith
  have hlogI : Real.log (Real.exp (β * ε) * P.real {ω | (ε:ℝ) < g ω})
      ≤ Real.log (∫ ω, Real.exp (β * D.X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) ω) ∂P) := by
    refine Real.strictMonoOn_log.monotoneOn ?_ ?_ hIb
    · exact Set.mem_Ioi.mpr (mul_pos (Real.exp_pos _) hPS)
    · exact Set.mem_Ioi.mpr hIpos
  have hlog2 : Real.log (Real.exp (β * ε) * P.real {ω | (ε:ℝ) < g ω})
      = β * ε + Real.log (P.real {ω | (ε:ℝ) < g ω}) := by
    rw [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hPS), Real.log_exp]
  have hlog1 : β * ε + Real.log (P.real {ω | (ε:ℝ) < g ω})
      ≤ Real.log (∫ ω, Real.exp (β * D.X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) ω) ∂P) := by
    linarith
  have hdiv : Real.log (∫ ω, Real.exp (β * D.X (NNReal.mk ((r:ℝ) - (q:ℝ)) hlag0) ω) ∂P) / ((r:ℝ) - (q:ℝ))
      ≥ (β * ε + Real.log (P.real {ω | (ε:ℝ) < g ω})) / ((r:ℝ) - (q:ℝ)) := by
    exact div_le_div_of_nonneg_right hlog1 (le_of_lt htimepos')
  have hfin : M ≤ (β * ε + Real.log (P.real {ω | (ε:ℝ) < g ω})) / ((r:ℝ) - (q:ℝ)) := by
    apply (le_div_iff₀ htimepos').mpr
    exact hmul
  linarith
