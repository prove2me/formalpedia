-- Prove2me | solution 1 for Kyprianou.Ch10.Lamperti.inverse_occupation_measurable_of_joint
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T20:09:07.323702+00:00
-- url     : https://prove2.me/submissions/1f799454-f159-4543-bb5d-738fab71bab2

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_a6.hex_38.Thm_Kyprianou_Ch10_Lamperti_process_joint_measurable_of_right_continuous
import Theorems.hex_af.hex_88.Thm_Kyprianou_Ch10_Lamperti_occupation_measurable_of_joint
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

/-- Node M2.3: measurability of the generalised inverse occupation clock in
the path variable, from joint measurability of the coordinate process.
For each level `c`, `{ω | Clock.inverse (occupation ω) u < c}` is a countable
union over rational times `q` of the measurable sets `{ω | u < occupation ω q}`:
the clock is monotone in time, and `sInf S < c` iff some member of `S` is `< c`. -/
theorem solution :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω),
      Measurable (fun p : Kyprianou.Ch10.Time × Ω => Y.process p.1 p.2) →
      ∀ u : Kyprianou.Ch10.Mass,
        Measurable (fun ω : Ω =>
          Kyprianou.Ch10.Clock.inverse (Kyprianou.Ch10.Clock.occupation Y.process ω) u) := by
  intro Ω _ Y hjoint u
  have hocc : ∀ t : Kyprianou.Ch10.Time,
      Measurable (fun ω : Ω => Kyprianou.Ch10.Clock.occupation Y.process ω t) :=
    fun t => Kyprianou.Ch10.Lamperti.occupation_measurable_of_joint Y hjoint t
  -- monotonicity of the occupation clock in time, per path
  have hmono : ∀ (ω : Ω) {s₁ s₂ : Kyprianou.Ch10.Time}, s₁ ≤ s₂ →
      Kyprianou.Ch10.Clock.occupation Y.process ω s₁ ≤
        Kyprianou.Ch10.Clock.occupation Y.process ω s₂ := by
    intro ω s₁ s₂ hle
    unfold Kyprianou.Ch10.Clock.occupation
    apply lintegral_mono_set
    intro x hx
    simp only [Set.mem_Icc] at hx ⊢
    exact ⟨hx.1, le_trans hx.2 (by exact_mod_cast hle)⟩
  apply measurable_of_Iio
  intro c
  -- the Iio-preimage equals a countable union of measurable sets
  have hset : (fun ω : Ω =>
        Kyprianou.Ch10.Clock.inverse (Kyprianou.Ch10.Clock.occupation Y.process ω) u) ⁻¹'
      Set.Iio c =
      ⋃ q ∈ {q : ℚ | ((Real.toNNReal q : Kyprianou.Ch10.Time) :
          Kyprianou.Ch10.Mass) < c},
        {ω : Ω | u < Kyprianou.Ch10.Clock.occupation Y.process ω (Real.toNNReal q)} := by
    ext ω
    constructor
    · intro hlt
      have hex : ∃ t ∈ {t : Kyprianou.Ch10.Mass | t ≠ ⊤ ∧
          u < Kyprianou.Ch10.Clock.occupation Y.process ω t.toNNReal}, t < c := by
        by_contra hcon
        push_neg at hcon
        have hle : c ≤ Kyprianou.Ch10.Clock.inverse
            (Kyprianou.Ch10.Clock.occupation Y.process ω) u := by
          apply le_sInf
          intro b hb
          exact hcon b hb
        exact not_le.mpr hlt hle
      obtain ⟨t, ⟨htne, htA⟩, htc⟩ := hex
      rcases eq_or_ne c ⊤ with hc | hc
      · obtain ⟨q, hq⟩ := exists_rat_gt (t.toNNReal : ℝ)
        refine Set.mem_iUnion₂.mpr ⟨q, ?_, ?_⟩
        · rw [hc]
          exact ENNReal.coe_lt_top
        · have hle : t.toNNReal ≤ Real.toNNReal q := by
            apply NNReal.coe_le_coe.mp
            rw [Real.coe_toNNReal q (le_trans (NNReal.coe_nonneg _) hq.le)]
            exact hq.le
          exact lt_of_lt_of_le htA (hmono ω hle)
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t.toReal) < c.toReal from
            (ENNReal.toReal_lt_toReal htne hc).mpr htc)
        refine Set.mem_iUnion₂.mpr ⟨q, ?_, ?_⟩
        · have hq0 : (0:ℝ) ≤ q := le_trans (by positivity : (0:ℝ) ≤ t.toReal) hq1.le
          have h1 : ((Real.toNNReal q : Kyprianou.Ch10.Time) :
              Kyprianou.Ch10.Mass) ≠ ⊤ := ENNReal.coe_ne_top
          apply (ENNReal.toReal_lt_toReal h1 hc).mp
          rw [ENNReal.coe_toReal, Real.coe_toNNReal q hq0]
          exact hq2
        · have hle : t.toNNReal ≤ Real.toNNReal q := by
            apply NNReal.coe_le_coe.mp
            rw [Real.coe_toNNReal q (le_trans (by positivity : (0:ℝ) ≤ t.toReal) hq1.le),
              ENNReal.coe_toNNReal_eq_toReal]
            exact hq1.le
          exact lt_of_lt_of_le htA (hmono ω hle)
    · intro hmem'
      obtain ⟨q, hqc, hqA⟩ := Set.mem_iUnion₂.mp hmem'
      have hmem : ((Real.toNNReal q : Kyprianou.Ch10.Time) : Kyprianou.Ch10.Mass) ∈
          {t : Kyprianou.Ch10.Mass | t ≠ ⊤ ∧
            u < Kyprianou.Ch10.Clock.occupation Y.process ω t.toNNReal} := by
        refine ⟨ENNReal.coe_ne_top, ?_⟩
        rwa [ENNReal.toNNReal_coe]
      exact lt_of_le_of_lt (sInf_le hmem) hqc
  rw [hset]
  exact MeasurableSet.biUnion (Set.to_countable _)
    (fun q _ => (hocc (Real.toNNReal q)) measurableSet_Ioi)
