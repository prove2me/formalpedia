-- Prove2me | solution 1 for Kyprianou.Ch10.Lamperti.process_joint_measurable_of_right_continuous
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T19:04:24.76552+00:00
-- url     : https://prove2.me/submissions/29bd05bd-2b67-4023-b530-98c50a0281dd

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

/-- Node M2.1: joint measurability of the CSBP coordinate process from
coordinate measurability (a `CSBPRaw` field) plus right-continuity of every
path. Proof: the process is the pointwise limit over `n` of the right-sided
rational inf-envelopes
`G n (s, ω) = ⨅ q ∈ ℚ ∩ (s, s + 1/(n+1)), Y.process (toNNReal q) ω`,
each jointly measurable (countable infimum of piecewise-measurable maps);
right-continuity forces `G n (s, ω) → Y.process s ω`. -/
theorem solution :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω),
      (∀ (ω : Ω) (t : Kyprianou.Ch10.Time),
        Tendsto (fun s : Kyprianou.Ch10.Time => Y.process s ω)
          (nhdsWithin t (Set.Ici t)) (nhds (Y.process t ω))) →
      Measurable (fun p : Kyprianou.Ch10.Time × Ω => Y.process p.1 p.2) := by
  intro Ω _ Y hrc
  set G : ℕ → Kyprianou.Ch10.Time × Ω → Kyprianou.Ch10.Mass :=
    fun n p => ⨅ q : ℚ,
      (if (p.1 : ℝ) < q ∧ q < (p.1 : ℝ) + 1 / ((n : ℝ) + 1) then
        Y.process (Real.toNNReal q) p.2 else ⊤) with hG
  have hGmeas : ∀ n, Measurable (G n) := by
    intro n
    apply Measurable.iInf
    intro q
    apply Measurable.piecewise _ _ measurable_const
    · have h1 : MeasurableSet {p : Kyprianou.Ch10.Time × Ω | (p.1 : ℝ) < q} :=
        measurableSet_lt (measurable_coe_nnreal_real.comp measurable_fst) measurable_const
      have h2 : MeasurableSet {p : Kyprianou.Ch10.Time × Ω |
          q < (p.1 : ℝ) + 1 / ((n : ℝ) + 1)} :=
        measurableSet_lt measurable_const
          ((measurable_coe_nnreal_real.comp measurable_fst).add_const _)
      exact h1.inter h2
    · exact (Y.measurable_coordinate _).comp measurable_snd
  have hlim : ∀ p : Kyprianou.Ch10.Time × Ω,
      Tendsto (fun n => G n p) atTop (nhds (Y.process p.1 p.2)) := by
    intro p
    obtain ⟨s, ω⟩ := p
    have hcont := hrc ω s
    rw [tendsto_order]
    constructor
    · intro a ha
      obtain ⟨a₀, ha₀, ha₀'⟩ := exists_between ha
      have hmem : {s' | a₀ < Y.process s' ω} ∈ nhdsWithin s (Set.Ici s) :=
        hcont.eventually (Ioi_mem_nhds ha₀')
      rw [mem_nhdsGE_iff_exists_Ico_subset] at hmem
      obtain ⟨δ, hδ, hsub⟩ := hmem
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0:ℝ) < (δ:ℝ) - (s:ℝ) from sub_pos.mpr (NNReal.coe_lt_coe.mpr hδ))
      filter_upwards [eventually_ge_atTop N] with n hn
      refine lt_of_lt_of_le ha₀ ?_
      apply le_iInf
      intro q
      by_cases hq : (s : ℝ) < q ∧ q < (s : ℝ) + 1 / ((n : ℝ) + 1)
      · rw [if_pos hq]
        refine le_of_lt (hsub ?_)
        rw [mem_Ico]
        have hq0 : (0:ℝ) ≤ q := le_trans (NNReal.coe_nonneg s) hq.1.le
        constructor
        · apply NNReal.coe_le_coe.mp
          rw [Real.coe_toNNReal q hq0]
          exact hq.1.le
        · apply NNReal.coe_lt_coe.mp
          rw [Real.coe_toNNReal q hq0]
          have hn' : (1:ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
            apply one_div_le_one_div_of_le
            · positivity
            · have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
          have hδ' : (s:ℝ) + 1 / ((N : ℝ) + 1) < (δ:ℝ) := by linarith
          have hq2 : q < (s:ℝ) + 1 / ((N : ℝ) + 1) := by linarith
          linarith
      · rw [if_neg hq]
        exact le_top
    · intro a ha
      have hmem : {s' | Y.process s' ω < a} ∈ nhdsWithin s (Set.Ici s) :=
        hcont.eventually (Iio_mem_nhds ha)
      rw [mem_nhdsGE_iff_exists_Ico_subset] at hmem
      obtain ⟨δ, hδ, hsub⟩ := hmem
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0:ℝ) < (δ:ℝ) - (s:ℝ) from sub_pos.mpr (NNReal.coe_lt_coe.mpr hδ))
      filter_upwards [eventually_ge_atTop N] with n hn
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (s:ℝ) < (s:ℝ) + 1 / ((n : ℝ) + 1) by
        have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
      have hq0 : (0:ℝ) ≤ q := le_trans (NNReal.coe_nonneg s) hq1.le
      have hle : G n (s, ω) ≤ Y.process (Real.toNNReal q) ω := by
        refine le_trans (iInf_le _ q) ?_
        rw [if_pos ⟨hq1, hq2⟩]
      apply lt_of_le_of_lt hle
      apply hsub
      rw [mem_Ico]
      constructor
      · apply NNReal.coe_le_coe.mp
        rw [Real.coe_toNNReal q hq0]
        exact hq1.le
      · apply NNReal.coe_lt_coe.mp
        rw [Real.coe_toNNReal q hq0]
        have hn' : (1:ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
          apply one_div_le_one_div_of_le
          · positivity
          · have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
        have hδ' : (s:ℝ) + 1 / ((N : ℝ) + 1) < (δ:ℝ) := by linarith
        have hq2' : q < (s:ℝ) + 1 / ((N : ℝ) + 1) := by linarith
        linarith
  exact measurable_of_tendsto_metrizable hGmeas (tendsto_pi_nhds.mpr hlim)
