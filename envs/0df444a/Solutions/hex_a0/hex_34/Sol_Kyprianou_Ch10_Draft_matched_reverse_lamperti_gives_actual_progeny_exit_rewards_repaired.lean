-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.matched_reverse_lamperti_gives_actual_progeny_exit_rewards_repaired
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T14:14:06.365666+00:00
-- url     : https://prove2.me/submissions/5cefa1fe-9e30-40dd-b11b-dd0d9e6a6b1d

-- Repaired twin a034c68c: Kyprianou.Ch10.Draft.matched_reverse_lamperti_gives_actual_progeny_exit_rewards_repaired
-- Route (coordinator-verified): ONE application of e4e02e4b (Proved) with u := firstAbove, l := firstBelow.
--   Step 0: firstBelow = firstStrictNegative (set equality; t = 0 excluded by X.path 0 w = x > 0).
--   Step 1: hLife via 460a13b1 (Proved), N-39 plumbing patterns for hStart/hPath/hFinite/hDriverBound.
--   hClock via 1184ca23 (Proved); hOrder copied from 471371d8's accepted proof; hTie from
--   right-continuity of X only (no creep / no-negative-jump argument: X can jump across 0).
-- Donor ids: 460a13b1, 1184ca23, e4e02e4b, 9a5c8cb7, 40479c9f, a660dde1, 9f147fff (all Proved).
import Theorems.hex_46.hex_0a.Thm_Kyprianou_Ch10_ProgenyClock_actual_reverse_lifetime_equals_total_progeny_without_abrupt_crossings
import Theorems.hex_11.hex_84.Thm_Kyprianou_Ch10_ProgenyClock_reverse_population_and_driver_upper_clocks_agree
import Theorems.hex_e4.hex_e0.Thm_Kyprianou_Ch10_ProgenyClock_population_progeny_exit_rewards_match_two_driver_exits
import Theorems.hex_9a.hex_5c.Thm_Kyprianou_Ch10_ProgenyClock_first_upper_crossing_has_finite_mass_without_killing
import Theorems.hex_40.hex_47.Thm_Kyprianou_Ch10_ProgenyClock_joint_measurable_population_right_continuous_version
import Theorems.hex_a6.hex_60.Thm_Kyprianou_Ch10_ProgenyClock_real_cadlag_driver_bounded_above_on_finite_interval
import Theorems.hex_9f.hex_14.Thm_Kyprianou_Ch10_SupremumRepair_population_sup_exceeds_iff_strict_exit_before_extinction
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (upcross extinction IsScaleFunction MechanismGrows scaleZ extendedProgenyLaplace populationSup)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 LowerProgenyExitV3 discountedProgenyV3)

theorem solution {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (X : Levy.PositiveJumpPaths D)
    (x a q : Time) (hx : 0 < x) (hxa : x ≤ a) (hX : Levy.HasLevyLaw X)
    (hID : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (hM : HasPathMarkov Y) (hR : HasCadlagPaths Y)
    (hAbs : Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y)
    (pr : D → Ω) (hPr : Measurable pr)
    (hProj : (X.law (x : ℝ)).map pr = Y.law x)
    (hMatch : ∀ᵐ w ∂X.law (x : ℝ), ∀ t : Time,
      lampertiReverse Y (pr w) t = Killing.atLifetime X.path (Levy.firstStrictNegative X.path) t w) :
    ∀ᵐ w ∂X.law (x : ℝ),
      (upcross Y a (pr w) < extinction Y (pr w) ↔ firstAbove X (a : ℝ) w < firstBelow X 0 w) ∧
      (upcross Y a (pr w) < extinction Y (pr w) →
        discountedProgenyV3 Y q (pr w) (upcross Y a (pr w)) = extendedProgenyLaplace q (firstAbove X (a : ℝ) w)) ∧
      (pr w ∈ LowerProgenyExitV3 Y a ↔ firstBelow X 0 w < firstAbove X (a : ℝ) w) ∧
      discountedProgenyV3 Y q (pr w) (extinction Y (pr w)) = extendedProgenyLaplace q (firstBelow X 0 w) := by
  -- Probability instances (cf. N-39's accepted proof, lines 72-73).
  letI : IsProbabilityMeasure (Y.law x) := Y.probability x
  letI : IsProbabilityMeasure (X.law (x : ℝ)) := X.probability _
  -- Pullback: an a.e. statement under Y.law x pulls back through hProj to X.law (x : ℝ).
  have pull : ∀ {Q : Ω → Prop}, (∀ᵐ v ∂Y.law x, Q v) → ∀ᵐ w ∂X.law (x : ℝ), Q (pr w) := by
    intro Q hQ
    have hQ' : ∀ᵐ v ∂(X.law (x : ℝ)).map pr, Q v := by rw [hProj]; exact hQ
    exact ae_of_ae_map hPr.aemeasurable hQ'
  -- L0 good-set facts (N-39 patterns).
  have hStartY : ∀ᵐ v ∂Y.law x, Y.process 0 v = (x : Mass) :=
    (mem_ae_iff_prob_eq_one (measurableSet_eq_fun
      (Y.measurable_coordinate 0) measurable_const)).mpr (Y.starts_at x)
  have hStartX : ∀ᵐ w ∂X.law (x : ℝ), X.path 0 w = (x : ℝ) :=
    (mem_ae_iff_prob_eq_one (X.coordinate_measurable 0 (measurableSet_singleton (x : ℝ)))).mpr
      (X.initial (x : ℝ))
  have hCad : ∀ᵐ v ∂Y.law x, ∀ t : Time,
      ContinuousWithinAt (fun s => Y.process s v) (Ici t) t := by
    filter_upwards [hR x] with v hv
    exact hv.1
  have hAbsY : ∀ᵐ v ∂Y.law x, ∀ s t : Time, s ≤ t →
      Y.process s v = 0 → Y.process t v = 0 := by
    filter_upwards [hAbs x] with v hv
    exact fun s t hst h0 => (hv s t hst).1 h0
  have hEvery : ∀ᵐ v ∂Y.law x, ∀ n : ℕ, x ≤ (n : Time) →
      ∀ τ : Time, upcross Y (n : Time) v = (τ : Mass) → Y.process τ v < ⊤ := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases hn : x ≤ (n : Time)
    · exact (Kyprianou.Ch10.ProgenyClock.first_upper_crossing_has_finite_mass_without_killing
        Y T x (n : Time) hn hID hk hM hAbs).mono fun _ hw _ => hw
    · exact Eventually.of_forall fun _ h => (hn h).elim
  have hMassA : ∀ᵐ v ∂Y.law x, ∀ τ : Time, upcross Y a v = (τ : Mass) → Y.process τ v < ⊤ :=
    Kyprianou.Ch10.ProgenyClock.first_upper_crossing_has_finite_mass_without_killing
      Y T x a hxa hID hk hM hAbs
  obtain ⟨H, hH, hHe⟩ :=
    Kyprianou.Ch10.ProgenyClock.joint_measurable_population_right_continuous_version Y hR x
  -- Work pointwise on the good set.
  filter_upwards [pull hStartY, hStartX, pull hCad, pull hAbsY, pull hEvery, pull hMassA,
    pull hHe, hMatch] with w hwStart hwX hwCad hwAbs hwEvery hwMass hEq hwMatch
  have hPath : Measurable (fun z : ℝ => Y.process z.toNNReal (pr w)) := by
    have Hj := hH.comp (measurable_id.prodMk (measurable_const (a := pr w)))
    simpa only [Function.comp_def, id_eq, hEq] using Hj
  have hRight : ∀ t : Time, ContinuousWithinAt (fun s => Y.process s (pr w)) (Ici t) t := hwCad
  have hStart : Y.process 0 (pr w) = (x : Mass) := hwStart
  have hFinite : ∀ n : ℕ, x ≤ (n : Time) → ∀ τ : Time,
      upcross Y (n : Time) (pr w) = (τ : Mass) → Y.process τ (pr w) < ⊤ := hwEvery
  have hMass : ∀ τ : Time, upcross Y a (pr w) = (τ : Mass) → Y.process τ (pr w) < ⊤ := hwMass
  have hAbsW : ∀ s t : Time, s ≤ t → Y.process s (pr w) = 0 → Y.process t (pr w) = 0 := hwAbs
  have hDriverBound : ∀ b : Time, ∃ M : ℝ, ∀ t ≤ b, X.path t w ≤ M := fun b =>
    Kyprianou.Ch10.ProgenyClock.real_cadlag_driver_bounded_above_on_finite_interval
      (fun t => X.path t w) (fun t => X.leftLimit t w) (hX.1 w)
      (fun t ht => X.left_limit_correct w t ht) b
  -- Step 0: the two lower clocks agree (t = 0 is excluded on both sides by X.path 0 w = x).
  have hSetB : {t : Mass | t ≠ ⊤ ∧ 0 < t ∧ X.path t.toNNReal w < 0} =
      {t : Mass | t ≠ ⊤ ∧ X.path t.toNNReal w < 0} := by
    ext t
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨h1, ?_, h3⟩
      by_cases ht0 : t = 0
      · subst ht0
        simp only [ENNReal.toNNReal_zero, hwX] at h3
        exact absurd h3 (not_lt.mpr (NNReal.coe_pos.mpr hx).le)
      · exact lt_of_le_of_ne (show (0 : Mass) ≤ t from zero_le) (Ne.symm ht0)
  have hSetA : {t : Mass | t ≠ ⊤ ∧ (a : ℝ) < X.path t.toNNReal w} =
      {t : Mass | t ≠ ⊤ ∧ 0 < t ∧ (a : ℝ) < X.path t.toNNReal w} := by
    ext t
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨h1, h3⟩
      refine ⟨h1, ?_, h3⟩
      by_cases ht0 : t = 0
      · subst ht0
        simp only [ENNReal.toNNReal_zero, hwX] at h3
        exact absurd h3 (not_lt.mpr (NNReal.coe_le_coe.mpr hxa))
      · exact lt_of_le_of_ne (show (0 : Mass) ≤ t from zero_le) (Ne.symm ht0)
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  have hFB : firstBelow X 0 w = Levy.firstStrictNegative X.path w := by
    show sInf {t : Mass | t ≠ ⊤ ∧ 0 < t ∧ X.path t.toNNReal w < 0} =
      sInf {t : Mass | t ≠ ⊤ ∧ X.path t.toNNReal w < 0}
    rw [hSetB]
  have hFA : sInf {t : Mass | t ≠ ⊤ ∧ (a : ℝ) < X.path t.toNNReal w} =
      firstAbove X (a : ℝ) w := by
    show sInf {t : Mass | t ≠ ⊤ ∧ (a : ℝ) < X.path t.toNNReal w} =
      sInf {t : Mass | t ≠ ⊤ ∧ 0 < t ∧ (a : ℝ) < X.path t.toNNReal w}
    rw [hSetA]
  -- Step 1: lifetime = total progeny (460a13b1).
  have hLife : Levy.firstStrictNegative X.path w = Progeny.total Y.process (pr w) :=
    Kyprianou.Ch10.ProgenyClock.actual_reverse_lifetime_equals_total_progeny_without_abrupt_crossings
      Y (pr w) X.path w (Levy.firstStrictNegative X.path) x hStart hPath hRight hFinite
      hDriverBound hwMatch
  have hLifeFB : firstBelow X 0 w = Progeny.total Y.process (pr w) := hFB.trans hLife
  -- hClock: upper clocks agree (1184ca23), converted to e4e02e4b's hClock form.
  have hClock1184 := Kyprianou.Ch10.ProgenyClock.reverse_population_and_driver_upper_clocks_agree
    Y (pr w) X.path w (Levy.firstStrictNegative X.path) a
    (hStart.trans_le (ENNReal.coe_le_coe.mpr hxa)) hPath hRight hMass hwMatch
  have hClock : (if upcross Y a (pr w) = ⊤ then ⊤ else
      stoppedProgenyV3 Y (pr w) (upcross Y a (pr w))) =
      (if firstAbove X (a : ℝ) w < firstBelow X 0 w then firstAbove X (a : ℝ) w else ⊤) := by
    have h := hClock1184
    rw [hFA, ← hFB] at h
    exact h
  -- hOrder: copied from 471371d8's accepted proof (9f147fff + sInf_lt_iff).
  have hOrder : upcross Y a (pr w) < ⊤ → upcross Y a (pr w) < extinction Y (pr w) := by
    intro ht
    obtain ⟨u, hu, _⟩ := sInf_lt_iff.mp ht
    apply (Kyprianou.Ch10.SupremumRepair.population_sup_exceeds_iff_strict_exit_before_extinction
      Y (pr w) a hRight hAbsW).mp
    exact hu.2.2.trans_le (le_sSup (mem_range_self u.toNNReal))
  -- hTie: FB ≠ FA when FB < ⊤, by right-continuity of X alone.
  -- If FB = FA = t < ⊤, the FB side forces X.path τ w ≤ 0 and the FA side forces
  -- (a : ℝ) ≤ X.path τ w at τ := t.toNNReal, contradicting 0 < x ≤ a.
  have hTie : firstBelow X 0 w < ⊤ → firstBelow X 0 w ≠ firstAbove X (a : ℝ) w := by
    intro hlt hEq
    -- sInf approximation: a set whose sInf is < c has an element < c.
    have approx : ∀ (S : Set Mass) (c : Mass), sInf S < c → ∃ s ∈ S, s < c := by
      intro S c hc
      by_contra hcon
      push_neg at hcon
      exact (not_le.mpr hc) (le_sInf hcon)
    have hSInfB : sInf {t : Mass | t ≠ ⊤ ∧ 0 < t ∧ X.path t.toNNReal w < 0} =
        firstBelow X 0 w := rfl
    have hSInfA : sInf {t : Mass | t ≠ ⊤ ∧ 0 < t ∧ (a : ℝ) < X.path t.toNNReal w} =
        firstAbove X (a : ℝ) w := rfl
    set τ := (firstBelow X 0 w).toNNReal with hτdef
    have hτ : (τ : Mass) = firstBelow X 0 w := ENNReal.coe_toNNReal hlt.ne
    have hτA : (τ : Mass) = firstAbove X (a : ℝ) w := hτ.trans hEq
    -- FB side: X.path τ w ≤ 0.
    have claimB : X.path τ w ≤ 0 := by
      by_contra hpos
      push_neg at hpos
      have hEv : ∀ᶠ s in 𝓝[Ici τ] τ, 0 < X.path s w :=
        (hX.1 w τ).eventually (eventually_gt_nhds hpos)
      have hEvSet : {s | 0 < X.path s w} ∈ 𝓝[Ici τ] τ := hEv
      obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hEvSet
      have hltB : sInf {t : Mass | t ≠ ⊤ ∧ 0 < t ∧ X.path t.toNNReal w < 0} < (b : Mass) := by
        rw [hSInfB, ← hτ]
        exact ENNReal.coe_lt_coe.mpr hb
      obtain ⟨s, hs, hsc⟩ := approx _ _ hltB
      have hsτ : τ ≤ s.toNNReal := by
        have h1 : (τ : Mass) ≤ s := by rw [hτ, ← hSInfB]; exact sInf_le hs
        have h1' : (τ : Mass) ≤ (s.toNNReal : Mass) := by
          rw [ENNReal.coe_toNNReal hs.1]; exact h1
        exact ENNReal.coe_le_coe.mp h1'
      have hsb : s.toNNReal < b := by
        have h2 : (s.toNNReal : Mass) < (b : Mass) := by
          rwa [ENNReal.coe_toNNReal hs.1]
        exact ENNReal.coe_lt_coe.mp h2
      have hpos' : 0 < X.path s.toNNReal w := hsub ⟨hsτ, hsb⟩
      exact absurd (hs.2.2.trans hpos') (lt_irrefl _)
    -- FA side: (a : ℝ) ≤ X.path τ w.
    have claimA : (a : ℝ) ≤ X.path τ w := by
      by_contra hneg
      push_neg at hneg
      have hEv : ∀ᶠ s in 𝓝[Ici τ] τ, X.path s w < (a : ℝ) :=
        (hX.1 w τ).eventually (eventually_lt_nhds hneg)
      have hEvSet : {s | X.path s w < (a : ℝ)} ∈ 𝓝[Ici τ] τ := hEv
      obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hEvSet
      have hltA : sInf {t : Mass | t ≠ ⊤ ∧ 0 < t ∧ (a : ℝ) < X.path t.toNNReal w} < (b : Mass) := by
        rw [hSInfA, ← hτA]
        exact ENNReal.coe_lt_coe.mpr hb
      obtain ⟨s, hs, hsc⟩ := approx _ _ hltA
      have hsτ : τ ≤ s.toNNReal := by
        have h1 : (τ : Mass) ≤ s := by rw [hτA, ← hSInfA]; exact sInf_le hs
        have h1' : (τ : Mass) ≤ (s.toNNReal : Mass) := by
          rw [ENNReal.coe_toNNReal hs.1]; exact h1
        exact ENNReal.coe_le_coe.mp h1'
      have hsb : s.toNNReal < b := by
        have h2 : (s.toNNReal : Mass) < (b : Mass) := by
          rwa [ENNReal.coe_toNNReal hs.1]
        exact ENNReal.coe_lt_coe.mp h2
      have hneg' : X.path s.toNNReal w < (a : ℝ) := hsub ⟨hsτ, hsb⟩
      exact absurd (hs.2.2.trans hneg') (lt_irrefl _)
    -- 0 < x ≤ a gives 0 < (a : ℝ), contradicting (a : ℝ) ≤ X.path τ w ≤ 0.
    have hxaR : (x : ℝ) ≤ (a : ℝ) := NNReal.coe_le_coe.mpr hxa
    have hxR : (0 : ℝ) < (x : ℝ) := NNReal.coe_pos.mpr hx
    linarith
  -- Step 4: one e4e02e4b application gives all four conjuncts.
  exact Kyprianou.Ch10.ProgenyClock.population_progeny_exit_rewards_match_two_driver_exits
    Y (pr w) a q (firstAbove X (a : ℝ) w) (firstBelow X 0 w) hClock hLifeFB hAbsW hOrder hTie
