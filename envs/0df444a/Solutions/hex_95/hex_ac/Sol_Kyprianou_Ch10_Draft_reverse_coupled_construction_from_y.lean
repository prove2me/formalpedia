-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.reverse_coupled_construction_from_y
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T04:20:19.089824+00:00
-- url     : https://prove2.me/submissions/2ff1a62c-3bfa-48e9-8fcd-20d9b3ee4970

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_d4.hex_4d.Def_Kyprianou_Ch10_Draft_SkeletonExtS
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Theorems.hex_fb.hex_85.Thm_Kyprianou_Ch10_Draft_cadlagSkeleton_borel
import Theorems.hex_69.hex_36.Thm_Kyprianou_Ch10_Draft_modificationS_process_measurable
import Theorems.hex_b8.hex_c0.Thm_Kyprianou_Ch10_Draft_modificationS_starts_at
import Theorems.hex_be.hex_76.Thm_Kyprianou_Ch10_Draft_modificationS_cadlag
import Theorems.hex_ae.hex_55.Thm_Kyprianou_Ch10_Draft_modificationS_leftLimit
import Theorems.hex_5e.hex_91.Thm_Kyprianou_Ch10_Draft_disagreement_subset_null
import Theorems.hex_5c.hex_4a.Thm_Kyprianou_Ch10_Draft_branching_transfer
import Theorems.hex_d0.hex_93.Thm_Kyprianou_Ch10_Draft_mechanism_transfer
import Theorems.hex_fd.hex_a1.Thm_Kyprianou_Ch10_Draft_pathMarkov_transfer
import Theorems.hex_7f.hex_ab.Thm_Kyprianou_Ch10_Draft_exists_null_cadlag_compl
import Theorems.hex_63.hex_a7.Thm_Kyprianou_Ch10_LampertiRepair_original_reverse_lamperti_complete_measurable
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical
open Kyprianou.Ch10 Kyprianou.Ch10.Draft

/-- Route 1 assembly (R2 glue Phase 2): R2's conclusion from Y's full
hypotheses, bypassing R2 v1 (7dbe3cf4 stays Open as a standalone node).
G1 replay verbatim from r2prime/g1/sol_G1.lean builds the EXPLICIT Y'
(N-01's witness is opaque, so N-01 is not cited); hCadlag's left-limit
conjunct comes from the new `modificationS_leftLimit` lemma; the a.e.
transfer is the null-set bypass (MEASURABILITY_SCOPE.md §(e)) — no
measurability lemma, no ae_map_iff, no N-05. Cites N-28 ONLY (no N-30 /
N-07). PROOF NOT SUBMITTED: waits for the left-limit lemma to be Proved.
Twin NOT local-checked: 12 Theorem stub oleans are missing (10 G1 Draft
theorems + D4' + the new lemma) — proof goes via server fallback. -/
theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
        Kyprianou.Ch10.HasBranching Y →
        Kyprianou.Ch10.HasPathMarkov Y →
        Kyprianou.Ch10.StageDPathwise.HasAlmostSureCadlag Y →
        Kyprianou.Ch10.HasIdentifiedMechanism Y T →
        ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
          letI : MeasurableSpace Ω' := m'
          ∃ (lift : Ω' → Ω) (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω')
            (kill : Ω' → Kyprianou.Ch10.Mass),
            Measurable lift ∧
            Kyprianou.Ch10.Levy.HasLevyLaw X ∧
            Kyprianou.Ch10.IndependentKilling X kill ∧
            Kyprianou.Ch10.HasKilledLaplaceExponent X kill T ∧
            (∀ x : Kyprianou.Ch10.Time, 0 < x →
              Kyprianou.Ch10.Killing.HasExponentialKilling
                (X.law (x : ℝ)) kill T.killing) ∧
            (∀ x : Kyprianou.Ch10.Time, 0 < x →
              (X.law (x : ℝ)).map lift = Y.law x) ∧
            (∀ x : Kyprianou.Ch10.Time, 0 < x →
              (∀ᵐ ω ∂ X.law (x : ℝ), ∀ t : Kyprianou.Ch10.Time,
                Kyprianou.Ch10.Killing.atLifetime X.path
                  (Kyprianou.Ch10.Killing.firstLifetime
                    (Kyprianou.Ch10.Levy.firstStrictNegative X.path) kill) t ω =
                  Kyprianou.Ch10.lampertiReverse Y (lift ω) t)) := by
  intro Ω m Y T hBr hPM hCad hMech
  letI : MeasurableSpace Ω := m
  have hS : MeasurableSet {a | Kyprianou.Ch10.Draft.cadlagSkeleton a} :=
    Kyprianou.Ch10.Draft.cadlagSkeleton_borel.2
  -- hAgree: on a cadlag path the modification equals the path pointwise
  -- (D4's inline hext argument, with g := Y.process · ω).
  have hAgree : ∀ ω : Ω,
      ProbabilityTheory.IsCadlag (fun t => Y.process t ω) →
      ∀ t : Kyprianou.Ch10.Time, modProcessS Y t ω = Y.process t ω := by
    intro ω hCadlag t
    have hSω : cadlagSkeleton (skeletonS Y ω) :=
      ⟨fun t => Y.process t ω, hCadlag, fun q => rfl⟩
    have hext : ∀ s : Time, extS s (skeletonS Y ω) = Y.process s ω := by
      intro s
      have hseq : Tendsto (fun n => ((ratSeqS s n : ℚ≥0) : Time)) atTop (𝓝[Ici s] s) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ratSeqS_tendsto s)
        filter_upwards with n
        have hsp := (ratSeqS_spec s n).1
        show s ≤ ((ratSeqS s n : ℚ≥0) : Time)
        rw [← NNReal.coe_le_coe]
        exact_mod_cast le_of_lt hsp
      have hcomp : Tendsto (fun n => Y.process ((ratSeqS s n : ℚ≥0) : Time) ω) atTop
          (𝓝 (Y.process s ω)) :=
        Tendsto.comp (hCadlag s).1 hseq
      have hlim : Tendsto (fun n => (skeletonS Y ω) (ratSeqS s n)) atTop
          (𝓝 (Y.process s ω)) :=
        hcomp.congr (fun n => rfl)
      show liminf (fun n => (skeletonS Y ω) (ratSeqS s n)) atTop = Y.process s ω
      exact hlim.liminf_eq
    show (if cadlagSkeleton (skeletonS Y ω) then extS t (skeletonS Y ω) else 0)
      = Y.process t ω
    rw [if_pos hSω, hext t]
  -- hE_dis, seeded from E1 + hAgree (see G1 header comment): the disagreement
  -- set sits inside the non-cadlag null set, so E1's null set covers it.
  have hE_dis : ∀ x : Time, ∃ N : Set Ω, MeasurableSet N ∧ Y.law x N = 0 ∧
      disagreeSetS Y ⊆ N := by
    intro x
    obtain ⟨N, hNmeas, hN0, hNsub⟩ :=
      Kyprianou.Ch10.Draft.exists_null_cadlag_compl Y hCad x
    refine ⟨N, hNmeas, hN0, ?_⟩
    intro ω hω
    apply hNsub
    show ¬ ProbabilityTheory.IsCadlag (fun t => Y.process t ω)
    intro hCadlag
    have hω' : ∃ t : Time, modProcessS Y t ω ≠ Y.process t ω := hω
    obtain ⟨t, ht⟩ := hω'
    exact ht (hAgree ω hCadlag t)
  -- The modification Y' (aux def, proof-internal).
  let Y' : CSBPRaw Ω := ⟨fun t ω => modProcessS Y t ω, Y.law, Y.probability,
    fun t => Kyprianou.Ch10.Draft.modificationS_process_measurable Y t,
    fun x => Kyprianou.Ch10.Draft.modificationS_starts_at Y hE_dis x⟩
  have hlaw : ∀ x : Time, Y'.law x = Y.law x := fun x => rfl
  -- hE_raw via E2 (raw form, for the transfers).
  have hE_raw : ∀ x : Time, ∃ N : Set Ω, MeasurableSet N ∧ Y.law x N = 0 ∧
      {ω | ∃ t : Time, Y'.process t ω ≠ Y.process t ω} ⊆ N :=
    fun x => Kyprianou.Ch10.Draft.disagreement_subset_null Y Y' hCad hAgree x
  -- hKern: extendedTransition agrees (⊤ case: both dirac ⊤; finite case:
  -- transition equality by Measure.map_congr + hlaw + fixed-time ae_eq).
  have hKern : ∀ (t : Time) (m : Mass),
      Kyprianou.Ch10.extendedTransition Y' t m =
        Kyprianou.Ch10.extendedTransition Y t m := by
    intro t m
    by_cases hm : m = ⊤
    · rw [hm]
      exact (Kyprianou.Ch10.extendedTransition_top Y' t).trans
        (Kyprianou.Ch10.extendedTransition_top Y t).symm
    · show (if m = ⊤ then Measure.dirac (⊤ : Mass) else transition Y' t m.toNNReal) =
        (if m = ⊤ then Measure.dirac (⊤ : Mass) else transition Y t m.toNNReal)
      rw [if_neg hm, if_neg hm]
      show (Y'.law m.toNNReal).map (Y'.process t) =
        (Y.law m.toNNReal).map (Y.process t)
      rw [hlaw]
      apply Measure.map_congr
      obtain ⟨N, _hNmeas, hN0, hNsub⟩ := hE_raw m.toNNReal
      refine MeasureTheory.mem_ae_iff.mpr ?_
      rw [Set.compl_setOf]
      apply MeasureTheory.measure_mono_null _ hN0
      intro ω hω
      exact hNsub ⟨t, hω⟩
  -- hCadlag: RC conjunct via D4' (1 line); LL conjunct via the new
  -- left-limit lemma + the 5-line a.e. wrapper (LEFT_LIMIT_SCOPE.md §(a)).
  have hLL : ∀ x : Time, ∀ᵐ ω ∂ Y'.law x, ∀ t : Time, 0 < t →
      ∃ l : Mass, Tendsto (fun s : Time => Y'.process s ω)
        (nhdsWithin t (Set.Iio t)) (nhds l) := by
    intro x
    apply Filter.Eventually.of_forall
    intro ω t ht
    exact Kyprianou.Ch10.Draft.modificationS_leftLimit Y ω t ht
  have hCadlag : Kyprianou.Ch10.StageDPathwise.HasAlmostSureCadlag Y' := by
    constructor
    · intro x
      filter_upwards with ω
      intro t
      exact Kyprianou.Ch10.Draft.modificationS_cadlag Y ω t
    · exact hLL
  -- Packages: F1 / F4 / F2 transfers to Y'.
  have hBr' : Kyprianou.Ch10.HasBranching Y' :=
    Kyprianou.Ch10.Draft.branching_transfer Y Y' hBr hlaw hE_raw
  have hPM' : Kyprianou.Ch10.HasPathMarkov Y' :=
    Kyprianou.Ch10.Draft.pathMarkov_transfer Y Y' hS Y'.measurable_coordinate
      hlaw hE_raw hKern hPM
  have hMech' : Kyprianou.Ch10.HasIdentifiedMechanism Y' T :=
    Kyprianou.Ch10.Draft.mechanism_transfer Y Y' T hMech hlaw hE_raw
  -- N-28 applied to the explicit Y'.
  obtain ⟨Ω', m', lift, X, ζ, hLift, _hζ, hLevy, hInd, hExp, hKill, hCopy, hAE'⟩ :=
    Kyprianou.Ch10.LampertiRepair.original_reverse_lamperti_complete_measurable
      T Ω m Y' hBr' hPM' hCadlag hMech'
  refine ⟨Ω', m', lift, X, ζ, hLift, hLevy, hInd, hExp, hKill, ?_, ?_⟩
  · intro x hx
    exact (hCopy x hx).trans rfl
  · intro x hx
    -- hTrans via the null-set bypass (MEASURABILITY_SCOPE.md §(e)):
    -- no measurability, no ae_map_iff, no N-05.
    have hTrans : ∀ᵐ w ∂ X.law (x : ℝ), ∀ t : Kyprianou.Ch10.Time,
        Kyprianou.Ch10.lampertiReverse Y' (lift w) t =
          Kyprianou.Ch10.lampertiReverse Y (lift w) t := by
      obtain ⟨N, hNmeas, hN0, hNsub⟩ := hE_raw x
      have hIncl : {w | ∃ t : Kyprianou.Ch10.Time,
          Kyprianou.Ch10.lampertiReverse Y' (lift w) t ≠
            Kyprianou.Ch10.lampertiReverse Y (lift w) t} ⊆ lift ⁻¹' N := by
        intro w hw
        apply hNsub
        show ∃ t : Kyprianou.Ch10.Time, Y'.process t (lift w) ≠ Y.process t (lift w)
        by_contra hcon
        -- hcon : ¬ ∃ s, ...; derive the pointwise equality directly
        -- (push_neg cannot push through the set-membership form).
        have hEq : ∀ s : Kyprianou.Ch10.Time, Y'.process s (lift w) = Y.process s (lift w) := by
          intro s
          by_contra hs
          exact hcon ⟨s, hs⟩
        have hoccFun : Kyprianou.Ch10.Clock.occupation Y'.process (lift w) =
            Kyprianou.Ch10.Clock.occupation Y.process (lift w) := by
          funext u
          unfold Kyprianou.Ch10.Clock.occupation
          apply MeasureTheory.setLIntegral_congr_fun measurableSet_Icc
          intro s _
          exact hEq (Real.toNNReal s)
        obtain ⟨t, ht⟩ := hw
        apply ht
        show (if Kyprianou.Ch10.Clock.inverse (Kyprianou.Ch10.Clock.occupation Y'.process (lift w)) (t : Kyprianou.Ch10.Mass) = ⊤ then none
            else let m := Y'.process (Kyprianou.Ch10.Clock.inverse (Kyprianou.Ch10.Clock.occupation Y'.process (lift w)) (t : Kyprianou.Ch10.Mass)).toNNReal (lift w)
              if m = ⊤ then none else some m.toReal) =
          (if Kyprianou.Ch10.Clock.inverse (Kyprianou.Ch10.Clock.occupation Y.process (lift w)) (t : Kyprianou.Ch10.Mass) = ⊤ then none
            else let m := Y.process (Kyprianou.Ch10.Clock.inverse (Kyprianou.Ch10.Clock.occupation Y.process (lift w)) (t : Kyprianou.Ch10.Mass)).toNNReal (lift w)
              if m = ⊤ then none else some m.toReal)
        rw [hoccFun, hEq (Kyprianou.Ch10.Clock.inverse (Kyprianou.Ch10.Clock.occupation Y.process (lift w)) (t : Kyprianou.Ch10.Mass)).toNNReal]
      have hNull : (X.law (x : ℝ)) (lift ⁻¹' N) = 0 := by
        rw [← MeasureTheory.Measure.map_apply hLift hNmeas, hCopy x hx, hlaw x]
        exact hN0
      have hFail : (X.law (x : ℝ)) {w | ∃ t : Kyprianou.Ch10.Time,
          Kyprianou.Ch10.lampertiReverse Y' (lift w) t ≠
            Kyprianou.Ch10.lampertiReverse Y (lift w) t} = 0 :=
        MeasureTheory.measure_mono_null hIncl hNull
      rw [MeasureTheory.ae_iff]
      have hset : {w | ¬ ∀ t : Kyprianou.Ch10.Time,
          Kyprianou.Ch10.lampertiReverse Y' (lift w) t =
            Kyprianou.Ch10.lampertiReverse Y (lift w) t} =
          {w | ∃ t : Kyprianou.Ch10.Time,
            Kyprianou.Ch10.lampertiReverse Y' (lift w) t ≠
              Kyprianou.Ch10.lampertiReverse Y (lift w) t} := by
        ext w
        simp only [Set.mem_setOf_eq, ne_eq, not_forall]
      rw [hset]
      exact hFail
    filter_upwards [hAE' x hx, hTrans] with ω ha hb
    intro t
    exact (ha t).trans (hb t)
