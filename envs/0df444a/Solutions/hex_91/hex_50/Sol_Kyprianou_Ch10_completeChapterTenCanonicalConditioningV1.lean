-- Prove2me | solution 1 for Kyprianou.Ch10.completeChapterTenCanonicalConditioningV1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T18:15:04.431671+00:00
-- url     : https://prove2.me/submissions/94166ecd-906d-4b32-bbbb-a27491818da2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity
import Theorems.hex_6b.hex_15.Thm_Kyprianou_Ch10_Draft_result_10_1
import Theorems.hex_b5.hex_ce.Thm_Kyprianou_Ch10_Draft_result_10_2
import Theorems.hex_6d.hex_bb.Thm_Kyprianou_Ch10_Draft_result_10_3
import Theorems.hex_80.hex_2e.Thm_Kyprianou_Ch10_Draft_result_10_5
import Theorems.hex_46.hex_22.Thm_Kyprianou_Ch10_Draft_result_10_6
import Theorems.hex_ed.hex_e3.Thm_Kyprianou_Ch10_Draft_result_10_7
import Theorems.hex_e4.hex_d8.Thm_Kyprianou_Ch10_Draft_result_10_8
import Theorems.hex_8c.hex_1f.Thm_Kyprianou_Ch10_Draft_result_10_9
import Theorems.hex_db.hex_04.Thm_Kyprianou_Ch10_Draft_result_10_10
import Theorems.hex_4d.hex_7c.Thm_Kyprianou_Ch10_Draft_result_10_11
import Theorems.hex_82.hex_b5.Thm_Kyprianou_Ch10_result_10_12_v2
import Theorems.hex_21.hex_22.Thm_Kyprianou_Ch10_Draft_result_10_13
import Theorems.hex_80.hex_76.Thm_Kyprianou_Ch10_Draft_result_10_14
import Theorems.hex_b2.hex_cf.Thm_Kyprianou_Ch10_Draft_exercise_10_1
import Theorems.hex_cf.hex_26.Thm_Kyprianou_Ch10_Draft_exercise_10_2
import Theorems.hex_9f.hex_ec.Thm_Kyprianou_Ch10_Draft_exercise_10_3
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (populationDensity conditional extinction)

theorem solution :
    Kyprianou.Ch10.StageD1Certificates.certTheorem10_1 ∧
    Kyprianou.Ch10.StageD1Certificates.certTheorem10_2 ∧
    Kyprianou.Ch10.StageD1Certificates.certTheorem10_3 ∧
    Kyprianou.Ch10.StageD1Certificates.certTheorem10_5 ∧
    Kyprianou.Ch10.StageD1Certificates.certCorollary10_6 ∧
    Kyprianou.Ch10.StageD1Certificates.certTheorem10_7 ∧
    Kyprianou.Ch10.StageD1Certificates.certCorollary10_8 ∧
    Kyprianou.Ch10.StageD1Certificates.certCorollary10_9 ∧
    Kyprianou.Ch10.StageE1.theorem10_10_corrected_coupled_source_type ∧
    Kyprianou.Ch10.StageD1Certificates.certLemma10_11 ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      MechanismGrows T → GreyAtInfinity T →
      ∀ x : Time, 0 < x →
        ∃ (ν : Measure (Time → Mass)) (U : (Time → Mass) → Time → Mass)
          (F : Filtration Time m),
          IsProbabilityMeasure ν ∧ (∀ t : Time, Measurable (fun p => U p t)) ∧
          (∀ t : Time, ν.map (fun p => fun s : Iic t => U p s) =
            ((Y.law x).withDensity (populationDensity Y ρ x t)).map
              (fun w => fun s : Iic t => Y.process s.1 w)) ∧
          (∀ (t : Time) (A : Set Ω), MeasurableSet[naturalPast Y t] A →
            Tendsto (fun s : Time => conditional (Y.law x) A
              {w | (t : Mass)+(s : Mass) < extinction Y w}) atTop
              (nhds (((Y.law x).withDensity (populationDensity Y ρ x t)) A))) ∧
          (∀ᵐ p ∂ν, ∀ t : Time, U p t ≠ 0) ∧
          (∀ t : Time, F t = naturalPast Y t) ∧ OriginalLawMartingaleClause Y F ρ x) ∧
    Kyprianou.Ch10.StageD1Certificates.certLemma10_13 ∧
    Kyprianou.Ch10.StageD1Certificates.certLemma10_14 ∧
    Kyprianou.Ch10.StageD1Certificates.certExercise10_1 ∧
    Kyprianou.Ch10.StageD1Certificates.certExercise10_2 ∧
    Kyprianou.Ch10.StageD1Certificates.certExercise10_3 := by
  exact ⟨Kyprianou.Ch10.Draft.result_10_1,
    Kyprianou.Ch10.Draft.result_10_2,
    Kyprianou.Ch10.Draft.result_10_3,
    Kyprianou.Ch10.Draft.result_10_5,
    Kyprianou.Ch10.Draft.result_10_6,
    Kyprianou.Ch10.Draft.result_10_7,
    Kyprianou.Ch10.Draft.result_10_8,
    Kyprianou.Ch10.Draft.result_10_9,
    Kyprianou.Ch10.Draft.result_10_10,
    Kyprianou.Ch10.Draft.result_10_11,
    Kyprianou.Ch10.result_10_12_v2,
    Kyprianou.Ch10.Draft.result_10_13,
    Kyprianou.Ch10.Draft.result_10_14,
    Kyprianou.Ch10.Draft.exercise_10_1,
    Kyprianou.Ch10.Draft.exercise_10_2,
    Kyprianou.Ch10.Draft.exercise_10_3⟩
