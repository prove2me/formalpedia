-- Prove2me | solution 1 for Kyprianou.Ch05.levyIrregularTailClocksV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:37:30.118992+00:00
-- url     : https://prove2.me/submissions/bf63f7ef-4bb6-4595-bcf8-72ee45dfc337

import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_1a.hex_b3.Thm_Kyprianou_Ch05_levyCountableHitClockV1
import Theorems.hex_61.hex_e1.Thm_Kyprianou_Ch05_levyIrregularCountableHitAttainedV1
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch03_quasiLeftContinuousAlongStoppingTimes
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The limiting irregular tail clock is a strictly later zero-valued
return, by quasi-left-continuity at its finite limit. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (y : ℕ → ℝ) (hy : ∀ n, y n ≠ 0) (hy0 : Tendsto y atTop (nhds 0))
    (hirreg : P {w | (⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y j} w) = 0} = 0) :
    let Tn := fun n w => ⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y (n+j)} w
    let T := fun w => ⨆ n : ℕ, Tn n w
    (∀ n, IsStoppingTime F (Tn n)) ∧ IsStoppingTime F T ∧
    (∀ w, Monotone (fun n => Tn n w)) ∧
    (∀ᵐ w ∂P, (∀ n, Tn n w ≠ ⊤ →
      ∃ j, n ≤ j ∧ X ((Tn n w).untopD 0) w = y j) ∧
      (T w ≠ ⊤ → 0 < T w ∧ X ((T w).untopD 0) w = 0 ∧
        ∀ n, Tn n w < T w)) := by
  let Tn (n : ℕ) (w : Ω) := ⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y (n+j)} w
  let T (w : Ω) := ⨆ n : ℕ, Tn n w
  have ht (n : ℕ) : IsStoppingTime F (Tn n) :=
    Kyprianou.Ch05.levyCountableHitClockV1 P F X hX hF (fun j => y (n+j))
  have hT : IsStoppingTime F T := by
    intro t
    have he : {w | T w ≤ (t : WithTop ℝ≥0)} =
        ⋂ n : ℕ, {w | Tn n w ≤ (t : WithTop ℝ≥0)} := by
      ext w
      simp only [T, mem_ofPred_eq, mem_iInter, iSup_le_iff]
    rw [he]
    exact MeasurableSet.iInter (fun n => ht n t)
  have hm (w : Ω) : Monotone (fun n => Tn n w) := by
    intro a b hab
    apply le_iInf
    intro j
    have he : a + (b-a+j) = b+j := by omega
    have hh := iInf_le (fun i => Kyprianou.Ch03.firstHittingTime X {y (a+i)} w) (b-a+j)
    simpa only [he] using hh
  have hz (n : ℕ) : P {w | Tn n w = 0} = 0 := by
    apply measure_mono_null _ hirreg
    intro w hw
    change Tn n w = 0 at hw
    have h := hm w (Nat.zero_le n)
    change Tn 0 w ≤ Tn n w at h
    rw [hw] at h
    have h0 := le_antisymm h bot_le
    simpa [Tn] using h0
  have htail (n : ℕ) : Tendsto (fun j => y (n+j)) atTop (nhds 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hy0 ε hε
    exact ⟨N, fun j hj => hN _ (by omega)⟩
  have hatt (n : ℕ) := Kyprianou.Ch05.levyIrregularCountableHitAttainedV1
    P F X hX hF (fun j => y (n+j)) (htail n) (hz n)
  have hcoe (t : WithTop ℝ≥0) (h : t ≠ ⊤) :
      t = ((t.untopD 0 : ℝ≥0) : WithTop ℝ≥0) := by
    induction t using WithTop.recTopCoe with
    | top => exact (h rfl).elim
    | coe r => rfl
  have hQLC := (Kyprianou.Ch03.quasiLeftContinuousAlongStoppingTimes P F X hX hF
    T Tn (fun w => (T w).untopD 0) (fun n w => (Tn n w).untopD 0)
    (fun w h => hcoe (T w) (by simpa using h))
    (fun n w h => hcoe (Tn n w) (by simpa using h))
    hT ht (Eventually.of_forall hm)
    (Eventually.of_forall fun w => tendsto_atTop_iSup (hm w))).1
  have hpos : ∀ᵐ w ∂P, Tn 0 w ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using hz 0
  change (∀ n, IsStoppingTime F (Tn n)) ∧ IsStoppingTime F T ∧
    (∀ w, Monotone (fun n => Tn n w)) ∧
    (∀ᵐ w ∂P, (∀ n, Tn n w ≠ ⊤ →
      ∃ j, n ≤ j ∧ X ((Tn n w).untopD 0) w = y j) ∧
      (T w ≠ ⊤ → 0 < T w ∧ X ((T w).untopD 0) w = 0 ∧
        ∀ n, Tn n w < T w))
  refine ⟨ht,hT,hm,?_⟩
  filter_upwards [ae_all_iff.2 hatt,hQLC,hpos] with w hw hq hp
  have hlevels (n : ℕ) (hf : Tn n w ≠ ⊤) :
      ∃ j, n ≤ j ∧ X ((Tn n w).untopD 0) w = y j := by
    obtain ⟨j,hj⟩ := hw n hf
    exact ⟨n+j,by omega,hj⟩
  refine ⟨hlevels, ?_⟩
  intro hf
  have hle (n : ℕ) : Tn n w ≤ T w := le_iSup (fun n => Tn n w) n
  have hfin (n : ℕ) : Tn n w ≠ ⊤ := ne_top_of_le_ne_top hf (hle n)
  have hconv : Tendsto (fun n => X ((Tn n w).untopD 0) w) atTop (nhds 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hy0 ε hε
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨j,hj,he⟩ := hlevels n (hfin n)
    rw [he]
    exact hN j (hn.trans hj)
  have hx : X ((T w).untopD 0) w = 0 :=
    tendsto_nhds_unique (hq (by simpa using hf)) hconv
  refine ⟨(bot_lt_iff_ne_bot.mpr hp).trans_le (hle 0),hx,?_⟩
  intro n
  apply lt_of_le_of_ne (hle n)
  intro he
  obtain ⟨j,_,hj⟩ := hlevels n (hfin n)
  rw [he,hx] at hj
  exact hy j hj.symm
