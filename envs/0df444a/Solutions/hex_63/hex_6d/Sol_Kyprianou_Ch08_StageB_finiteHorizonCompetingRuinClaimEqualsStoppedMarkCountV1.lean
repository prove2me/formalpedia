-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.finiteHorizonCompetingRuinClaimEqualsStoppedMarkCountV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:52:23.963244+00:00
-- url     : https://prove2.me/submissions/0686d951-bbbd-4a59-8c16-efbafc42ec7f

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_a8.hex_4b.Thm_Kyprianou_Ch08_StageB_competingReserveLeftLimitAndUniqueJumpV1
import Theorems.hex_44.hex_d3.Thm_Kyprianou_Ch08_StageB_componentClaimPrePost_iff_stoppedStrictMarkV1
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} (n : ℕ) (C : CompetingRiskPathData Ω n) (i : Fin n)
    (x : ℝ) (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) (w : Ω) (H : ℝ≥0)
    (hCad : ∀ j : Fin n, ProbabilityTheory.IsCadlag (fun t => C.component j t w)) :
    let Y := shifted C.total x
    let τ := tauMinus Y 0 w
    let L := fun t => Function.leftLim (fun u => Y u w) t
    let Z := fun t => C.component i t w - Function.leftLim (fun u => C.component i u w) t
    Measurable L → Measurable Z →
    (∀ (t : ℝ≥0), 0 < t → Z t ≠ 0 → ∀ j : Fin n, j ≠ i →
      C.component j t w - Function.leftLim (fun u => C.component j u w) t = 0) →
    (∀ (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ τ → Z t ≠ 0 → L t + Z t ≠ 0) →
    let N := (Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ Z t ≠ 0}).map (fun t => (t,Z t))
    N {p : ℝ≥0 × ℝ | p.1 ≤ H ∧ (p.1 : WithTop ℝ≥0) ≤ τ ∧
      L p.1 + p.2 < 0 ∧ (L p.1,L p.1 + p.2) ∈ A} =
      if ComponentClaimPrePost n C i x A w ∧ τ ≤ (H : WithTop ℝ≥0) then 1 else 0 := by
  classical
  intro Y τ L Z hLm hZm hDisj hZero N
  let K : Set (ℝ≥0 × ℝ) := {p | p.1 ≤ H ∧ (p.1 : WithTop ℝ≥0) ≤ τ ∧
    L p.1+p.2 < 0 ∧ (L p.1,L p.1+p.2) ∈ A}
  let E : Set ℝ≥0 := {t | 0 < t ∧ (t : WithTop ℝ≥0) ≤ τ ∧ Z t ≠ 0 ∧
    L t+Z t < 0 ∧ (L t,L t+Z t) ∈ A ∧ t ≤ H}
  have hK : MeasurableSet K := by
    have hV : Measurable (fun p : ℝ≥0 × ℝ => L p.1+p.2) := (hLm.comp measurable_fst).add measurable_snd
    exact (measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_le measurable_fst.withTop_coe measurable_const).inter
        ((measurableSet_lt hV measurable_const).inter
          (hA.preimage ((hLm.comp measurable_fst).prodMk hV))))
  have hMap : Measurable fun t : ℝ≥0 => (t,Z t) := measurable_id.prodMk hZm
  have hCount : N K = Measure.count E := by
    change (Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ Z t ≠ 0}).map (fun t => (t,Z t)) K = _
    rw [Measure.map_apply hMap hK,Measure.restrict_apply (hK.preimage hMap)]
    congr 1
    ext t
    simp only [mem_inter_iff,mem_preimage,K,E,mem_ofPred_eq]
    tauto
  have hτEq (t : ℝ≥0) (ht : 0 < t) (hle : (t : WithTop ℝ≥0) ≤ τ)
      (hz : Z t ≠ 0) (hneg : L t+Z t < 0) : (t : WithTop ℝ≥0) = τ := by
    have he := (competingReserveLeftLimitAndUniqueJumpV1 n C x w hCad t ht i (hDisj t ht hz)).2
    change Y t w = L t+Z t at he
    have hn : Y t w < 0 := he.symm ▸ hneg
    have hm : (t : WithTop ℝ≥0) ∈
        {v : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = v ∧ Y u w < 0} :=
      ⟨t,ht,rfl,hn⟩
    exact le_antisymm hle (sInf_le hm)
  have hEquiv := componentClaimPrePost_iff_stoppedStrictMarkV1 n C i x A w hCad hDisj hZero
  have hTrue : E.Nonempty ↔ ComponentClaimPrePost n C i x A w ∧ τ ≤ (H : WithTop ℝ≥0) := by
    constructor
    · rintro ⟨t,ht,hle,hz,hneg,ha,hH⟩
      exact ⟨hEquiv.mpr ⟨t,ht,hle,hz,hneg,ha⟩,
        (hτEq t ht hle hz hneg).symm.le.trans (WithTop.coe_le_coe.mpr hH)⟩
    · rintro ⟨h,hH⟩
      obtain ⟨t,ht,hle,hz,hneg,ha⟩ := hEquiv.mp h
      exact ⟨t,ht,hle,hz,hneg,ha,WithTop.coe_le_coe.mp (hle.trans hH)⟩
  change N K = _
  rw [hCount]
  by_cases hNe : E.Nonempty
  · obtain ⟨t,ht⟩ := hNe
    have hs (u : ℝ≥0) (hu : u ∈ E) : u = t :=
      WithTop.coe_inj.mp ((hτEq u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1).trans
        (hτEq t ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1).symm)
    have hsing : E = {t} := Set.eq_singleton_iff_unique_mem.mpr ⟨ht,hs⟩
    rw [if_pos (hTrue.mp ⟨t,ht⟩), hsing, Measure.count_singleton]
  · rw [if_neg (fun h => hNe (hTrue.mpr h)), Set.not_nonempty_iff_eq_empty.mp hNe, measure_empty]
