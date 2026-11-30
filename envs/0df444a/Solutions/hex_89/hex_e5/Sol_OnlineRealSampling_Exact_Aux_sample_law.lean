-- Prove2me | solution 1 for OnlineRealSampling.Exact.Aux.sample_law
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:49:46.852247+00:00
-- url     : https://prove2.me/submissions/8791e6e3-26b0-4687-9ed4-285032676565

import Mathlib
import Definitions.hex_d5.hex_23.Def_OnlineRealSampling_Exact_Algorithms
import Theorems.hex_fa.hex_eb.Thm_OnlineRealSampling_Exact_proposition_5_3
import Theorems.hex_2f.hex_e2.Thm_OnlineRealSampling_Exact_Aux_recycle_halts

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.F7SL
open OnlineRealSampling.Exact

lemma key (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M Δ : ℕ) (p : ℕ × (ℕ → Bool))
    (c : Config ISState) (hc : intervalSampleOn w O.toOracleAccess M p = some c)
    (hpos : 0 < pmf O.F c.st.lo) :
    ∃ out, sampleOn w O.toOracleAccess M Δ p = some out ∧ out.X = c.st.lo := by
  classical
  have hH := Aux.recycle_halts w O hO p.1 M Δ c.st.lo c.st.r c.st.bs hpos (fun j => p.2 (c.pos + j))
  obtain ⟨c2, hr⟩ : ∃ c2, (recycle w).run O.toOracleAccess w (fun j => p.2 (c.pos + j))
      (RecState.init p.1 M Δ c.st.lo c.st.r c.st.bs) = some c2 := by
    unfold Machine.run; rw [dif_pos hH]; exact ⟨_, rfl⟩
  unfold intervalSampleOn at hc
  unfold sampleOn sampleRun
  rw [hc]
  simp only
  rw [hr]
  exact ⟨_, rfl, rfl⟩

lemma rev (w : ℕ) (O : OracleAccess) (M Δ : ℕ) (p : ℕ × (ℕ → Bool)) (out : SampleOut)
    (h : sampleOn w O M Δ p = some out) :
    ∃ c, intervalSampleOn w O M p = some c ∧ c.st.lo = out.X := by
  unfold sampleOn sampleRun at h
  unfold intervalSampleOn
  cases hc : (intervalSample w).run O w p.2 (ISState.init p.1 M) with
  | none => rw [hc] at h; simp at h
  | some c1 =>
    rw [hc] at h
    simp only at h
    cases hr : (recycle w).run O w (fun j => p.2 (c1.pos + j))
        (RecState.init p.1 M Δ c1.st.lo c1.st.r c1.st.bs) with
    | none => rw [hr] at h; simp at h
    | some c2 =>
      rw [hr] at h
      simp only [Option.some.injEq] at h
      exact ⟨c1, rfl, by rw [← h]⟩

end OnlineRealSampling.Exact.F7SL

open OnlineRealSampling.Exact

theorem solution (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M Δ : ℕ) (hM : 1 ≤ M) :
    stepMeasure M {p | sampleOn w O.toOracleAccess M Δ p = none} = 0 ∧
      ∀ x : ℕ, stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) =
        ENNReal.ofReal (pmf O.F x) := by
  obtain ⟨ha, hb, -⟩ := proposition_5_3 w O hO M hM
  constructor
  · have h1 := ae_iff.1 ha
    apply measure_mono_null (t := {p | ¬ ∃ c : Config ISState,
        intervalSampleOn w O.toOracleAccess M p = some c ∧
        cdfPrev O.F c.st.lo ≤ Qvar M p.1 p.2 ∧ Qvar M p.1 p.2 ≤ O.F c.st.lo ∧
        ∀ y : ℕ, cdfPrev O.F y ≤ Qvar M p.1 p.2 → Qvar M p.1 p.2 ≤ O.F y → y = c.st.lo} ∪
        ⋃ x : ℕ, {p | p ∈ isEvent w O.toOracleAccess M x ∧ pmf O.F x ≤ 0})
    · intro p hp
      simp only [Set.mem_setOf_eq] at hp
      by_cases hP : ∃ c : Config ISState,
        intervalSampleOn w O.toOracleAccess M p = some c ∧
        cdfPrev O.F c.st.lo ≤ Qvar M p.1 p.2 ∧ Qvar M p.1 p.2 ≤ O.F c.st.lo ∧
        ∀ y : ℕ, cdfPrev O.F y ≤ Qvar M p.1 p.2 → Qvar M p.1 p.2 ≤ O.F y → y = c.st.lo
      · obtain ⟨c, hc, -⟩ := hP
        right
        refine Set.mem_iUnion.2 ⟨c.st.lo, ⟨c, hc, rfl⟩, ?_⟩
        by_contra hneg
        obtain ⟨out, hout, -⟩ := F7SL.key w O hO M Δ p c hc (lt_of_not_ge hneg)
        rw [hout] at hp; cases hp
      · exact Or.inl hP
    · refine measure_union_null h1 (measure_iUnion_null fun x => ?_)
      by_cases hx : pmf O.F x ≤ 0
      · apply measure_mono_null (t := isEvent w O.toOracleAccess M x)
        · intro p hp; exact hp.1
        · rw [hb x, ENNReal.ofReal_of_nonpos hx]
      · apply measure_mono_null (t := ∅) _ measure_empty
        intro p hp; exact absurd hp.2 hx
  · intro x
    have hsub : sampleEvent w O.toOracleAccess M Δ x ⊆ isEvent w O.toOracleAccess M x := by
      rintro p ⟨out, hout, rfl⟩
      exact F7SL.rev w _ M Δ p out hout
    by_cases hx : 0 < pmf O.F x
    · have heq : sampleEvent w O.toOracleAccess M Δ x = isEvent w O.toOracleAccess M x := by
        apply le_antisymm hsub
        rintro p ⟨c, hc, rfl⟩
        exact F7SL.key w O hO M Δ p c hc hx
      rw [heq, hb x]
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hx)]
      apply le_antisymm _ (zero_le')
      calc stepMeasure M (sampleEvent w O.toOracleAccess M Δ x)
          ≤ stepMeasure M (isEvent w O.toOracleAccess M x) := measure_mono hsub
        _ = 0 := by rw [hb x, ENNReal.ofReal_of_nonpos (le_of_not_gt hx)]
