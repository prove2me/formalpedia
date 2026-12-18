-- Prove2me | solution 1 for OracleDistill.lemma_20
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:14:25.392521+00:00
-- url     : https://prove2.me/submissions/2f072145-b0a8-4e25-8848-e1a0fa9cd2f7

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Theorems.hex_e1.hex_a2.Thm_OracleDistill_lemma_23

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace L20

lemma peff_strictMono : StrictMonoOn peffOf (Set.Ioo 0 (3 / 4)) := by
  intro p hp p' hp' h
  unfold peffOf
  nlinarith [hp.1, hp.2, hp'.1, hp'.2]

lemma peff_mem {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (3 / 4)) : peffOf p ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  unfold peffOf
  constructor
  · nlinarith [hp.1, hp.2]
  · nlinarith [hp.1, hp.2, sq_nonneg (4 * p / 3 - 1)]

lemma peff_surj {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ p ∈ Set.Ioo (0 : ℝ) (3 / 4), peffOf p = q := by
  set s := Real.sqrt (1 - 2 * q) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - 2 * q := Real.sq_sqrt (by linarith [hq.2])
  have hs1 : s < 1 := by
    rw [hs, Real.sqrt_lt' (by norm_num)]; linarith [hq.1]
  have hspos : 0 < s := Real.sqrt_pos.mpr (by linarith [hq.2])
  refine ⟨3 * (1 - s) / 4, ⟨by linarith, by linarith⟩, ?_⟩
  unfold peffOf
  nlinarith [hs2]

end L20

/-- **Lemma 20** (Threshold equation; arXiv:2609.31596v1, Lemma 20, p. 56). Let constants
`α, α_seq, h > 0, B ≥ 0, ν ≥ 0` satisfy (i) `0 < α < α_seq ≤ 1/2`, or (ii) `0 < α ≤ 1/2`,
`α_seq = 1`, and `h + ν > B − 1`. Then there is a unique `p_th ∈ (0, 3/4)` solving
`min{B + E₀, D(α_seq‖p_eff)} = h + ν` with `p_eff < α_seq` (C39), `p_eff` and `E₀` (over
`[α, α_seq]`) at `p_th`. Moreover, a constant error rate `p ∈ (0, 3/4)` lies below `p_th` if and only
if `p_eff ≤ α_seq` and `min{B + E₀, D(α_seq‖p_eff)} > h + ν` (C40), now at `p`.

`thr` is defined as the supremum of the rates satisfying (C40); the statement asserts it is that
unique solution. -/
theorem solution (α αseq h B ν : ℝ) (hh : 0 < h) (hB : 0 ≤ B) (hν : 0 ≤ ν)
    (hcond : (0 < α ∧ α < αseq ∧ αseq ≤ 1 / 2) ∨ (0 < α ∧ α ≤ 1 / 2 ∧ αseq = 1 ∧ B - 1 < h + ν)) :
    (∃! p : ℝ, p ∈ Set.Ioo 0 (3 / 4) ∧ ThrSolves α αseq h B ν p) ∧
    thr α αseq h B ν ∈ Set.Ioo 0 (3 / 4) ∧ ThrSolves α αseq h B ν (thr α αseq h B ν) ∧
    ∀ p ∈ Set.Ioo (0 : ℝ) (3 / 4), (p < thr α αseq h B ν ↔ BelowThr α αseq h B ν p) := by
  -- the data of Lemma 23 with `λ₁ = α`, `λ₂ = α_seq`, `c = B`, `t = h + ν`
  have hα0 : 0 < α := by rcases hcond with h1 | h1 <;> exact h1.1
  have hαs : α < αseq := by
    rcases hcond with h1 | h1
    · exact h1.2.1
    · rw [h1.2.2.1]; linarith [h1.2.1]
  have hαs1 : αseq ≤ 1 := by
    rcases hcond with h1 | h1
    · linarith [h1.2.2]
    · rw [h1.2.2.1]
  have ht : 0 < h + ν := by linarith
  have hc23 : αseq ≤ 1 / 2 ∨ (αseq = 1 ∧ α ≤ 1 / 2 ∧ B - 1 < h + ν) := by
    rcases hcond with h1 | h1
    · exact Or.inl h1.2.2
    · exact Or.inr ⟨h1.2.2.1, h1.2.1, h1.2.2.2⟩
  have h23 := lemma_23 α αseq hα0 hαs hαs1
  dsimp only at h23
  obtain ⟨-, hex, hchar⟩ := h23
  obtain ⟨ps, ⟨hps, hpseq⟩, -⟩ := hex B (h + ν) hB ht hc23
  have hchar' := hchar B (h + ν) hB ht hc23 ps hps hpseq
  set pb := min αseq (1 / 2) with hpb
  have hpb2 : pb ≤ 1 / 2 := min_le_right _ _
  have hps2 : ps < 1 / 2 := lt_of_lt_of_le hps.2 hpb2
  -- the threshold in terms of `p`
  obtain ⟨pstar, hpstar, hpstareq⟩ := L20.peff_surj ⟨hps.1, hps2⟩
  -- (C40) ⟺ `p < p*`
  have hbelow : ∀ p ∈ Set.Ioo (0 : ℝ) (3 / 4), BelowThr α αseq h B ν p ↔ p < pstar := by
    intro p hp
    have hq := L20.peff_mem hp
    unfold BelowThr E0
    constructor
    · rintro ⟨hq1, hq2⟩
      have hqpb : peffOf p ≤ pb := le_min hq1 hq.2.le
      have := (hchar' (peffOf p) ⟨hq.1, hqpb⟩).mp (by exact_mod_cast hq2)
      rw [← hpstareq] at this
      by_contra hcon
      push_neg at hcon
      rcases eq_or_lt_of_le hcon with he | hlt
      · rw [he] at this; exact lt_irrefl _ this
      · exact lt_irrefl _ (this.trans (L20.peff_strictMono hpstar hp hlt))
    · intro hlt
      have hql : peffOf p < ps := by
        rw [← hpstareq]; exact L20.peff_strictMono hp hpstar hlt
      have hqpb : peffOf p ≤ pb := (hql.trans hps.2).le
      refine ⟨hqpb.trans (min_le_left _ _), ?_⟩
      have := (hchar' (peffOf p) ⟨hq.1, hqpb⟩).mpr hql
      exact_mod_cast this
  -- (C39) ⟺ `p = p*`
  have hsolves : ∀ p ∈ Set.Ioo (0 : ℝ) (3 / 4), ThrSolves α αseq h B ν p ↔ p = pstar := by
    intro p hp
    have hq := L20.peff_mem hp
    unfold ThrSolves E0
    constructor
    · rintro ⟨hq1, hq2⟩
      have hqpb : peffOf p < pb := lt_min hq1 hq.2
      obtain ⟨ps', -, hps'u⟩ := hex B (h + ν) hB ht hc23
      have e1 := hps'u (peffOf p) ⟨⟨hq.1, hqpb⟩, by exact_mod_cast hq2⟩
      have e2 := hps'u ps ⟨hps, hpseq⟩
      have hqe : peffOf p = peffOf pstar := by rw [e1, hpstareq, e2]
      exact L20.peff_strictMono.injOn hp hpstar hqe
    · intro hpe
      rw [hpe, hpstareq]
      refine ⟨lt_of_lt_of_le hps.2 (min_le_left _ _), ?_⟩
      exact_mod_cast hpseq
  -- the threshold `thr` is `p*`
  have hset : {p : ℝ | p ∈ Set.Ioo 0 (3 / 4) ∧ BelowThr α αseq h B ν p} = Set.Ioo 0 pstar := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_Ioo]
    constructor
    · rintro ⟨hp, hb⟩
      exact ⟨hp.1, (hbelow p hp).mp hb⟩
    · rintro ⟨hp0, hp1⟩
      have hp : p ∈ Set.Ioo (0 : ℝ) (3 / 4) := ⟨hp0, hp1.trans hpstar.2⟩
      exact ⟨hp, (hbelow p hp).mpr hp1⟩
  have hthr : thr α αseq h B ν = pstar := by
    unfold thr
    rw [hset, csSup_Ioo hpstar.1]
  refine ⟨⟨pstar, ⟨hpstar, (hsolves pstar hpstar).mpr rfl⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro p ⟨hp, hs⟩
    exact (hsolves p hp).mp hs
  · rw [hthr]; exact hpstar
  · rw [hthr]; exact (hsolves pstar hpstar).mpr rfl
  · intro p hp
    rw [hthr, hbelow p hp]

