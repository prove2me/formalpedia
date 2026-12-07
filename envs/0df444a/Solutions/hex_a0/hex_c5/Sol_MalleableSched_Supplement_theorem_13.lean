-- Prove2me | solution 1 for MalleableSched.Supplement.theorem_13
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:54:02.19233+00:00
-- url     : https://prove2.me/submissions/19f757c6-dd28-4809-a3d8-42375a5d8eae

import Mathlib
import Definitions.hex_27.hex_b8.Def_MalleableSched_Model
import Definitions.hex_9b.hex_a0.Def_MalleableSched_Supplement_ScaledMatroid

open scoped ENNReal

open MalleableSched
open MalleableSched.Supplement

/-- **Theorem 13 (Step 3a: the merged assignment has maximum load at most 4C).**
Fotakis, Matuschke & Papadigenopoulos, *Assigning and Scheduling Generalized Malleable Jobs under
Subadditive or Submodular Processing Speeds*, arXiv:2111.06225v2, Theorem 13, p.13: "If the
algorithm reaches Step 3a, it constructs an assignment of maximum machine load at most 4C."

Setting (§3, pp.10–11): every job `j` has a matroid `F_j` on the machines and a quota `q_j > 0`,
with speed `g_j(S) = r_j(S)/q_j`; `C > 0` is the target load, `t_j = ⌈q_j/C⌉`,
`J1 = {j : t_j = 1}`, `J2 = J \ J1`. "The algorithm reaches Step 3a" means Step 1 produced `S¹`
(single machines `i1 j` for `j ∈ J1`, load at most `2C`) and Step 2 produced `B ∈ F′ ∩ F″` with
`|B| = Σ_{j∈J2} t_j`. The constructed assignment is `S¹` on `J1` and `S²_j = {i : (i, j) ∈ B}` on
`J2`.

**Formalization Note.** Jobs `Fin n`, machines `Fin m`; processing times and loads are in `ℝ≥0∞`
(`procTime`, `maxLoad` of the base model), so `f_j(S) = q_j / r_j(S)` and `= ∞` when `r_j(S) = 0`.
`q_j > 0` is assumed (the paper writes `q_j ∈ ℝ≥0`, but `r_j/q_j` is a scaled matroid rank only for
`q_j > 0`). Step 1's and Step 2's outputs are hypotheses (`IsStep1Output`, `IsStep2Output`); any
`S¹` with load at most `2C` is admitted. -/
theorem solution {n m : ℕ} (F : Fin n → Finset (Finset (Fin m))) (hF : ∀ j, IsMatroid (F j))
    (q : Fin n → ℝ) (hq : ∀ j, 0 < q j) (C : ℝ) (hC : 0 < C)
    (i1 : Fin n → Fin m) (h1 : IsStep1Output (matroidSpeed F q) (quotaCount q C) i1 C)
    (B : Finset (Fin m × Fin n)) (hB : IsStep2Output F (quotaCount q C) B) :
    IsAssignment (step3aAssignment (quotaCount q C) i1 B) ∧
      maxLoad (matroidSpeed F q) (step3aAssignment (quotaCount q C) i1 B) ≤
        ENNReal.ofReal (4 * C) := by
          obtain ⟨hB1, hB2, hB3, hB4⟩ := hB
          set t := quotaCount q C with ht
          have hslice_card : ∀ j, (jobSlice B j).card = (B.filter (fun p => p.2 = j)).card := by
            intro j
            unfold jobSlice
            apply Finset.card_image_of_injOn
            intro p hp p' hp' hpp
            simp only [Finset.coe_filter, Set.mem_setOf_eq] at hp hp'
            exact Prod.ext hpp (hp.2.trans hp'.2.symm)
          have hcardB : B.card = ∑ j ∈ Finset.univ.filter (fun j => t j ≠ 1), (jobSlice B j).card := by
            rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ.filter (fun j => t j ≠ 1))]
            · simp only [hslice_card]
            · intro p hp
              simp [hB1 p hp]
          have hcardeq : ∀ j, t j ≠ 1 → (jobSlice B j).card = t j := by
            have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ.filter (fun j => t j ≠ 1))
              (f := fun j => (jobSlice B j).card) (g := t) (fun j hj => (hB2 j (by simpa using hj)).2)).mp
              (by rw [← hcardB, hB4])
            intro j hj
            exact this j (by simpa using hj)
          have htpos : ∀ j, 1 ≤ t j := by
            intro j
            simp only [ht, quotaCount]
            have : 0 < q j / C := div_pos (hq j) hC
            exact Nat.one_le_iff_ne_zero.mpr (by
              intro h0
              rw [Nat.ceil_eq_zero] at h0
              linarith)
          have hproc : ∀ j, t j ≠ 1 → procTime (matroidSpeed F q) j (jobSlice B j) ≤ ENNReal.ofReal C := by
            intro j hj
            have hrank : t j ≤ rank (F j) (jobSlice B j) := by
              rw [← hcardeq j hj]
              unfold rank
              apply Finset.le_sup (f := Finset.card)
              simp [(hB2 j hj).1]
            have hqt : q j / C ≤ (t j : ℝ) := Nat.le_ceil _
            have hr : q j / C ≤ (rank (F j) (jobSlice B j) : ℝ) :=
              hqt.trans (by exact_mod_cast hrank)
            unfold procTime matroidSpeed
            have hC' : ENNReal.ofReal C = (ENNReal.ofReal C⁻¹)⁻¹ := by
              rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hC), inv_inv]
            rw [hC', ENNReal.inv_le_inv]
            apply ENNReal.ofReal_le_ofReal
            rw [le_div_iff₀ (hq j)]
            rw [div_le_iff₀ hC] at hr
            rw [inv_mul_le_iff₀ hC]
            linarith
          refine ⟨?_, ?_⟩
          · intro j
            unfold step3aAssignment
            split_ifs with hj
            · simp
            · rw [← Finset.card_pos, hcardeq j hj]
              have := htpos j
              omega
          · unfold maxLoad
            apply iSup_le
            intro i
            rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => t j = 1)]
            have hm1 : ∀ j, t j = 1 → (i ∈ step3aAssignment t i1 B j ↔ i1 j = i) := by
              intro j hj
              simp only [step3aAssignment, if_pos hj, Finset.mem_singleton]
              exact eq_comm
            have hm1' : ∀ j, t j = 1 → step3aAssignment t i1 B j = {i1 j} := by
              intro j hj
              simp only [step3aAssignment, if_pos hj]
            have hm2 : ∀ j, t j ≠ 1 → step3aAssignment t i1 B j = jobSlice B j := by
              intro j hj
              simp only [step3aAssignment, if_neg hj]
            have e1 : ∑ j ∈ (Finset.univ.filter (fun j => i ∈ step3aAssignment t i1 B j)).filter
                (fun j => t j = 1), procTime (matroidSpeed F q) j (step3aAssignment t i1 B j)
                = ∑ j ∈ Finset.univ.filter (fun j => t j = 1 ∧ i1 j = i),
                  procTime (matroidSpeed F q) j {i} := by
              rw [Finset.filter_filter]
              apply Finset.sum_congr
              · ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨h1, h2⟩
                  exact ⟨h2, (hm1 j h2).mp h1⟩
                · rintro ⟨h1, h2⟩
                  exact ⟨(hm1 j h1).mpr h2, h1⟩
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                rw [hm1' j hj.1, hj.2]
            have e2 : ∑ j ∈ (Finset.univ.filter (fun j => i ∈ step3aAssignment t i1 B j)).filter
                (fun j => ¬ t j = 1), procTime (matroidSpeed F q) j (step3aAssignment t i1 B j)
                ≤ 2 * ENNReal.ofReal C := by
              have hsub : (Finset.univ.filter (fun j => i ∈ step3aAssignment t i1 B j)).filter
                  (fun j => ¬ t j = 1) ⊆ machineEdge B i := by
                intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                have := hj.1
                rw [hm2 j hj.2] at this
                simp only [jobSlice, Finset.mem_image, Finset.mem_filter] at this
                obtain ⟨p, ⟨hp, hp2⟩, hp1⟩ := this
                simp only [machineEdge, Finset.mem_image, Finset.mem_filter]
                exact ⟨p, ⟨hp, hp1⟩, hp2⟩
              calc _ ≤ ∑ j ∈ (Finset.univ.filter (fun j => i ∈ step3aAssignment t i1 B j)).filter
                    (fun j => ¬ t j = 1), ENNReal.ofReal C := by
                      apply Finset.sum_le_sum
                      intro j hj
                      simp only [Finset.mem_filter] at hj
                      rw [hm2 j hj.2]
                      exact hproc j hj.2
                _ = ((Finset.univ.filter (fun j => i ∈ step3aAssignment t i1 B j)).filter
                    (fun j => ¬ t j = 1)).card * ENNReal.ofReal C := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ 2 * ENNReal.ofReal C := by
                      gcongr
                      have := (Finset.card_le_card hsub).trans (hB3 i)
                      exact_mod_cast this
            rw [e1]
            calc _ ≤ ENNReal.ofReal (2 * C) + 2 * ENNReal.ofReal C := add_le_add (h1 i) e2
              _ = ENNReal.ofReal (4 * C) := by
                rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
