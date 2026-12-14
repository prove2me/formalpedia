-- Prove2me | solution 1 for BlockchainTFM.inclProb_mono_own_weight
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:21.94147+00:00
-- url     : https://prove2.me/submissions/57f6b5cb-9f8a-4938-8a52-3c14701d5263

import Mathlib
import Definitions.hex_a0.hex_25.Def_BlockchainTFM_Sampling

open BlockchainTFM Finset
open Fin.Embedding (init snoc init_snoc snoc_last)

variable {n t : ℕ}

private def remaining (s : Fin t ↪ Fin n) (U : Finset (Fin t)) : Finset (Fin n) :=
  univ \ U.map s

private lemma remaining_sum (w : Fin n → ℝ) (s : Fin t ↪ Fin n) (U : Finset (Fin t)) :
    ∑ j ∈ remaining s U, w j = ∑ j, w j - ∑ v ∈ U, w (s v) := by
  rw [remaining, sum_sdiff_eq_sub (subset_univ _), sum_map]

private lemma remaining_pos (w : Fin n → ℝ) (hw : ∀ j, 0 < w j)
    (s : Fin t ↪ Fin n) (i : Fin n) (hi : ∀ v, s v ≠ i) (U : Finset (Fin t)) :
    0 < ∑ j ∈ remaining s U, w j := by
  refine sum_pos (fun j _ => hw j) ⟨i, mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
  rintro h
  obtain ⟨v, _, hv⟩ := mem_map.mp h
  exact hi v hv

-- Split the final factor from an ordered sample.
private lemma seq_step (w : Fin n → ℝ) (r : Fin (t + 1) ↪ Fin n) :
    seqProb w r = seqProb w (init r) *
      (w (r (Fin.last t)) / ∑ j ∈ remaining (init r) univ, w j) := by
  have prev (u : Fin t) :
      ∑ v ∈ univ.filter (fun v => v < u.castSucc), w (r v) =
        ∑ v ∈ univ.filter (fun v => v < u), w (init r v) := by
    rw [sum_filter, Fin.sum_univ_castSucc, sum_filter]
    simp only [Fin.castSucc_lt_castSucc_iff, not_lt.mpr (Fin.le_last u.castSucc),
      if_false, add_zero]
    rfl
  have last :
      ∑ v ∈ univ.filter (fun v => v < Fin.last t), w (r v) = ∑ v, w (init r v) := by
    rw [sum_filter, Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_lt_last, if_true, lt_self_iff_false, if_false, add_zero]
    rfl
  unfold seqProb
  rw [Fin.prod_univ_castSucc, last, remaining_sum]
  simp_rw [prev]
  rfl

-- Each prefix omitting i still has positive remaining weight, so all its
-- one-step extensions together have exactly the mass of the prefix.
private lemma extension_sum (w : Fin n → ℝ) (hw : ∀ j, 0 < w j)
    (s : Fin t ↪ Fin n) (i : Fin n) (hi : ∀ v, s v ≠ i) :
    ∑ r ∈ univ.filter (fun r : Fin (t + 1) ↪ Fin n => init r = s), seqProb w r =
      seqProb w s := by
  calc
    _ = ∑ j ∈ remaining s univ, seqProb w s * (w j / ∑ a ∈ remaining s univ, w a) := by
      refine sum_bij (fun r _ => r (Fin.last t)) ?_ ?_ ?_ ?_
      · intro r hr
        rw [← (mem_filter.mp hr).2]
        refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
        intro h
        obtain ⟨v, _, hv⟩ := mem_map.mp h
        exact (Fin.castSucc_lt_last v).ne (r.injective hv)
      · intro r hr q hq he
        have h := (mem_filter.mp hr).2.trans (mem_filter.mp hq).2.symm
        apply Function.Embedding.ext
        refine Fin.forall_fin_succ'.mpr ⟨?_, he⟩
        intro v
        exact congrArg (fun e : Fin t ↪ Fin n => e v) h
      · intro j hj
        have hj' : j ∉ Set.range s := by
          rintro ⟨v, hv⟩
          exact (mem_sdiff.mp hj).2 (mem_map.mpr ⟨v, mem_univ _, hv⟩)
        exact ⟨snoc s hj', mem_filter.mpr ⟨mem_univ _, init_snoc s hj'⟩, snoc_last⟩
      · intro r hr
        rw [seq_step, (mem_filter.mp hr).2]
    _ = _ := by
      rw [← mul_sum, ← sum_div, div_self (remaining_pos w hw s i hi univ).ne', mul_one]

private noncomputable def avoiding (t : ℕ) (i : Fin n) : Finset (Fin t ↪ Fin n) :=
  univ.filter (fun s => ∀ v, s v ≠ i)

private lemma split_mass (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) (i : Fin n) (t : ℕ) :
    (∑ r ∈ univ.filter (fun r : Fin (t + 1) ↪ Fin n => r (Fin.last t) = i), seqProb w r) +
      (∑ r ∈ avoiding (t + 1) i, seqProb w r) = ∑ s ∈ avoiding t i, seqProb w s := by
  let T := univ.filter (fun r : Fin (t + 1) ↪ Fin n => init r ∈ avoiding t i)
  have hit : T.filter (fun r => r (Fin.last t) = i) =
      univ.filter (fun r : Fin (t + 1) ↪ Fin n => r (Fin.last t) = i) := by
    ext r
    simp only [T, avoiding, mem_filter, mem_univ, true_and]
    refine ⟨And.right, fun he => ⟨fun v hv => ?_, he⟩⟩
    exact (Fin.castSucc_lt_last v).ne (r.injective (hv.trans he.symm))
  have miss : T.filter (fun r => ¬r (Fin.last t) = i) = avoiding (t + 1) i := by
    ext r
    simp only [T, avoiding, mem_filter, mem_univ, true_and]
    exact (Fin.forall_fin_succ' (P := fun v => r v ≠ i)).symm
  rw [← hit, ← miss, sum_filter_add_sum_filter_not]
  unfold T
  rw [← sum_fiberwise_eq_sum_filter]
  exact sum_congr rfl fun s hs => extension_sum w hw s i (mem_filter.mp hs).2

private lemma total_mass (k : ℕ) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) (i : Fin n) :
    inclProb k w i + (∑ s ∈ avoiding k i, seqProb w s) = 1 := by
  induction k with
  | zero => simp [inclProb, avoiding, seqProb]
  | succ k ih =>
    rw [inclProb, sum_range_succ, add_assoc, split_mass w hw i k]
    exact ih

theorem solution {n : ℕ} (k : ℕ) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j)
    (i : Fin n) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    inclProb k (Function.update w i x) i ≤ inclProb k (Function.update w i y) i := by
  have pos (z : ℝ) (hz : 0 < z) (j : Fin n) : 0 < Function.update w i z j := by
    by_cases hj : j = i
    · simpa [hj] using hz
    · rw [Function.update_of_ne hj]
      exact hw j
  have hy := hx.trans_le hxy
  have mono (j : Fin n) : Function.update w i x j ≤ Function.update w i y j := by
    by_cases hj : j = i
    · simpa [hj] using hxy
    · simp [Function.update_of_ne hj]
  rw [eq_sub_of_add_eq (total_mass k _ (pos x hx) i),
      eq_sub_of_add_eq (total_mass k _ (pos y hy) i)]
  apply sub_le_sub_left
  refine sum_le_sum fun s hs => ?_
  have hi : ∀ v, s v ≠ i := (mem_filter.mp hs).2
  unfold seqProb
  simp_rw [← remaining_sum]
  refine prod_le_prod (fun u _ => div_nonneg (pos y hy _).le
    (remaining_pos _ (pos y hy) s i hi _).le) ?_
  intro u _
  rw [Function.update_of_ne (hi u), Function.update_of_ne (hi u)]
  exact div_le_div_of_nonneg_left (hw _).le (remaining_pos _ (pos x hx) s i hi _)
    (sum_le_sum fun j _ => mono j)
