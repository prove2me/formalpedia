-- Prove2me | solution 1 for GenSort.lemma_3_9
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @sakusakushiitake
-- created : 2026-12-10T12:21:16.494875+00:00
-- url     : https://prove2.me/submissions/71a284b9-f4dc-4eaf-9587-f765fecc4db9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_28.hex_b5.Thm_GenSort_claim_3_8
import Definitions.hex_d5.hex_65.Def_GenSort_passesPMF
import Mathlib

/- Khanna, Putterman and Song, §3.5, Lemma 3.9. Reduction to Claim 3.8.
   Use a weaker contraction by 1/2 to obtain the explicit final constant 3. -/
open GenSort
open scoped ENNReal
private noncomputable def avg {A : Type*} (p : PMF A) (g : A → ℝ≥0∞) :=
  ∑' x, p x * g x

private lemma avg_bind {A B : Type*} (p : PMF A) (f : A → PMF B) (g : B → ℝ≥0∞) :
    avg (p.bind f) g = avg p (fun x => avg (f x) g) := by
  unfold avg
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

private lemma avg_map {A B : Type*} (p : PMF A) (f : A → B) (g : B → ℝ≥0∞) :
    avg (p.map f) g = avg p (fun x => g (f x)) := by
  classical
  unfold avg
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp [ite_mul]

private lemma avg_affine {A : Type*} (p : PMF A) (g : A → ℝ≥0∞) (a b : ℝ≥0∞) :
    avg p (fun x => a * g x + b) = a * avg p g + b := by
  unfold avg
  simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp_rw [mul_left_comm _ a, ENNReal.tsum_mul_left]

private lemma avg_mono {A : Type*} (p : PMF A) (g h : A → ℝ≥0∞)
    (le : ∀ x ∈ p.support, g x ≤ h x) : avg p g ≤ avg p h := by
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases he : p x = 0
  · simp [he]
  exact mul_le_mul_right (le x ((p.mem_support_iff x).mpr he)) _

private lemma pass_subset {n d : ℕ} {L R : Type} [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (ℓ : L → Fin n) (r : R → Fin n)
    (π : Equiv.Perm (Fin n)) (ρ : TieRules L R (sPar n d))
    (o : Finset (L × R) × ℕ) (h : o ∈ (passPMF E ℓ r π d ρ).support) : o.1 ⊆ E := by
  unfold passPMF at h
  split at h
  · rw [PMF.support_map] at h
    obtain ⟨y,_,rfl⟩ := h
    unfold passOutcome
    dsimp only
    split
    · exact Finset.sdiff_subset
    · exact Finset.Subset.refl _
  · rw [PMF.support_pure] at h
    obtain rfl : o = (E,0) := h
    exact Finset.Subset.refl _
theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} {L R : Type} [Fintype L] [DecidableEq L]
    [DecidableEq R] (E : Finset (L × R)) (ℓ : L → Fin n) (r : R → Fin n)
    (π : Equiv.Perm (Fin n)), (2 : ℝ) ^ 24 * Real.logb 2 n ^ 2 < d →
    Fintype.card L ≤ 2 * n → E.card ≤ n * d → E.card ≤ n ^ 2 →
    ∀ ρ : TieRules L R (sPar n d), ρ.Valid ℓ r π (tPar n d) →
      ∑' o, passesPMF ℓ r π d ρ ⌈Real.logb 2 n⌉₊ E o * ((badEdges o.1 ℓ r π).card : ℝ≥0∞) ≤
        ENNReal.ofReal (C * n) := by
  refine ⟨3, by norm_num, ?_⟩
  intro n d L R _ _ _ E ℓ r π hd hL hE hn ρ hρ
  let W (F : Finset (L × R)) := ((badEdges F ℓ r π).card : ℝ≥0∞)
  let g (o : Finset (L × R) × ℕ) := W o.1
  let P (F : Finset (L × R)) := passPMF F ℓ r π d ρ
  let A (k : ℕ) (F : Finset (L × R)) := avg (passesPMF ℓ r π d ρ k F) g
  have one (F : Finset (L × R)) (hF : F.card ≤ n*d) :
      2 * avg (P F) g ≤ W F + 2*n := by
    by_cases h : n ≤ (badEdges F ℓ r π).card
    · have hq : avg (P F) g ≤ W F / 4 := claim_3_8 F ℓ r π hd hL hF ρ hρ h
      calc
        _ ≤ 4 * (W F / 4) := mul_le_mul' (by norm_num) hq
        _ = W F := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
        _ ≤ _ := le_self_add
    · have bound : avg (P F) g ≤ n := by
        have aux := avg_mono (P F) g (fun _ => (n : ℝ≥0∞)) (by
          intro o ho
          have sub := pass_subset F ℓ r π ρ o ho
          have inc : badEdges o.1 ℓ r π ⊆ badEdges F ℓ r π :=
            Finset.filter_subset_filter _ sub
          exact Nat.cast_le.mpr ((Finset.card_le_card inc).trans (le_of_not_ge h)))
        simpa [avg, ENNReal.tsum_mul_right, PMF.tsum_coe] using aux
      exact (mul_le_mul' le_rfl bound).trans le_add_self
  have iter (k : ℕ) (F : Finset (L × R)) (hF : F.card ≤ n*d) :
      2^k * A k F + 2*n ≤ W F + 2^k * (2*n) := by
    induction k generalizing F with
    | zero => simp [A, avg, passesPMF, PMF.pure_apply, ite_mul, g]
    | succ k ih =>
      have step : A (k+1) F = avg (P F) (fun o => A k o.1) := by
        unfold A P
        rw [passesPMF,avg_bind]
        simp only [avg_map,g]
      have ind := avg_mono (P F) (fun o => 2^k * A k o.1 + 2*n)
        (fun o => 1 * g o + 2^k * (2*n)) (fun o ho => by
          rw [one_mul]
          exact ih o.1 ((Finset.card_le_card (pass_subset F ℓ r π ρ o ho)).trans hF))
      rw [avg_affine, avg_affine, one_mul, ← step] at ind
      apply (ENNReal.add_le_add_iff_left (show (2:ℝ≥0∞)*n ≠ ⊤ by finiteness)).mp
      calc
        _ = 2 * (2^k * A (k+1) F + 2*n) := by ring
        _ ≤ 2 * (avg (P F) g + 2^k * (2*n)) := mul_le_mul' le_rfl ind
        _ = 2 * avg (P F) g + 2^(k+1) * (2*n) := by rw [mul_add, pow_succ', mul_assoc]
        _ ≤ W F + 2*n + 2^(k+1) * (2*n) := add_le_add (one F hF) le_rfl
        _ = _ := by ring
  let k := ⌈Real.logb 2 n⌉₊
  have pow : n ≤ (2:ℕ)^k := by
    by_cases h : n = 0
    · simp [h]
    have hn0 : 0 < (n : ℝ) := by positivity
    have realPow : (n:ℝ) ≤ 2^(k:ℕ) := by
      calc
        _ = (2:ℝ) ^ Real.logb 2 n := (Real.rpow_logb (by norm_num) (by norm_num) hn0).symm
        _ ≤ (2:ℝ) ^ (k:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = _ := Real.rpow_natCast _ _
    exact_mod_cast realPow
  have w : W E ≤ (2:ℝ≥0∞)^k * n := by
    have h : (badEdges E ℓ r π).card ≤ 2^k * n :=
      (Finset.card_filter_le _ _).trans (hn.trans (by rw [sq]; exact Nat.mul_le_mul_right n pow))
    unfold W
    exact_mod_cast h
  change A k E ≤ _
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  apply (ENNReal.mul_le_mul_iff_right (show (2:ℝ≥0∞)^k ≠ 0 by positivity)
    (by finiteness)).mp
  calc
    _ ≤ W E + 2^k * (2*n) := le_trans le_self_add (iter k E hE)
    _ ≤ 2^k * n + 2^k * (2*n) := add_le_add w le_rfl
    _ = _ := by ring
