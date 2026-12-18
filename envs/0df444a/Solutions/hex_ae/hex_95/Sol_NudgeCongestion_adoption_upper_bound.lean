-- Prove2me | solution 1 for NudgeCongestion.adoption_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:06:47.173652+00:00
-- url     : https://prove2.me/submissions/990da85d-235e-4d81-8d4e-328d51f4e2ba

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_52.hex_36.Def_NudgeCongestion_MatchModel

namespace NudgeCongestion
namespace ExpAux

open Finset

theorem summable_toReal {Ω : Type*} (p : PMF Ω) : Summable (fun ω => (p ω).toReal) :=
  ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)

theorem summable_mul {Ω : Type*} (p : PMF Ω) (f : Ω → ℝ) (B : ℝ) (hB : ∀ ω, |f ω| ≤ B) :
    Summable (fun ω => (p ω).toReal * f ω) := by
  refine Summable.of_norm_bounded ((summable_toReal p).mul_right B) fun ω => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hB ω) ENNReal.toReal_nonneg

theorem expect_mono {Ω : Type*} (p : PMF Ω) (f g : Ω → ℝ) (Bf Bg : ℝ)
    (hf : ∀ ω, |f ω| ≤ Bf) (hg : ∀ ω, |g ω| ≤ Bg) (h : ∀ ω, p ω ≠ 0 → f ω ≤ g ω) :
    expect p f ≤ expect p g := by
  unfold expect
  refine Summable.tsum_le_tsum (fun ω => ?_) (summable_mul p f Bf hf) (summable_mul p g Bg hg)
  by_cases h0 : p ω = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (h ω h0) ENNReal.toReal_nonneg

theorem expect_nonneg {Ω : Type*} (p : PMF Ω) (f : Ω → ℝ) (h : ∀ ω, 0 ≤ f ω) :
    0 ≤ expect p f :=
  tsum_nonneg fun ω => mul_nonneg ENNReal.toReal_nonneg (h ω)

theorem expect_finsetSum {Ω ι : Type*} (p : PMF Ω) (s : Finset ι) (f : ι → Ω → ℝ) (B : ℝ)
    (hB : ∀ i ω, |f i ω| ≤ B) :
    expect p (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, expect p (f i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Summable.tsum_finsetSum fun i _ => summable_mul p (f i) B (hB i)

theorem abs_natCast_le {Ω : Type*} (f : Ω → ℕ) (N : ℕ) (h : ∀ ω, f ω ≤ N) :
    ∀ ω, |((f ω : ℕ) : ℝ)| ≤ N := fun ω => by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h ω

end ExpAux
end NudgeCongestion

namespace NudgeCongestion

open Finset

theorem adopt_card_eq {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (M : MatchModel S J) (X : Finset (S × J)) :
    expect (M.law X) (fun ω => ∑ i : S, (if ω.adopted i = true then (1:ℝ) else 0)) =
      ∑ i : S, prob (M.law X) (fun ω => ω.adopted i = true) := by
  rw [ExpAux.expect_finsetSum _ _ _ 1]
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold prob; congr 1; funext ω; split_ifs <;> rfl
  · intro i ω; split_ifs <;> simp

theorem matchesZ_le_adopt {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (Z : Finset (S × J)) (q : ℕ → ℝ) (M : MatchModel S J) (hA1 : Assumption1 Z q M)
    (X : Finset (S × J)) (hXZ : X ⊆ Z) (ω : Outcome S J) (hω : M.law X ω ≠ 0) :
    (matchesZ Z ω : ℝ) ≤ ∑ i : S, (if ω.adopted i = true then (1:ℝ) else 0) := by
  classical
  have h2 := (hA1.2.2.2 X hXZ).2 ω hω
  have : matchesZ Z ω ≤ (univ.filter (fun i : S => ω.adopted i = true)).card := by
    unfold matchesZ
    convert Finset.card_le_card (s := univ.filter (fun i : S => ∃ j, ω.matched i = some j ∧ (i, j) ∈ Z))
      (t := univ.filter (fun i : S => ω.adopted i = true)) ?_
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨j, hj, hjZ⟩ := hi
    by_contra hna
    have hf : ω.adopted i = false := by simpa using hna
    exact (h2 i).2 hf j (M.matched_listed X ω hω i j hj) hjZ
  calc (matchesZ Z ω : ℝ) ≤ ((univ.filter (fun i : S => ω.adopted i = true)).card : ℝ) := by
        exact_mod_cast this
    _ = ∑ i : S, (if ω.adopted i = true then (1:ℝ) else 0) := by
        rw [Finset.card_filter]; push_cast; rfl

theorem matchesZ_le_card {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (Z : Finset (S × J)) (ω : Outcome S J) : matchesZ Z ω ≤ Fintype.card S := by
  classical
  unfold matchesZ; convert Finset.card_filter_le _ _; rfl

end NudgeCongestion

open NudgeCongestion in
theorem solution {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S]
    [DecidableEq J] (Z : Finset (S × J)) (C : J → ℕ) (q : ℕ → ℝ) (M : MatchModel S J)
    (hA1 : Assumption1 Z q M) (X : Finset (S × J)) (hX : IsFeasible Z C X) :
    expectedMatches M Z X ≤ ∑ i : S, q (numNudges X i) := by
  have h1 := (hA1.2.2.2 X hX.1).1
  calc expectedMatches M Z X
      ≤ expect (M.law X) (fun ω => ∑ i : S, (if ω.adopted i = true then (1:ℝ) else 0)) := by
        unfold expectedMatches
        refine ExpAux.expect_mono _ _ _ (Fintype.card S) (Fintype.card S)
          (ExpAux.abs_natCast_le _ _ (matchesZ_le_card Z)) ?_ ?_
        · intro ω
          rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num)]
          calc ∑ i : S, (if ω.adopted i = true then (1:ℝ) else 0) ≤ ∑ _i : S, (1:ℝ) :=
                Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
            _ = Fintype.card S := by simp
        · exact fun ω hω => matchesZ_le_adopt Z q M hA1 X hX.1 ω hω
    _ = ∑ i : S, q (numNudges X i) := by
        rw [adopt_card_eq]; exact Finset.sum_congr rfl fun i _ => h1 i
