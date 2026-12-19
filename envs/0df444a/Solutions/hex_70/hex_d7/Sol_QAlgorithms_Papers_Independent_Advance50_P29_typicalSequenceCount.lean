-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P29.typicalSequenceCount
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T15:45:08.545239+00:00
-- url     : https://prove2.me/submissions/e0dd7617-a58d-485d-9bba-c64761fd1a64

import Definitions.hex_68.hex_41.Def_QAlgorithms_Papers_Independent_Advance50_P29
noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Advance50.P29

open QAlgorithms MeasureTheory Filter

open QAlgorithms.Papers.Independent.Information100.P22
  (densityPurification coherentInformation singleUseInformation mixed)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon)

open QAlgorithms.Papers.Independent.Dependency50.P48 (wordProbability)

open QAlgorithms.Papers.Independent.Bridge50.P43 (tensorDensity)

open scoped Matrix ComplexConjugate ComplexOrder Topology

attribute [local instance] Classical.propDecidable

variable {I J E L : Type} [Fintype I] [DecidableEq I]

variable [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E]

variable [Fintype L] [DecidableEq L]


theorem solution [Nonempty L] (P : L → ℝ)
    (hP : ∀ i, 0 ≤ P i) (hsum : ∑ i, P i = 1)
    (epsilon : ℝ) (he : 0 < epsilon) (n : ℕ) (hn : 0 < n) :
    ((weakTypicalWords P epsilon n).card : ℝ) <
      (2 : ℝ) ^ ((n : ℝ) * (shannon P + epsilon)) := by
  let H := shannon P
  have hx : ∃ x, (2:ℝ) ^ (-(H + epsilon)) < P x := by
    by_contra! h
    have hle : ∑ i, P i * Real.logb 2 (P i) ≤ ∑ i, P i * (-(H + epsilon)) := by
      apply Finset.sum_le_sum
      intro i _
      rcases (hP i).eq_or_lt with hi|hi
      · simp [← hi]
      exact mul_le_mul_of_nonneg_left
        ((Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hi).2 (h i)) hi.le
    rw [← Finset.sum_mul,hsum,one_mul] at hle
    unfold H shannon at hle
    linarith
  obtain ⟨x,hx⟩ := hx
  let a := (2:ℝ) ^ (-(n:ℝ) * (H + epsilon))
  let T := weakTypicalWords P epsilon n
  have hp (w : Fin n → L) : 0 ≤ wordProbability P w :=
    Finset.prod_nonneg (fun i _ => hP (w i))
  have hstrict : a < wordProbability P (fun _ : Fin n => x) := by
    unfold a wordProbability
    rw [show -(n:ℝ)*(H+epsilon) = -(H+epsilon)*(n:ℝ) by ring,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
    exact pow_lt_pow_left₀ hx (by positivity) hn.ne'
  have ht : (∑ w : Fin n → L, if w ∈ T then a else 0) <
      ∑ w : Fin n → L, wordProbability P w := by
    apply Finset.sum_lt_sum
    · intro w _
      split
      · rename_i hw
        exact (Finset.mem_filter.mp hw).2.1
      · exact hp w
    · refine ⟨fun _ => x,Finset.mem_univ _,?_⟩
      split
      · exact hstrict
      · exact lt_trans (by unfold a; positivity) hstrict
  have norm : (∑ w : Fin n → L, wordProbability P w) = 1 := by
    simpa [hsum,wordProbability] using
      (Fintype.prod_sum (κ := fun _ : Fin n => L) (fun _ i => P i)).symm
  rw [norm,← Finset.sum_filter,show Finset.univ.filter (fun w => w ∈ T) = T by ext; simp,
    Finset.sum_const,nsmul_eq_mul] at ht
  unfold a at ht
  rw [neg_mul,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← div_eq_mul_inv] at ht
  have hz := (div_lt_iff₀ (by positivity : 0 < (2:ℝ) ^ ((n:ℝ)*(H+epsilon)))).mp ht
  rwa [one_mul] at hz

end
