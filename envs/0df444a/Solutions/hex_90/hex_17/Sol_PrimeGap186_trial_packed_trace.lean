-- Prove2me | solution 1 for PrimeGap186.trial_packed_trace
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:56:34.52792+00:00
-- url     : https://prove2.me/submissions/93bbaebe-c7e5-46d2-8217-3739ff48e007

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_69.hex_f5.Thm_PrimeGap186_trial_packed_convolution
import Theorems.hex_32.hex_08.Thm_PrimeGap186_trial_integer_convolution_enclosure
open MeasureTheory Set PrimeGap186
set_option maxHeartbeats 2400000 in
theorem solution (N K M B S : ℕ) (hS : 0 < S)
    (m : ℕ → ℕ) (w u v : (k : ℕ) → Fin (m k) → ℕ)
    (L U : ℕ → ℕ → ℕ) (X : ℕ → ℕ → ℝ) :
    let mass := fun (k : ℕ) (A : ℕ → ℕ → ℕ) =>
      ∑ e, w k e * (∑ i ∈ Finset.range N, A (u k e) i) * (∑ j ∈ Finset.range N, A (v k e) j)
    let pack := fun a : ℕ → ℕ => ∑ i ∈ Finset.range N, a i * B^i
    let out := fun k (A : ℕ → ℕ → ℕ) (r : ℕ) =>
      (∑ e, w k e * pack (A (u k e)) * pack (A (v k e))) / B^r % B
    let ok := fun k r => (L k r:ℝ) ≤ S*X k r ∧ (S:ℝ)*X k r ≤ U k r
    (∀ k < K, ∀ r < N, ok k r) →
    (∀ k, K ≤ k → k < M → ∀ e, u k e < k ∧ v k e < k) →
    (∀ k, K ≤ k → k < M → mass k L < B ∧ mass k U < B) →
    (∀ k, K ≤ k → k < M → ∀ r < N,
      L k r = out k L r / S ∧ U k r = (out k U r + S - 1)/S ∧
      X k r = ∑ e, (w k e:ℝ) * ∑ i ∈ Finset.range (r+1), X (u k e) i * X (v k e) (r-i)) →
    ∀ k < M, ∀ r < N, ok k r := by
  intro mass pack out ok base edges small steps k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk r hr
    by_cases h : k < K
    · exact base k h r hr
    have hK := le_of_not_gt h
    obtain ⟨hl,hu,hx⟩ := steps k hK hk r hr
    have digit (A : ℕ → ℕ → ℕ) (ha : mass k A < B) :
        out k A r = ∑ e, w k e * ∑ i ∈ Finset.range (r+1), A (u k e) i * A (v k e) (r-i) :=
      trial_packed_convolution N (m k) r B hr (w k) (fun e => A (u k e)) (fun e => A (v k e)) ha
    have he := edges k hK hk
    have step := trial_integer_convolution_enclosure (ι := Fin (m k) × Fin (r+1)) S hS
      (fun p => w k p.1)
      (fun p => L (u k p.1) p.2.val) (fun p => U (u k p.1) p.2.val)
      (fun p => L (v k p.1) (r-p.2.val)) (fun p => U (v k p.1) (r-p.2.val))
      (fun p => X (u k p.1) p.2.val) (fun p => X (v k p.1) (r-p.2.val))
      (fun p => ih _ (he p.1).1 (lt_trans (he p.1).1 hk) _ (by omega))
      (fun p => ih _ (he p.1).2 (lt_trans (he p.1).2 hk) _ (by omega))
    unfold ok
    rw [hl,hu,hx,digit L (small k hK hk).1,digit U (small k hK hk).2]
    simp only [Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range,Finset.mul_sum,mul_assoc] at step ⊢
    exact step
