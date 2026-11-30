-- Prove2me | solution 1 for VehShare.SeqBounds.Bseq_strictMono
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T18:28:15.306485+00:00
-- url     : https://prove2.me/submissions/8c455b98-9ba8-4384-8c0b-46cb7dab283d

import Definitions.hex_d4.hex_40.Def_VehShare_SeqBounds_Bseq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace VehShare.SeqBounds

/-- **`B^K_{i+1} > B^K_i > B^K_0`.**
Benjaafar, Shen, *Pricing in On-Demand (and One-Way) Vehicle Sharing Networks*, SSRN 3998297
(version of 2023-01-10), proof of Theorem 2, p. 10 (unnumbered: "Next, we show `B^K_{i+1} > B^K_i > B^K_0`
for all `i = 1, 2, ···, K − 1`"; "using the same argument, we can get `B^K_{i+1}(q^s) > B^K_i(q^s)`").

Let `N ≥ 1` and `W > 0`. For every `K`:
1. `0 = B^K_0 < B^K_i` for all `1 ≤ i ≤ K`;
2. `B^K_i < B^K_{i+1}` for all `1 ≤ i ≤ K − 1`.

**Formalization Note.** Stated for every positive workload `W`, which covers both the paper's
`B^K_i` (`W = Λ/μ`) and its `B^K_i(q^s)` (`W = λ/μ`) (a generalization). Reading 10: `W > 0` is
needed; at `W = 0` every `B^K_i` with `1 ≤ i ≤ K` equals `K/(N + K − 1)`. -/
theorem _root_.solution (N : ℕ) (hN : 1 ≤ N) (W : ℝ) (hW : 0 < W) (K : ℕ) :
    (∀ i : ℕ, 1 ≤ i → i ≤ K → Bseq N W K 0 < Bseq N W K i) ∧
      ∀ i : ℕ, 1 ≤ i → i + 1 ≤ K → Bseq N W K i < Bseq N W K (i + 1) := by
  classical
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have b0 (j : ℕ) : Bseq N W j 0 = 0 := Bseq.eq_1 _ _ _
  have bs (j i : ℕ) : Bseq N W j (i+1) =
      (j : ℝ) / ((N : ℝ)+(j : ℝ)-1+W*(1-Bseq N W (j-1) i)) := Bseq.eq_2 _ _ _ _
  have hb (i j : ℕ) : Bseq N W j i ≤ 1 := by
    induction i generalizing j with
    | zero => rw [b0]; norm_num
    | succ i ih =>
      rw [bs]
      by_cases hz : j = 0
      · simp [hz]
      · have hj : (0 : ℝ) < j := by exact_mod_cast (Nat.pos_of_ne_zero hz)
        have hw : 0 ≤ W*(1-Bseq N W (j-1) i) := mul_nonneg hW.le (sub_nonneg.mpr (ih _))
        have hd : (0 : ℝ) < N+j-1+W*(1-Bseq N W (j-1) i) := by linarith
        apply (div_le_iff₀ hd).2
        linarith
  have hpos (j i : ℕ) (hj : 0 < j) : 0 < Bseq N W j (i+1) := by
    rw [bs]
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hw : 0 ≤ W*(1-Bseq N W (j-1) i) := mul_nonneg hW.le (sub_nonneg.mpr (hb _ _))
    exact div_pos hj' (by linarith)
  have hInc (i j : ℕ) (hij : i+1 ≤ j) :
      Bseq N W j i < Bseq N W j (i+1) := by
    induction i generalizing j with
    | zero =>
      rw [b0]
      exact hpos j 0 (by omega)
    | succ i ih =>
      have hh := ih (j-1) (by omega)
      rw [bs j i,bs j (i+1)]
      have hj : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have hright : 0 ≤ W*(1-Bseq N W (j-1) (i+1)) :=
        mul_nonneg hW.le (sub_nonneg.mpr (hb _ _))
      refine div_lt_div_of_pos_left hj (by linarith) ?_
      linarith only [mul_lt_mul_of_pos_left hh hW]
  constructor
  · intro i hi hiK
    rw [b0]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact hpos K j (by omega)
  · intro i hi hiK
    exact hInc i K hiK


end VehShare.SeqBounds
