-- Prove2me | solution 1 for MultiPurchaseMNL.guessing_step
-- status  : ACCEPTED   (prove)
-- author  : @Anders Rodem
-- created : 2026-11-29T14:35:19.987396+00:00
-- url     : https://prove2.me/submissions/87b2aee7-fae2-471c-a1dd-9c4f03bd4241

import Mathlib
import Definitions.hex_6c.hex_44.Def_McFadden1974_RandomUtility_Model
import Definitions.hex_1b.hex_0d.Def_MultiPurchaseMNL_Model
import Definitions.hex_dc.hex_11.Def_MultiPurchaseMNL_ValueFunction
open MultiPurchaseMNL

/-- Bai, Feldman, Segev, Topaloglu, Wagner, *Assortment Optimization under the Multi-Purchase
Multinomial Logit Choice Model*, author manuscript (Apr 2023), §4.1, p.17, "Step 1: Guessing".
Let `H*` (`H` below) consist of largest-weight products of an assortment `S*` (`S` below): every
product of `S* \ H*` weighs at most every product of `H*`. Let `L` be the light set,
`L* = S* ∩ L`, `w̄ = max{wᵢ : i ∈ L*}`, `δ = ϵ/(6m_max)`, and `k*` the smallest non-negative
integer with `w̄ · (1+δ)^{k*} ≥ w(L*)`. Then, with `W = w̄ · (1+δ)^{k*}`:
1. `S* ⊆ H* ∪ L` (no product of `S*` is discarded);
2. `k* ≤ K` for every `K` with `w̄ · (1+δ)^K ≥ n · w̄` (so `k*` lies in the range the algorithm
   enumerates; the paper: "Given that `w(L∗) ∈ [w̄, n w̄]`, it is easy to verify that
   `k∗ = O((m_max/ϵ) · log n)`");
3. `W/(1+δ) ≤ w(L*) ≤ W` ("clearly, `W/(1+δ) ≤ w(L∗) ≤ W`, by the choice of `k∗`");
4. `S* ∈ F`.

**Formalization Note.** `S*` is any assortment, not only an optimal one, and `H*` any such heavy
subset, of any size (the paper takes `|H*| = N` with `|S*| > N`); `L* ≠ ∅` is the existence of
`w̄`. `k*` is given by its two defining properties. Item 2 is the paper's bound on `k*` in the form the
program's loop uses. -/
theorem solution {n mmax : ℕ} (I : Instance n mmax) (hI : I.Standing) (ε δ : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : δ = ε / (6 * mmax)) (S H : Finset (Fin n)) (hHS : H ⊆ S)
    (hheavy : ∀ a ∈ H, ∀ b ∈ S \ H, I.w b ≤ I.w a) (wbar : ℝ)
    (hwbar : ∃ b ∈ S ∩ light I H, I.w b = wbar) (hwbar_max : ∀ b ∈ S ∩ light I H, I.w b ≤ wbar)
    (k : ℕ) (hk : wsum I (S ∩ light I H) ≤ wbar * (1 + δ) ^ k)
    (hkmin : ∀ k' < k, wbar * (1 + δ) ^ k' < wsum I (S ∩ light I H)) :
    S ⊆ H ∪ light I H ∧
      (∀ K : ℕ, (n : ℝ) * wbar ≤ wbar * (1 + δ) ^ K → k ≤ K) ∧
      (wbar * (1 + δ) ^ k / (1 + δ) ≤ wsum I (S ∩ light I H) ∧
        wsum I (S ∩ light I H) ≤ wbar * (1 + δ) ^ k) ∧
      InF I H δ (wbar * (1 + δ) ^ k) S := by
  classical
  obtain ⟨b, hb, rfl⟩ := hwbar
  have hm : 0 < (mmax : ℝ) := by exact_mod_cast (show 0 < mmax from hI.one_le_mmax)
  have hd : 0 < δ := by rw [hδ]; positivity
  have hbase : 0 < 1 + δ := by linarith
  have hw := hI.w_pos b
  have hupper : S ⊆ H ∪ light I H := by
    intro a ha; by_cases hin : a ∈ H
    · exact Finset.mem_union_left _ hin
    · apply Finset.mem_union_right; simp only [light, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hin, fun j hj => hheavy j hj a (Finset.mem_sdiff.mpr ⟨ha, hin⟩)⟩
  have hwle : I.w b ≤ wsum I (S ∩ light I H) :=
    Finset.single_le_sum (fun j _ => (hI.w_pos j).le) hb
  have wsumle : wsum I (S ∩ light I H) ≤ (n : ℝ) * I.w b := by
    calc
      _ ≤ ∑ _j ∈ S ∩ light I H, I.w b := Finset.sum_le_sum hwbar_max
      _ = ((S ∩ light I H).card : ℝ) * I.w b := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hw.le
        exact_mod_cast (show (S ∩ light I H).card ≤ n by simpa using (Finset.card_le_univ (S ∩ light I H)))
  have hlo : I.w b * (1 + δ) ^ k / (1 + δ) ≤ wsum I (S ∩ light I H) := by
    cases k with
    | zero => simp only [pow_zero, mul_one]; apply (div_le_iff₀ hbase).2
              nlinarith [mul_nonneg hw.le hd.le]
    | succ l => rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hbase.ne']; exact (hkmin l (Nat.lt_succ_self l)).le
  have hW : 0 ≤ I.w b * (1 + δ) ^ k := mul_nonneg hw.le (pow_nonneg hbase.le _)
  refine ⟨hupper, ?_, ⟨hlo, hk⟩, hupper, hHS, ?_, ?_⟩
  · intro K hK; by_contra! h; exact (not_lt_of_ge (wsumle.trans hK)) (hkmin K h)
  · apply le_trans _ hlo; apply div_le_div_of_nonneg_left hW hbase; nlinarith [sq_nonneg δ]
  · exact hk.trans (by nlinarith [mul_nonneg hd.le hW])
