-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_4_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:57:13.241286+00:00
-- url     : https://prove2.me/submissions/281ccca4-a646-4124-b3dd-bb1d73f2294b

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_1a.hex_75.Def_RNotes_PartI_Chapter12_Entry_12_4_5
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_4_5`

Title: Transformation with reciprocal-parameter powers.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.4.5, p. 277, eq. (12.4.22).
Follows from: `RNotes.PartI.Chapter12.Entry_12_4_5.entry_12_4_5`. `Entry_12_4_5.entry_12_4_5 (q a : ℂ)` proves the statement def `RNotes.PartI.Chapter12.entry_12_4_5 q a` ((12.4.22) with the plus sign, the same correction as the node). High confidence.
Difference: Hypotheses: rnote requires `domain q ∧ a ≠ 0 ∧ ∀ k, 1 - a q^(2k+1) ≠ 0 ∧ 1 - q^(2k+1)/a ≠ 0`, which follow from the node's `hd0`; `hd1`, `hd2`, `hd3` are extra in the node.
Difference: The node adds `Summable s0 ∧ Summable s1 ∧ Summable s2`; the rnote theorem is only the `tsum` equation.
Difference: rnote writes the s1 power as `a ^ (-(n + 1 : ℤ))` (zpow) where the node writes `(1 / a) ^ (n + 1)`; the finite-product arguments otherwise agree.
Difference: rnote `poch`/`Upstream.finiteQPoch` is the recursive finite q-Pochhammer symbol and `pinf` is `qPochhammerInfinity`; platform `qPoch` is a `Finset.range` product and `qPochInf` the same infinite product (agree by `RNotes.finiteQPoch_eq_prod_range`; names only).
-/
namespace RamanujanLostNotebook.PartI
-- The platform symbols agree with the recursive and analytic interfaces.
private lemma e1245_fp (c b : ℂ) (n : ℕ) :
    qPoch c b n = RNotes.Upstream.finiteQPoch c b n :=
  (RNotes.finiteQPoch_eq_prod_range c b n).symm

private lemma e1245_ip (c b : ℂ) :
    qPochInf c b = RNotes.qPochhammerInfinity c b := rfl

-- Nonzero prefixes of length k+1 imply the nonvanishing of the kth factor.
private lemma e1245_factor_ne (c b : ℂ)
    (h : ∀ n : ℕ, qPoch c b (n+1) ≠ 0) (k : ℕ) :
    1-c*b^k ≠ 0 := by
  intro hz
  apply h k
  rw [qPoch, Finset.prod_range_succ, hz, mul_zero]

private lemma e1245_recip_pow (a : ℂ) (n : ℕ) :
    a ^ (-(n+1 : ℤ)) = (1/a)^(n+1) := by
  rw [show -(n+1:ℤ) = -((n+1:ℕ):ℤ) by push_cast <;> ring,
    zpow_neg, zpow_natCast]
  simp only [one_div, inv_pow]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, ((qPoch ((a * q)) ((q ^ 2)) ((n + 1))) * (qPoch ((q / a)) ((q ^ 2)) ((n + 1)))) ≠ 0)
    (hd1 : ∀ n : ℕ, ((qPoch ((q / a)) ((q ^ 2)) ((n + 1))) * (qPoch (q) ((q ^ 2)) ((n + 1)))) ≠ 0)
    (hd2 : ∀ n : ℕ, (qPoch ((a * q)) ((q ^ 2)) ((n + 1))) ≠ 0)
    (hd3 : (qPochInf ((a * q)) ((q ^ 2))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => (((qPoch ((-q)) (q) ((2 * n))) * (q ^ n)) / ((qPoch ((a * q)) ((q ^ 2)) ((n + 1))) * (qPoch ((q / a)) ((q ^ 2)) ((n + 1)))))
    let s1 : ℕ → ℂ := fun n => ((((1 / a) ^ (n + 1)) * (q ^ ((2 * n) * (n + 1)))) / ((qPoch ((q / a)) ((q ^ 2)) ((n + 1))) * (qPoch (q) ((q ^ 2)) ((n + 1)))))
    let s2 : ℕ → ℂ := fun n => (((qPoch ((-q)) (q) (n)) * (q ^ n)) / (qPoch ((a * q)) ((q ^ 2)) ((n + 1))))
    Summable s0 ∧ Summable s1 ∧ Summable s2 ∧
      ((1 + (1 / a)) * (∑' n : ℕ, s0 n)) = ((((qPochInf ((-q)) (q)) / (qPochInf ((a * q)) ((q ^ 2)))) * (∑' n : ℕ, s1 n)) + (∑' n : ℕ, s2 n)) := by
  have hQ : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hxPrefix (n : ℕ) : qPoch (a*q) (q^2) (n+1) ≠ 0 := hd2 n
  have hyPrefix (n : ℕ) : qPoch (q/a) (q^2) (n+1) ≠ 0 := by
    intro hz
    exact hd0 n (by rw [hz, mul_zero])
  have hxFactor := e1245_factor_ne (a*q) (q^2) hxPrefix
  have hyFactor := e1245_factor_ne (q/a) (q^2) hyPrefix
  have hden (k : ℕ) :
      1-a*q^(2*k+1) ≠ 0 ∧ 1-q^(2*k+1)/a ≠ 0 := by
    have hx : (a*q)*(q^2)^k = a*q^(2*k+1) := by
      rw [← pow_mul q 2 k, pow_succ q (2*k)]
      ring
    have hy : (q/a)*(q^2)^k = q^(2*k+1)/a := by
      rw [← pow_mul q 2 k, pow_succ q (2*k)]
      ring
    exact ⟨by simpa only [hx] using hxFactor k,
      by simpa only [hy] using hyFactor k⟩
  have hxInf : RNotes.qPochhammerInfinity (a*q) (q^2) ≠ 0 := by
    simpa only [e1245_ip] using hd3
  have hyInf : RNotes.qPochhammerInfinity (q/a) (q^2) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero _ _ hQ hyFactor
  have hqInf : RNotes.qPochhammerInfinity q (q^2) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q (q^2) hq hQ
  obtain ⟨C,hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-q) q hq
  obtain ⟨A,hA⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (a*q) (q^2) hQ hxInf
  obtain ⟨B,hB⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q/a) (q^2) hQ hyInf
  obtain ⟨D,hD⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q (q^2) hQ hqInf
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hAB (n : ℕ) :
      ‖(RNotes.Upstream.finiteQPoch (a*q) (q^2) n *
        RNotes.Upstream.finiteQPoch (q/a) (q^2) n)⁻¹‖ ≤ A*B := by
    rw [mul_inv, norm_mul]
    exact mul_le_mul (hA n) (hB n) (norm_nonneg _) hA0
  have hBD (n : ℕ) :
      ‖(RNotes.Upstream.finiteQPoch (q/a) (q^2) n *
        RNotes.Upstream.finiteQPoch q (q^2) n)⁻¹‖ ≤ B*D := by
    rw [mul_inv, norm_mul]
    exact mul_le_mul (hB n) (hD n) (norm_nonneg _) hB0
  -- Reduce the local series definitions and normalize the Pochhammer symbols.
  dsimp only
  simp only [e1245_fp, e1245_ip]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- The first series is dominated by a geometric series.
    apply ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
      (C*(A*B))).of_norm_bounded
    intro n
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow q]
    calc
      _ ≤ (C*‖q‖^n)*(A*B) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (hC (2*n)) (pow_nonneg (norm_nonneg q) n))
          (hAB (n+1)) (norm_nonneg _) (mul_nonneg hC0 (pow_nonneg (norm_nonneg q) n))
      _ = _ := by ring
  · -- Quadratic q-decay dominates any exponential growth in 1/a.
    let M : ℝ := ‖(1/a : ℂ)‖
    have hM : 0 ≤ M := norm_nonneg _
    have hsq := RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_square
      M q hM hq
    apply (hsq.mul_left (M*(B*D))).of_norm_bounded
    intro n
    have hdegree : n^2 ≤ (2*n)*(n+1) := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (Nat.le_succ n)
    have hpow : ‖q^((2*n)*(n+1))‖ ≤ ‖q^(n^2)‖ := by
      rw [norm_pow, norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hdegree
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow (1/a)]
    change (M^(n+1)*‖q^((2*n)*(n+1))‖) *
        ‖(RNotes.Upstream.finiteQPoch (q/a) (q^2) (n+1) *
          RNotes.Upstream.finiteQPoch q (q^2) (n+1))⁻¹‖ ≤ _
    calc
      _ ≤ (M^(n+1)*‖q^(n^2)‖)*(B*D) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hpow (pow_nonneg hM (n+1)))
          (hBD (n+1)) (norm_nonneg _)
          (mul_nonneg (pow_nonneg hM (n+1)) (norm_nonneg _))
      _ = _ := by rw [pow_succ M n]; ring
  · -- The third series is also geometrically dominated.
    apply ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
      (C*A)).of_norm_bounded
    intro n
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow q]
    calc
      _ ≤ (C*‖q‖^n)*A :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (norm_nonneg q) n))
          (hA (n+1)) (norm_nonneg _) (mul_nonneg hC0 (pow_nonneg (norm_nonneg q) n))
      _ = _ := by ring
  · -- The established identity handles all admissible parameters, including q=0.
    have h := RNotes.PartI.Chapter12.Entry_12_4_5.entry_12_4_5 q a
    unfold RNotes.PartI.Chapter12.entry_12_4_5 at h
    have he := h ⟨hq,ha,hden⟩
    simpa only [RNotes.PartI.Chapter12.pinf, e1245_recip_pow] using he
