-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_3_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:57:10.088798+00:00
-- url     : https://prove2.me/submissions/e30ecdc0-fcb3-47e2-b115-6181e545c6a8

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_85.hex_50.Def_RNotes_PartI_Chapter12_Entry_12_3_4
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_3_4`

Title: Convergent second version of the divergent identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.3.4, p. 267, eq. (12.3.7).
Follows from: `RNotes.PartI.Chapter12.Entry_12_3_4.entry_12_3_4 (q a) (h : Domain q a)`, the regularized display (12.3.7); `Domain q a` is `‖q‖ < 1 ∧ q ≠ 0 ∧ a ≠ 0 ∧ ∀ k : ℤ, a ≠ -(q ^ k)`. The printed first version (12.3.5), whose first series diverges, is not this node. Note: do not use the Statements.lean definition of the same name: it writes `p := qPochhammerFactor`, a single factor `1 - a * q ^ n`, where the book has a finite product, so it
is not the identity the entry theorem proves.
Difference: the orbit condition of `Domain` follows from the node's `hd1` (`1 + a * q ^ n ≠ 0` for all `n : ℤ`); `hd0`, `hd2` are extra.
Difference: the node adds `Summable` conjuncts for its series; the rnote theorem is only the `tsum` equation, so summability must be proved separately.
Difference: argument forms `-(a * q ^ 2)`, `-(q ^ 2 / a)` in rnote versus `(-a) * (q ^ 2)`, `(-(q ^ 2)) / a` in the node.
Difference: rnote `poch` (`RNotes.PartI.Chapter12.PF.poch`) is the recursive `RNotes.Upstream.finiteQPoch`; platform `qPoch` is a `Finset.range` product; they are equal by `RNotes.finiteQPoch_eq_prod_range`.
Difference: rnote `pinf` is `qPochhammerInfinity`, the same product as platform `qPochInf` (name only).
Difference: rnote `ramPhi`/`ramPsi` (namespace `RNotes.PartI.Chapter12.PF`) have the same formulas as platform `thetaPhi`/`thetaPsi` (name only).
-/
namespace RamanujanLostNotebook.PartI

open RNotes Filter
open scoped BigOperators Topology

private theorem entry1234_qPoch_eq_finite (a Q : ℂ) (n : ℕ) :
    qPoch a Q n = RNotes.Upstream.finiteQPoch a Q n :=
  (RNotes.finiteQPoch_eq_prod_range a Q n).symm

private theorem entry1234_qPochInf_eq (a Q : ℂ) :
    qPochInf a Q = RNotes.qPochhammerInfinity a Q := rfl

private theorem entry1234_thetaPhi_eq (q : ℂ) :
    thetaPhi q = RNotes.PartI.Chapter12.PF.ramPhi q := rfl

private theorem entry1234_source_summable (q a : ℂ) (hq : ‖q‖ < 1)
    (hd : ∀ n : ℕ,
      qPoch ((-a) * q ^ 2) (q ^ 2) n *
        qPoch (-(q ^ 2) / a) (q ^ 2) n ≠ 0) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch q (q ^ 2) n *
      q ^ (n ^ 2) /
        (qPoch ((-a) * q ^ 2) (q ^ 2) n *
          qPoch (-(q ^ 2) / a) (q ^ 2) n)) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hf (n : ℕ) :
      RNotes.Upstream.finiteQPoch ((-a) * q ^ 2) (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (-(q ^ 2) / a) (q ^ 2) n ≠ 0 := by
    simpa only [entry1234_qPoch_eq_finite] using hd n
  have hAinf := RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch
    ((-a) * q ^ 2) (q ^ 2) hQ (fun n => left_ne_zero_of_mul (hf n))
  have hBinf := RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch
    (-(q ^ 2) / a) (q ^ 2) hQ (fun n => right_ne_zero_of_mul (hf n))
  obtain ⟨D, hD⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      q (q ^ 2) hQ
  obtain ⟨A, hA⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      ((-a) * q ^ 2) (q ^ 2) hQ hAinf
  obtain ⟨B, hB⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-(q ^ 2) / a) (q ^ 2) hQ hBinf
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hgeom : Summable (fun n : ℕ => (D * (A * B)) * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
  apply hgeom.of_norm_bounded
  intro n
  have hn : n ≤ n ^ 2 := by
    cases n with
    | zero => simp
    | succ k => nlinarith [Nat.zero_le k]
  have hp : ‖q‖ ^ (n ^ 2) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hn
  have hInv :
      ‖(RNotes.Upstream.finiteQPoch ((-a) * q ^ 2) (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (-(q ^ 2) / a) (q ^ 2) n)⁻¹‖ ≤ A * B := by
    rw [mul_inv, norm_mul]
    exact mul_le_mul (hA n) (hB n) (norm_nonneg _) hA0
  simp only [entry1234_qPoch_eq_finite, div_eq_mul_inv, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    _ ≤ (D * ‖q‖ ^ n) * (A * B) :=
      mul_le_mul
        (mul_le_mul (hD n) hp (pow_nonneg (norm_nonneg q) _) hD0)
        hInv (norm_nonneg _) (mul_nonneg hD0 (pow_nonneg (norm_nonneg q) n))
    _ = (D * (A * B)) * ‖q‖ ^ n := by ring

private noncomputable def entry1234_coeff (a x : ℂ) : ℂ :=
  (1 + 1 / a) * (1 + a) / ((1 + a * x) * (1 + x / a))

private noncomputable def entry1234_pos (q a : ℂ) (n : ℕ) : ℂ :=
  q ^ RNotesQseries.triangular n * entry1234_coeff a (q ^ n)

private noncomputable def entry1234_bilat (q a : ℂ) (n : ℤ) : ℂ :=
  (1 + 1 / a) * (1 + a) * q ^ (n * (n + 1) / 2) /
    ((1 + a * q ^ n) * (1 + q ^ n / a))

private theorem entry1234_coeff_limit (q a : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => entry1234_coeff a (q ^ n)) atTop
      (𝓝 ((1 + 1 / a) * (1 + a))) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hA : Tendsto (fun n : ℕ => (1 : ℂ) + a * q ^ n) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 : ℂ))).add (ht.const_mul a)
  have hB : Tendsto (fun n : ℕ => (1 : ℂ) + q ^ n / a) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv, zero_mul, add_zero] using
      (tendsto_const_nhds (x := (1 : ℂ))).add (ht.mul_const a⁻¹)
  have hC : Tendsto (fun _ : ℕ => (1 + 1 / a) * (1 + a)) atTop
      (𝓝 ((1 + 1 / a) * (1 + a))) := tendsto_const_nhds
  have h := hC.div (hA.mul hB) (by norm_num : (1 : ℂ) * 1 ≠ 0)
  change Tendsto (fun n : ℕ => entry1234_coeff a (q ^ n)) atTop
    (𝓝 (((1 + 1 / a) * (1 + a)) / ((1 : ℂ) * 1))) at h
  simpa only [mul_one, div_one] using h

private theorem entry1234_pos_summable (q a : ℂ) (hq : ‖q‖ < 1) :
    Summable (entry1234_pos q a) :=
  RNotes.PartI.Chapter12.PF.summable_pow_mul_of_tendsto hq (fun n => by
    change n ≤ n * (n + 1) / 2
    rw [RNotes.forward_triangular_eq_choose_add]
    omega) (entry1234_coeff_limit q a hq)

private theorem entry1234_bilat_pos (q a : ℂ) (n : ℕ) :
    entry1234_bilat q a (n : ℤ) = entry1234_pos q a n := by
  unfold entry1234_bilat entry1234_pos entry1234_coeff
  change (1 + 1 / a) * (1 + a) * q ^ thetaForwardInteger (n : ℤ) /
      ((1 + a * q ^ (n : ℤ)) * (1 + q ^ (n : ℤ) / a)) = _
  rw [← thetaForwardExponent_cast, zpow_natCast,
    thetaForwardExponent_natCast, zpow_natCast]
  change _ = q ^ (n * (n + 1) / 2) *
    ((1 + 1 / a) * (1 + a) / ((1 + a * q ^ n) * (1 + q ^ n / a)))
  ring

private theorem entry1234_bilat_neg (q a : ℂ) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (n : ℕ) : entry1234_bilat q a (-(n : ℤ)) = q ^ n * entry1234_pos q a n := by
  have hx : q ^ n ≠ 0 := pow_ne_zero _ hq0
  have hd : (1 + a * (q ^ n)⁻¹) * (1 + (q ^ n)⁻¹ / a) =
      ((1 + a * q ^ n) * (1 + q ^ n / a)) / (q ^ n) ^ 2 := by
    field_simp [hx, ha] <;> ring
  have hp : q ^ (n * (n - 1) / 2) * (q ^ n) ^ 2 =
      q ^ n * q ^ RNotesQseries.triangular n := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    change n * (n - 1) / 2 + n * 2 = n + n * (n + 1) / 2
    rw [RNotes.forward_triangular_eq_choose_add, Nat.choose_two_right]
    omega
  unfold entry1234_bilat entry1234_pos entry1234_coeff
  change (1 + 1 / a) * (1 + a) * q ^ thetaForwardInteger (-(n : ℤ)) /
      ((1 + a * q ^ (-(n : ℤ))) * (1 + q ^ (-(n : ℤ)) / a)) = _
  rw [← thetaForwardExponent_cast, zpow_natCast, thetaForwardExponent_neg_natCast,
    zpow_neg, zpow_natCast, hd, div_div_eq_mul_div]
  calc
    _ = (1 + 1 / a) * (1 + a) * (q ^ (n * (n - 1) / 2) * (q ^ n) ^ 2) /
        ((1 + a * q ^ n) * (1 + q ^ n / a)) := by ring
    _ = _ := by rw [hp]; ring

private theorem entry1234_bilat_summable (q a : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (ha : a ≠ 0) :
    Summable (entry1234_bilat q a) := by
  have hp := entry1234_pos_summable q a hq
  have hn : Summable (fun n : ℕ => q ^ n * entry1234_pos q a n) := by
    apply hp.norm.of_norm_bounded
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg q) hq.le)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact hp.congr (fun n => (entry1234_bilat_pos q a n).symm)
  · exact hn.congr (fun n => (entry1234_bilat_neg q a hq0 ha n).symm)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes Filter
open scoped BigOperators Topology
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, ((qPoch (((-a) * (q ^ 2))) ((q ^ 2)) (n)) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 2)) (n))) ≠ 0)
    (hd1 : ∀ n : ℤ, ((1 + (a * (q ^ n))) * (1 + ((q ^ n) / a))) ≠ 0)
    (hd2 : (((qPochInf ((q ^ 2)) ((q ^ 2))) * (qPochInf (((-a) * q)) (q))) * (qPochInf (((-q) / a)) (q))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => (((((-1 : ℂ) ^ n) * (qPoch (q) ((q ^ 2)) (n))) * (q ^ (n ^ 2))) / ((qPoch (((-a) * (q ^ 2))) ((q ^ 2)) (n)) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 2)) (n))))
    let s1 : ℤ → ℂ := fun n => ((((1 + (1 / a)) * (1 + a)) * (q ^ ((n * (n + 1)) / 2))) / ((1 + (a * (q ^ n))) * (1 + ((q ^ n) / a))))
    Summable s0 ∧ Summable s1 ∧
      (∑' n : ℕ, s0 n) = ((((qPochInf (q) ((q ^ 2))) / (2 * (qPochInf ((q ^ 2)) ((q ^ 2))))) * (∑' n : ℤ, s1 n)) + (((qPochInf (q) ((q ^ 2))) * (thetaPhi ((-q)))) / ((2 * (qPochInf (((-a) * q)) (q))) * (qPochInf (((-q) / a)) (q))))) := by
  have hreg : RNotes.PartI.Chapter12.Entry_12_3_4.Domain q a := by
    refine ⟨hq, hq0, ha, ?_⟩
    intro k hk
    have hb := right_ne_zero_of_mul (hd1 k)
    have hqk : q ^ k ≠ 0 := zpow_ne_zero k hq0
    apply hb
    rw [hk, div_neg, div_self hqk]
    ring
  dsimp only
  refine ⟨entry1234_source_summable q a hq hd0,
    entry1234_bilat_summable q a hq hq0 ha, ?_⟩
  simpa only [entry1234_qPoch_eq_finite, entry1234_qPochInf_eq,
    entry1234_thetaPhi_eq, RNotes.PartI.Chapter12.PF.poch,
    RNotes.PartI.Chapter12.PF.pinf, neg_mul, neg_div] using
      RNotes.PartI.Chapter12.Entry_12_3_4.entry_12_3_4 q a hreg
