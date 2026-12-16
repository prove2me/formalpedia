-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_7_15
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:30:32.431038+00:00
-- url     : https://prove2.me/submissions/d34c8a19-9134-4435-9438-e48b3a59be09

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_4b.hex_d9.Def_RNotes_PartII_Chapter01_Entry_1_7_15
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_7_15`

Title: Homogeneous components of an inverse-base formal product.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.15, p. 39, unnumbered display.
Follows from: only in part, from `RNotes.PartII.Chapter01.Entry_1_7_15.relationToSource`. rnote proves Entry 1.7.15 as an identity of formal power series in (a,b): `Entry_1_7_15.identity` (formalPhiA q * formalPhiBInv q = formalRight q) under `CoefficientAdmissible q` (q≠0 and (q;q)_n ≠ 0 for all n, implied by ‖q‖<1, q≠0). The node is the total-degree-N slice with numeric a,b (a≠0). It follows by assembling proved lemmas: `relationToSource`
(homogeneousNumerator = (b/(a q^n);q^-1)_n a^n q^(n^2) for a≠0; homogeneousRightTerm = sum_j expandedCoefficient a^j b^(n-j)), `expandedCoefficient_eq_productCoefficient` (expandedCoefficient q (j+k) j = phiCoefficient j * normalizedInversePhiCoefficient k) and `inversePhiCoefficient_eq_normalized`. No single theorem states the numeric finite convolution.
Difference: Formal power-series statement in rnote vs a finite identity for fixed numbers a,b and each N in the node (follows coefficientwise but needs the assembly above).
Difference: rnote's inverse-base denominators (q^-1;q^-1)_k are `finiteQPoch q⁻¹ q⁻¹ k`, same as node's `qPoch q⁻¹ q⁻¹`.
Difference: Node has ‖q‖<1 as an additional hypothesis (rnote only needs q≠0 and nonvanishing (q;q)_n).
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1),
      (a ^ j * q ^ (j ^ 2) / qPoch q q j) *
        (b ^ (N - j) * q⁻¹ ^ ((N - j) ^ 2) / qPoch q⁻¹ q⁻¹ (N - j))) =
      qPoch (b / (a * q ^ N)) q⁻¹ N * a ^ N * q ^ (N ^ 2) / qPoch q q N := by
  have hadm : RNotes.PartII.Chapter01.Entry_1_7_15.CoefficientAdmissible q := by
    refine ⟨hq0, ?_⟩
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have h' : q * q ^ k = 1 := h.symm
    have hlt : ‖q * q ^ k‖ < 1 := by
      rw [norm_mul, norm_pow, ← pow_succ']
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [h'] at hlt
    norm_num at hlt
  have htermL : (fun j : ℕ =>
        (a ^ j * q ^ (j ^ 2) / qPoch q q j) *
          (b ^ (N - j) * q⁻¹ ^ ((N - j) ^ 2) / qPoch q⁻¹ q⁻¹ (N - j)))
      = fun j : ℕ => a ^ j * b ^ (N - j) *
          (RNotes.PartII.Chapter01.Entry_1_7_15.phiCoefficient q j *
            RNotes.PartII.Chapter01.Entry_1_7_15.inversePhiCoefficient q (N - j)) := by
    funext j
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_7_15.phiCoefficient
      RNotes.PartII.Chapter01.Entry_1_7_15.inversePhiCoefficient
    ring
  have htermR : qPoch (b / (a * q ^ N)) q⁻¹ N * a ^ N * q ^ (N ^ 2) / qPoch q q N
      = RNotes.PartII.Chapter01.Entry_1_7_15.homogeneousRightTerm q a b N := by
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_7_15.homogeneousRightTerm
    rw [RNotes.PartII.Chapter01.Entry_1_7_15.homogeneousNumerator_eq_source q a b N hq0 ha]
  rw [htermL, htermR,
    RNotes.PartII.Chapter01.Entry_1_7_15.homogeneousRightTerm_eq_sum q a b N]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j ≤ N := by
    simp only [Finset.mem_range] at hj
    omega
  have hcoeff := RNotes.PartII.Chapter01.Entry_1_7_15.expandedCoefficient_eq_productCoefficient
    q j (N - j) hadm
  rw [show j + (N - j) = N by omega] at hcoeff
  rw [hcoeff,
    RNotes.PartII.Chapter01.Entry_1_7_15.inversePhiCoefficient_eq_normalized q (N - j) hq0]
  ring
