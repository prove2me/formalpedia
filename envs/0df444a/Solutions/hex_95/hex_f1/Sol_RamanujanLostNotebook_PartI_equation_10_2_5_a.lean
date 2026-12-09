-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_10_2_5_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T22:41:36.813761+00:00
-- url     : https://prove2.me/submissions/1b9959d5-fd57-40bc-928a-41ab26f44f34

import Definitions.hex_6d.hex_56.Def_RamanujanLostNotebook_PartI_ch10_ch10Nu
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Theorems.hex_2c.hex_2b.Thm_RamanujanLostNotebook_PartI_equation_10_1_1
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Theorems.hex_d9.hex_92.Thm_RamanujanLostNotebook_PartI_equation_10_2_5_b
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Theorems.hex_3b.hex_b0.Thm_RamanujanLostNotebook_PartI_equation_10_2_5_c
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_10_2_5_a`

Title: Limit of the first numerator.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Section 10.2, p. 242, eq. (10.2.5).
Follows from: `equation_10_1_1`, `equation_10_2_5_b`, `equation_10_2_5_c`, and the
finite-to-analytic q-Pochhammer limit `RNotes.tendsto_finiteQPoch_atTop`, with the finite
identity `(q;q)_{5N} = ∏_{i=1}^5 (q^i; q^5)_N` (Euler's split of `(q;q)_∞` by residue mod 5).
-/
open scoped BigOperators
open Filter
open scoped Topology
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ => (-1 : ℂ) ^ (k + 1) *
      q ^ ((k + 1) * (5 * (k + 1) - 1) / 2) * (1 + q ^ (k + 1))) ∧
    Filter.Tendsto (fun N : ℕ => ch10Nu q N) Filter.atTop
      (nhds (1 + ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) *
        q ^ ((k + 1) * (5 * (k + 1) - 1) / 2) * (1 + q ^ (k + 1)))) := by
  have hb := equation_10_2_5_b q hq
  have hc := equation_10_2_5_c q hq
  have he := equation_10_1_1 q hq
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hpoch (a b : ℂ) (n : ℕ) : qPoch a b n = RNotes.Upstream.finiteQPoch a b n :=
    (RNotes.finiteQPoch_eq_prod_range a b n).symm
  have hinf (a b : ℂ) : qPochInf a b = RNotes.qPochhammerInfinity a b := rfl
  -- `(q;q)_N → (q;q)_∞`
  have hF1 : Tendsto (fun N : ℕ => qPoch q q N) atTop (𝓝 (qPochInf q q)) := by
    have h := RNotes.tendsto_finiteQPoch_atTop q q hq
    have h1 : (fun N : ℕ => qPoch q q N) =
        fun N : ℕ => RNotes.Upstream.finiteQPoch q q N := funext (hpoch q q)
    rw [h1, hinf]
    exact h
  -- partial sums `∑_{j ≤ N} q^(j^2)/(q;q)_j → 1/((q;q^5)_∞ (q^4;q^5)_∞)`
  have hF2 : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (N + 1),
      q ^ (j ^ 2) / qPoch q q j) atTop
      (𝓝 (1 / (qPochInf (q ^ 1) (q ^ 5) * qPochInf (q ^ 4) (q ^ 5)))) := by
    have h1 := he.2.2.2.tendsto_sum_nat
    simpa using (Filter.tendsto_add_atTop_iff_nat 1).mpr h1
  -- finite identity `(q;q)_{5N} = ∏_{i=1}^5 (q^i;q^5)_N`
  have hfin : ∀ N : ℕ, qPoch q q (5 * N) =
      ∏ i ∈ Finset.Icc 1 5, qPoch (q ^ i) (q ^ 5) N := by
    intro N
    induction N with
    | zero => simp [qPoch]
    | succ N ih =>
      have hstep : qPoch q q (5 * (N + 1)) =
          qPoch q q (5 * N) * ∏ k ∈ Finset.range 5, (1 - q * q ^ (5 * N + k)) := by
        rw [show 5 * (N + 1) = 5 * N + 5 by ring]
        simp only [qPoch]
        rw [Finset.prod_range_add]
      rw [hstep, ih]
      have hreindex : (∏ k ∈ Finset.range 5, (1 - q * q ^ (5 * N + k))) =
          ∏ i ∈ Finset.Icc 1 5, (1 - q ^ (5 * N + i)) := by
        refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_range] at hk
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k1 hk1 k2 hk2 h
          omega
        · intro b hb
          simp only [Finset.mem_Icc] at hb
          exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          rw [show 5 * N + (k + 1) = 5 * N + k + 1 by omega, pow_succ']
      rw [hreindex, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      simp only [qPoch]
      rw [Finset.prod_range_succ]
      congr 1
      rw [← pow_mul, ← pow_add]
      rw [show i + 5 * N = 5 * N + i by omega]
  -- limit form: `(q;q)_∞ = ∏_{i=1}^5 (q^i;q^5)_∞`
  have hF4 : qPochInf q q = ∏ i ∈ Finset.Icc 1 5, qPochInf (q ^ i) (q ^ 5) := by
    have h5N : Tendsto (fun N : ℕ => 5 * N) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b, fun a ha => by omega⟩)
    have hlimL : Tendsto (fun N : ℕ => qPoch q q (5 * N)) atTop (𝓝 (qPochInf q q)) :=
      hF1.comp h5N
    have hlimR : Tendsto (fun N : ℕ => ∏ i ∈ Finset.Icc 1 5, qPoch (q ^ i) (q ^ 5) N) atTop
        (𝓝 (∏ i ∈ Finset.Icc 1 5, qPochInf (q ^ i) (q ^ 5))) := by
      apply tendsto_finsetProd
      intro i hi
      have h := RNotes.tendsto_finiteQPoch_atTop (q ^ i) (q ^ 5) hq5
      have h1 : qPoch (q ^ i) (q ^ 5) = RNotes.Upstream.finiteQPoch (q ^ i) (q ^ 5) :=
        funext (hpoch (q ^ i) (q ^ 5))
      rw [h1, hinf]
      exact h
    have hlimR' : Tendsto (fun N : ℕ => qPoch q q (5 * N)) atTop
        (𝓝 (∏ i ∈ Finset.Icc 1 5, qPochInf (q ^ i) (q ^ 5))) := by
      refine Filter.Tendsto.congr' ?_ hlimR
      filter_upwards with N
      exact (hfin N).symm
    exact tendsto_nhds_unique hlimL hlimR'
  have hF4' : qPochInf q q =
      qPochInf (q ^ 1) (q ^ 5) * qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5) *
        qPochInf (q ^ 4) (q ^ 5) * qPochInf (q ^ 5) (q ^ 5) := by
    rw [hF4,
      Finset.prod_Icc_succ_top (by norm_num : 1 ≤ 4 + 1),
      Finset.prod_Icc_succ_top (by norm_num : 1 ≤ 3 + 1),
      Finset.prod_Icc_succ_top (by norm_num : 1 ≤ 2 + 1),
      Finset.prod_Icc_succ_top (by norm_num : 1 ≤ 1 + 1),
      Finset.prod_Icc_succ_top (by norm_num : 1 ≤ 0 + 1)]
    simp
  refine ⟨hb.1, ?_⟩
  have hlim : Tendsto (fun N : ℕ => ch10Nu q N) atTop
      (𝓝 (qPochInf q q *
        (1 / (qPochInf (q ^ 1) (q ^ 5) * qPochInf (q ^ 4) (q ^ 5))))) := by
    simpa [ch10Nu] using hF1.mul hF2
  have hL : qPochInf q q *
        (1 / (qPochInf (q ^ 1) (q ^ 5) * qPochInf (q ^ 4) (q ^ 5))) =
      1 + ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) *
        q ^ ((k + 1) * (5 * (k + 1) - 1) / 2) * (1 + q ^ (k + 1)) := by
    have h1ne : qPochInf (q ^ 1) (q ^ 5) ≠ 0 := he.2.1
    have h4ne : qPochInf (q ^ 4) (q ^ 5) ≠ 0 := he.2.2.1
    rw [hF4', hb.2, hc.2.2.2.2]
    have hf : qPochInf (q ^ 1) (q ^ 5) * qPochInf (q ^ 4) (q ^ 5) ≠ 0 :=
      mul_ne_zero h1ne h4ne
    rw [one_div, ← div_eq_mul_inv, div_eq_iff hf]
    ring
  rw [hL] at hlim
  exact hlim
