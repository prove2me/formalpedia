-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_7_3_2_a4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:56:02.055248+00:00
-- url     : https://prove2.me/submissions/ce87a68a-20cd-43c1-8ce2-a08f45a7be4a

import Definitions.hex_0a.hex_42.Def_RamanujanLostNotebook_PartI_ch07_ch07Chi4
import Definitions.hex_ed.hex_9e.Def_RamanujanLostNotebook_PartI_ch07_ch07Coefficient
import Definitions.hex_2d.hex_ce.Def_RamanujanLostNotebook_PartI_ch07_ch07L
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_8b.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Zeta
import Definitions.hex_be.hex_b2.Def_RNotes_PartI_Chapter07_Entry_7_3_2
import Definitions.hex_26.hex_44.Def_RNotes_PartI_Chapter07_Entry_7_3_2_Proof
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_7_3_2_a4`

Title: Even coefficient a4.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Entry 7.3.2, p. 190, eq. (7.3.12).
Follows from: `RNotes.PartI.Chapter07.Entry_7_3_2_Proof.coefficient_four` (`coefficient 4 = 1 / 1152`, in module `RNotes.PartI.Chapter07.Entry_7_3_2_Proof`, which this stub does not import yet; the imported module `RNotes.PartI.Chapter07.Entry_7_3_2` holds only the definitions). The same value is a conjunct of the statement def `RNotes.PartI.Chapter07.Entry_7_3_2.part01LiteralStatement`, which rnote does not prove; use the coefficient theorem.
Difference: coefficient definitions differ in form: platform `ch07Coefficient 4 ch07Chi4 ν = 4 * Γ(ν) * ch07Zeta ν * ch07L 4 ch07Chi4 (ν+1) / (2π/√4)^(2ν+1)`, rnote `RNotes.PartI.Chapter07.Entry_7_3_2.coefficient ν = 4 * Γ(ν) * zetaAt ν * (∑' n, if n = 0 then 0 else chi4 n / n^(ν+1)) / π^(2ν+1)`; the denominators agree via `Real.sqrt 4 = 2`.
Difference: zeta: platform `ch07Zeta s = ∑' n, 1/(n+1)^s`, rnote `zetaAt s = ∑' n, if n = 0 then 0 else 1/n^s`; equal by an index shift (unchecked in Lean; summable for s ≥ 2).
Difference: character: platform `ch07Chi4` tests `n % 2 = 0`, rnote `RNotes.PartI.Chapter07.Entry_7_3_2.chi4` tests `Even n`; same values.
Difference: L-value: platform `ch07L 4 ch07Chi4 s` is a tsum over periods m of the block sum over residues r < 4 of `ch07Chi4 r / (4m+r)^s`; rnote uses the ungrouped series. Regrouping an absolutely summable series at s = 5 (unchecked).
-/
open Filter Asymptotics
namespace RamanujanLostNotebook.PartI

open scoped BigOperators

private theorem entry732a4_chi_bridge (n : ℕ) :
    ch07Chi4 n = RNotes.PartI.Chapter07.Entry_7_3_2.chi4 n := by
  have he : Even n ↔ n % 2 = 0 := by
    rw [even_iff_exists_two_mul]
    constructor
    · rintro ⟨k, hk⟩
      omega
    · intro h
      exact ⟨n / 2, by omega⟩
  simp only [ch07Chi4, RNotes.PartI.Chapter07.Entry_7_3_2.chi4, he]

private theorem entry732a4_chi_period (m r : ℕ) :
    ch07Chi4 (4 * m + r) = ch07Chi4 r := by
  unfold ch07Chi4
  have h2 : (4 * m + r) % 2 = r % 2 := by omega
  have h4 : (4 * m + r) % 4 = r % 4 := by omega
  rw [h2, h4]

private theorem entry732a4_zeta_bridge :
    ch07Zeta 4 = RNotes.PartI.Chapter07.Entry_7_3_2.zetaAt 4 := by
  let g : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 4
  have hg : Summable g := Real.summable_one_div_nat_pow.mpr (by decide)
  have hzero : g 0 = 0 := by norm_num [g]
  have hshift : (∑' n : ℕ, g n) = ch07Zeta 4 := by
    calc
      _ = g 0 + (∑' n : ℕ, g (n + 1)) := hg.tsum_eq_zero_add
      _ = _ := by rw [hzero, zero_add] <;> rfl
  calc
    ch07Zeta 4 = ∑' n : ℕ, g n := hshift.symm
    _ = RNotes.PartI.Chapter07.Entry_7_3_2.zetaAt 4 := by
      unfold RNotes.PartI.Chapter07.Entry_7_3_2.zetaAt
      apply tsum_congr
      intro n
      by_cases hn : n = 0
      · subst n
        norm_num [g]
      · simp [g, hn]

private theorem entry732a4_L_bridge :
    ch07L 4 ch07Chi4 5 =
      (∑' n : ℕ, if n = 0 then 0 else
        RNotes.PartI.Chapter07.Entry_7_3_2.chi4 n / (n : ℝ) ^ 5) := by
  let f : ℕ → ℝ := fun n =>
    if n = 0 then 0 else ch07Chi4 n / (n : ℝ) ^ 5
  have hg : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 5) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hf : Summable f := by
    apply hg.of_norm_bounded
    intro n
    by_cases hn : n = 0
    · subst n
      norm_num [f]
    · have hc : |ch07Chi4 n| ≤ 1 := by
        unfold ch07Chi4
        split_ifs <;> norm_num
      simp only [f, if_neg hn, norm_div, norm_pow, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
      exact div_le_div_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg n) _)
  let e : ℕ × Fin 4 ≃ ℕ := (Nat.divModEquiv 4).symm
  have he : Summable (fun p : ℕ × Fin 4 => f (e p)) :=
    hf.comp_injective e.injective
  have hblock (m : ℕ) :
      ch07LTerm 4 ch07Chi4 5 m = ∑' r : Fin 4, f (e (m, r)) := by
    calc
      ch07LTerm 4 ch07Chi4 5 m =
          ∑ r ∈ Finset.range 4, f (4 * m + r) := by
        unfold ch07LTerm
        apply Finset.sum_congr rfl
        intro r hr
        simp only [f, entry732a4_chi_period]
      _ = ∑' r : Fin 4, f (e (m, r)) := by
        rw [tsum_fintype]
        change (∑ r ∈ Finset.range 4, f (4 * m + r)) =
          ∑ r : Fin 4, f (m * 4 + (r : ℕ))
        rw [Nat.mul_comm m 4]
        first
        | exact (Fin.sum_univ_eq_sum_range (fun r : ℕ => f (4 * m + r))).symm
        | norm_num [Fin.sum_univ_succ, Finset.sum_range_succ] <;> ring
  unfold ch07L
  calc
    (∑' m : ℕ, ch07LTerm 4 ch07Chi4 5 m) =
        ∑' m : ℕ, ∑' r : Fin 4, f (e (m, r)) :=
      tsum_congr hblock
    _ = ∑' p : ℕ × Fin 4, f (e p) := he.tsum_prod.symm
    _ = ∑' n : ℕ, f n := e.tsum_eq f
    _ = (∑' n : ℕ, if n = 0 then 0 else
        RNotes.PartI.Chapter07.Entry_7_3_2.chi4 n / (n : ℝ) ^ 5) := by
      apply tsum_congr
      intro n
      simp only [f, entry732a4_chi_bridge]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
theorem solution : ch07Coefficient 4 ch07Chi4 4 = (1 / 1152 : ℝ) := by
  calc
    ch07Coefficient 4 ch07Chi4 4 =
        RNotes.PartI.Chapter07.Entry_7_3_2.coefficient 4 := by
      unfold ch07Coefficient RNotes.PartI.Chapter07.Entry_7_3_2.coefficient
      change
        4 * Real.Gamma (4 : ℝ) * ch07Zeta 4 * ch07L 4 ch07Chi4 5 /
          (2 * Real.pi / Real.sqrt 4) ^ 9 =
        4 * Real.Gamma (4 : ℝ) * RNotes.PartI.Chapter07.Entry_7_3_2.zetaAt 4 *
          (∑' n : ℕ, if n = 0 then 0 else
            RNotes.PartI.Chapter07.Entry_7_3_2.chi4 n / (n : ℝ) ^ 5) /
          Real.pi ^ 9
      have hs : Real.sqrt (4 : ℝ) = 2 := by norm_num
      have hden : 2 * Real.pi / Real.sqrt 4 = Real.pi := by rw [hs]; ring
      rw [entry732a4_zeta_bridge, entry732a4_L_bridge, hden]
    _ = 1 / 1152 :=
      RNotes.PartI.Chapter07.Entry_7_3_2_Proof.coefficient_four
