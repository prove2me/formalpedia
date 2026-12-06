-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_7_3_2_a2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:55:50.607717+00:00
-- url     : https://prove2.me/submissions/f162f54c-cdbe-4559-8350-7e0dde3afc53

import Definitions.hex_0a.hex_42.Def_RamanujanLostNotebook_PartI_ch07_ch07Chi4
import Definitions.hex_ed.hex_9e.Def_RamanujanLostNotebook_PartI_ch07_ch07Coefficient
import Definitions.hex_2d.hex_ce.Def_RamanujanLostNotebook_PartI_ch07_ch07L
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_8b.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Zeta
import Definitions.hex_be.hex_b2.Def_RNotes_PartI_Chapter07_Entry_7_3_2
import Mathlib
import Mathlib.NumberTheory.ZetaValues

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_7_3_2_a2`

Title: Even coefficient a2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Entry 7.3.2, p. 190, eq. (7.3.12).
Follows from: `RNotes.PartI.Chapter07.Entry_7_3_2_Proof.coefficient_two` (`coefficient 2 = 1 / 48`, in module `RNotes.PartI.Chapter07.Entry_7_3_2_Proof`, which this stub does not import yet; the imported module `RNotes.PartI.Chapter07.Entry_7_3_2` holds only the definitions). The same value is a conjunct of the statement def `RNotes.PartI.Chapter07.Entry_7_3_2.part01LiteralStatement`, which rnote does not prove; use the coefficient theorem.
Difference: coefficient definitions differ in form: platform `ch07Coefficient 4 ch07Chi4 ν = 4 * Γ(ν) * ch07Zeta ν * ch07L 4 ch07Chi4 (ν+1) / (2π/√4)^(2ν+1)`, rnote `RNotes.PartI.Chapter07.Entry_7_3_2.coefficient ν = 4 * Γ(ν) * zetaAt ν * (∑' n, if n = 0 then 0 else chi4 n / n^(ν+1)) / π^(2ν+1)`; the denominators agree via `Real.sqrt 4 = 2`.
Difference: zeta: platform `ch07Zeta s = ∑' n, 1/(n+1)^s`, rnote `zetaAt s = ∑' n, if n = 0 then 0 else 1/n^s`; equal by an index shift (unchecked in Lean; summable for s ≥ 2).
Difference: character: platform `ch07Chi4` tests `n % 2 = 0`, rnote `RNotes.PartI.Chapter07.Entry_7_3_2.chi4` tests `Even n`; same values.
Difference: L-value: platform `ch07L 4 ch07Chi4 s` is a tsum over periods m of the block sum over residues r < 4 of `ch07Chi4 r / (4m+r)^s`; rnote uses the ungrouped series. Regrouping an absolutely summable series at s = 3 (unchecked).
-/
open Filter Asymptotics
namespace RamanujanLostNotebook.PartI
private lemma entry732_sin_residue (m r : ℕ) (hr : r < 4) :
    Real.sin (Real.pi * ((4 * m + r : ℕ) : ℝ) / 2) = ch07Chi4 r := by
  have harg : Real.pi * ((4 * m + r : ℕ) : ℝ) / 2 =
      Real.pi * (r : ℝ) / 2 + (m : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [harg, Real.sin_add_nat_mul_two_pi]
  interval_cases r
  · norm_num [ch07Chi4]
  · norm_num [ch07Chi4]
  · have h2 : Real.pi * ((2 : ℕ) : ℝ) / 2 = Real.pi := by
      norm_num <;> ring
    rw [h2]
    norm_num [ch07Chi4]
  · have h3 : Real.pi * ((3 : ℕ) : ℝ) / 2 =
        Real.pi / 2 + Real.pi := by
      norm_num <;> ring
    rw [h3, Real.sin_add_pi]
    norm_num [ch07Chi4]

private lemma entry732_zeta_two : ch07Zeta 2 = Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two.summable.tsum_eq_zero_add
  rw [hasSum_zeta_two.tsum_eq] at h
  simpa [ch07Zeta] using h.symm

private lemma entry732_beta_three : ch07L 4 ch07Chi4 3 = Real.pi ^ 3 / 32 := by
  let f : ℕ → ℝ := fun n => (1 : ℝ) / (n : ℝ) ^ 3 *
    Real.sin (Real.pi * (n : ℝ) / 2)
  have hf : HasSum f (Real.pi ^ 3 / 32) :=
    hasSum_L_function_mod_four_eval_three
  let e : ℕ × Fin 4 ≃ ℕ := (Nat.divModEquiv 4).symm
  have he (p : ℕ × Fin 4) : e p = 4 * p.1 + (p.2 : ℕ) := by
    change p.1 * 4 + (p.2 : ℕ) = 4 * p.1 + (p.2 : ℕ)
    rw [Nat.mul_comm p.1 4]
  have hs : Summable (fun p : ℕ × Fin 4 => f (e p)) :=
    hf.summable.comp_injective e.injective
  calc
    ch07L 4 ch07Chi4 3 =
        ∑' m : ℕ, ∑' r : Fin 4, f (e (m, r)) := by
      unfold ch07L
      apply tsum_congr
      intro m
      calc
        ch07LTerm 4 ch07Chi4 3 m =
            ∑ r ∈ Finset.range 4, f (4 * m + r) := by
          unfold ch07LTerm
          apply Finset.sum_congr rfl
          intro r hr
          have hr4 : r < 4 := Finset.mem_range.mp hr
          dsimp [f]
          rw [entry732_sin_residue m r hr4]
          by_cases h0 : 4 * m + r = 0
          · simp [h0]
          · rw [if_neg h0]
            ring
        _ = ∑ r : Fin 4, f (4 * m + (r : ℕ)) :=
          Finset.sum_range (fun r : ℕ => f (4 * m + r))
        _ = ∑' r : Fin 4, f (e (m, r)) := by
          rw [tsum_fintype]
          apply Finset.sum_congr rfl
          intro r _
          rw [he]
    _ = ∑' p : ℕ × Fin 4, f (e p) := hs.tsum_prod.symm
    _ = ∑' n : ℕ, f n := e.tsum_eq f
    _ = Real.pi ^ 3 / 32 := hf.tsum_eq

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution : ch07Coefficient 4 ch07Chi4 2 = (1 / 48 : ℝ) := by
  have hG : Real.Gamma (2 : ℝ) = 1 := by
    simpa using Real.Gamma_nat_eq_factorial 1
  have hS : Real.sqrt (4 : ℝ) = 2 := by norm_num
  change 4 * Real.Gamma (2 : ℝ) * ch07Zeta 2 * ch07L 4 ch07Chi4 3 /
    (2 * Real.pi / Real.sqrt (4 : ℝ)) ^ 5 = (1 / 48 : ℝ)
  rw [hG, entry732_zeta_two, entry732_beta_three, hS]
  field_simp [Real.pi_ne_zero] <;> ring
