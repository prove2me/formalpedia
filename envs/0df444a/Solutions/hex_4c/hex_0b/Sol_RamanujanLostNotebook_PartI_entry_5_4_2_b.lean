-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_5_4_2_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:22:59.527402+00:00
-- url     : https://prove2.me/submissions/e3d763e1-3242-4e00-8468-7bfcf70afe4c

import Definitions.hex_be.hex_25.Def_RamanujanLostNotebook_PartI_ch05_ch05K
import Definitions.hex_8a.hex_76.Def_RamanujanLostNotebook_PartI_ch05_ch05TRatio
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_5a.hex_03.Def_RNotes_PartI_Chapter05_Entry_5_4_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_5_4_2_b`

Title: Product ratio for the singular parameter at 39.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.4.2, p. 138, eq. (5.4.11).
Follows from: `RNotes.PartI.Chapter05.Entry_5_4_2.entry_5_4_2_product` (equation (5.4.11)); no statement def (Chapter05 Statements.lean holds only a source-locator list).
Difference: hypotheses as in part a (explicit vs IsSingularModulus 39 k, IsSingularModulus (13/3) l); ch05TRatio vs Entry_5_4_2.t.
Difference: thetaChi q = qPochInf (-q) (q^2) matches rnote qPochhammerInfinity (-(q133)) (q133^2); thetaChi (q^3) = qPochInf (-(q^3)) ((q^3)^2) vs rnote qPochhammerInfinity (-(q133)^3) (q133^6), needs (q^3)^2 = q^6. rnote's `Entry_5_4_2.q133` is the same real exp(-π√(13/3)).
Difference: extra conjuncts: two Multipliable facts and thetaChi (q^3) ≠ 0; not in rnote (unchecked, follow from 0 < q < 1).
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1)
    (hK : ch05K (Real.sqrt (1 - k ^ 2)) / ch05K k = Real.sqrt 39)
    (hL : ch05K (Real.sqrt (1 - l ^ 2)) / ch05K l = Real.sqrt (13 / 3 : ℝ)) :
    let q : ℂ := (Real.exp (-Real.pi * Real.sqrt (13 / 3 : ℝ)) : ℝ)
    Multipliable (fun j : ℕ => 1 - (-q) * (q ^ 2) ^ j) ∧
    Multipliable (fun j : ℕ => 1 - (-(q ^ 3)) * ((q ^ 3) ^ 2) ^ j) ∧
    thetaChi (q ^ 3) ≠ 0 ∧
    (ch05TRatio k l : ℂ) = (Real.exp (-Real.pi * Real.sqrt (13 / 3 : ℝ) / 12) : ℝ) *
      thetaChi q / thetaChi (q ^ 3) := by
  have hk : RNotes.PartI.Chapter05.ClassInvariantDefs.IsSingularModulus 39 k := by
    refine ⟨hk0, hk1, ?_⟩
    simpa only [RNotes.PartI.Chapter05.ClassInvariantDefs.compl,
      RNotes.PartI.Chapter05.ClassInvariantDefs.completeEllipticK, ch05K] using hK
  have hl : RNotes.PartI.Chapter05.ClassInvariantDefs.IsSingularModulus (13 / 3) l := by
    refine ⟨hl0, hl1, ?_⟩
    simpa only [RNotes.PartI.Chapter05.ClassInvariantDefs.compl,
      RNotes.PartI.Chapter05.ClassInvariantDefs.completeEllipticK, ch05K] using hL
  let q : ℂ := (RNotes.PartI.Chapter05.Entry_5_4_2.q133 : ℂ)
  have hq0 : 0 < RNotes.PartI.Chapter05.Entry_5_4_2.q133 := Real.exp_pos _
  have hq1 : RNotes.PartI.Chapter05.Entry_5_4_2.q133 < 1 := by
    unfold RNotes.PartI.Chapter05.Entry_5_4_2.q133
    apply Real.exp_lt_one_iff.mpr
    have hr : 0 < Real.sqrt (13 / 3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have hp := mul_pos Real.pi_pos hr
    rw [neg_mul]
    exact neg_neg_of_pos hp
  have hq : ‖q‖ < 1 := by
    change ‖(RNotes.PartI.Chapter05.Entry_5_4_2.q133 : ℂ)‖ < 1
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hq32 : ‖(q ^ 3) ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg (q ^ 3)) hq3 (by decide)
  have hm1 : Multipliable (fun j : ℕ => 1 - (-q) * (q ^ 2) ^ j) :=
    (RNotes.qPochhammer_converges (-q) (q ^ 2) hq2).multipliable
  have hm2 : Multipliable (fun j : ℕ => 1 - (-(q ^ 3)) * ((q ^ 3) ^ 2) ^ j) :=
    (RNotes.qPochhammer_converges (-(q ^ 3)) ((q ^ 3) ^ 2) hq32).multipliable
  have ht : ch05TRatio k l = RNotes.PartI.Chapter05.Entry_5_4_2.t k l := rfl
  have hpow : (q ^ 3) ^ 2 = q ^ 6 := by ring
  have hval : (ch05TRatio k l : ℂ) =
      (Real.exp (-Real.pi * Real.sqrt (13 / 3 : ℝ) / 12) : ℝ) *
        thetaChi q / thetaChi (q ^ 3) := by
    change (ch05TRatio k l : ℂ) =
      (Real.exp (-Real.pi * Real.sqrt (13 / 3 : ℝ) / 12) : ℂ) *
        RNotes.qPochhammerInfinity (-q) (q ^ 2) /
          RNotes.qPochhammerInfinity (-(q ^ 3)) ((q ^ 3) ^ 2)
    rw [ht, hpow]
    exact RNotes.PartI.Chapter05.Entry_5_4_2.entry_5_4_2_product k l hk hl
  have ht0 : ch05TRatio k l ≠ 0 := by
    rw [ht]
    exact (RNotes.PartI.Chapter05.Entry_5_4_2.t_pos k l hk hl).1.ne'
  have hden : thetaChi (q ^ 3) ≠ 0 := by
    intro hz
    have hzero := hval
    rw [hz, div_zero] at hzero
    exact (Complex.ofReal_ne_zero.mpr ht0) hzero
  exact ⟨hm1, hm2, hden, hval⟩
