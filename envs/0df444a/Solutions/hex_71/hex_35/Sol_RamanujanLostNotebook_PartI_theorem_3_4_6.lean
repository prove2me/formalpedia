-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_3_4_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T04:03:35.578061+00:00
-- url     : https://prove2.me/submissions/c61c01a8-0926-4b2d-9f98-8360c7ce7848

import Definitions.hex_cc.hex_62.Def_RamanujanLostNotebook_PartI_ch03_ch03Classg__cc6226
import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_43.hex_d5.Def_RNotes_P2M_PartI_theorem_3_4_6_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_3_4_6`

Title: Positive cubic value from g class invariants.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Theorem 3.4.6, p. 104.
Follows from: no rnote theorem of this shape; prove from the platform definitions.
Difference: the definition `ch03Classg` is imported from the vendored module `Definitions.Def_RamanujanLostNotebook_PartI_ch03_ch03ClassgLower` (text identical to the platform definition); the platform module name `Definitions.Def_RamanujanLostNotebook_PartI_ch03_ch03Classg` differs from the one for `ch03ClassG` only in letter case.
-/
namespace RamanujanLostNotebook.PartI

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (n : ℚ) (hn : 0 < n) :
  let p : ℝ := ch03Classg n ^ 4 - 1 / ch03Classg n ^ 4
  (((ch03Classg n) ^ 4) ≠ 0) ∧
  (ch03CubicConverges ((ch03SignedRoot (Real.exp ((-Real.pi) * (Real.sqrt (n : ℝ))))) : ℂ)) ∧
  (((Real.sqrt ((p ^ 2) + 4)) + p) ≠ 0) ∧
  (Multipliable (fun k : ℕ => 1 - ((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ) * (((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ) ^ 2) ^ k)) ∧
  (ch03CubicReal (Real.exp (-Real.pi * Real.sqrt (n : ℝ))) = Real.sqrt ((Real.sqrt (p ^ 2 + 1) - p) / (Real.sqrt (p ^ 2 + 4) + p)) * (Real.sqrt ((p ^ 2 + 4 + Real.sqrt ((p ^ 2 + 1) * (p ^ 2 + 4))) / 2) - Real.sqrt ((p ^ 2 + 2 + Real.sqrt ((p ^ 2 + 1) * (p ^ 2 + 4))) / 2))) := by
  dsimp only
  have hgpos : 0 < ch03Classg n := classg_pos n hn
  have hgne : ch03Classg n ≠ 0 := ne_of_gt hgpos
  refine ⟨pow_ne_zero 4 hgne, ?_, ?_, ?_, ?_⟩
  · -- convergence of the continued fraction at the signed cube root
    have hc : 0 < Real.pi * Real.sqrt (n : ℝ) := by positivity
    have hroot : ch03SignedRoot (Real.exp ((-Real.pi) * (Real.sqrt (n : ℝ)))) =
        Real.exp (-(Real.pi * Real.sqrt (n : ℝ)) / 3) := by
      have harg : (-Real.pi) * (Real.sqrt (n : ℝ)) = -(Real.pi * Real.sqrt (n : ℝ)) := by ring
      rw [harg]
      exact (signed_root_exp (c := Real.pi * Real.sqrt (n : ℝ)) hc).1
    rw [hroot]
    have hnorm : ‖((Real.exp (-(Real.pi * Real.sqrt (n : ℝ)) / 3) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_lt_one_iff]
      have : 0 < Real.pi * Real.sqrt (n : ℝ) / 3 := by positivity
      linarith
    exact (entry_3_3_1_a _ hnorm).1
  · -- sqrt(p^2+4) + p ≠ 0
    set p : ℝ := ch03Classg n ^ 4 - 1 / ch03Classg n ^ 4 with hp
    have h1 : |p| < Real.sqrt (p ^ 2 + 4) := by
      rw [← Real.sqrt_sq (abs_nonneg p), sq_abs]
      apply Real.sqrt_lt_sqrt (sq_nonneg p)
      nlinarith
    have h2 : -p ≤ |p| := neg_le_abs p
    have h3 : 0 < Real.sqrt (p ^ 2 + 4) + p := by linarith
    exact h3.ne'
  · -- the infinite product converges
    have hq0 : 0 < Real.exp (-Real.pi * Real.sqrt (n : ℝ)) := Real.exp_pos _
    have hq1 : Real.exp (-Real.pi * Real.sqrt (n : ℝ)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : 0 < Real.pi * Real.sqrt (n : ℝ) := by positivity
      linarith
    have hq2 : ‖((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ) ^ 2‖ < 1 := by
      rw [Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
      exact pow_lt_one₀ hq0.le hq1 (by norm_num)
    have h := RNotes.qPochhammer_converges ((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ)
      (((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ) ^ 2) hq2
    unfold RNotes.QPochhammerConverges at h
    have hfac : RNotes.qPochhammerFactor ((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ)
        (((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ) ^ 2) =
        fun k : ℕ => 1 - ((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ) *
          (((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ) ^ 2) ^ k := by
      funext k
      simp [RNotes.qPochhammerFactor]
    rw [hfac] at h
    exact h.multipliable
  · -- main equality
    exact t346_main n hn rfl

