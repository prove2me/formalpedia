-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_3_4_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T04:03:32.634396+00:00
-- url     : https://prove2.me/submissions/2a84829e-ce79-4c8f-b6b6-8f9899c22b0e

import Definitions.hex_05.hex_0c.Def_RamanujanLostNotebook_PartI_ch03_ch03ClassG
import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_73.hex_4c.Def_RNotes_P2M_PartI_cubic_cf_theta_r3
import Theorems.hex_90.hex_a8.Thm_RamanujanLostNotebook_PartI_entry_3_3_1_a
import Definitions.hex_a3.hex_f3.Def_RNotes_P2M_PartI_cubic_cf_H_r2
import Definitions.hex_9d.hex_97.Def_RNotes_P2M_PartI_theorem_2_3_2_aux
import Definitions.hex_a1.hex_cb.Def_RNotes_P2M_PartI_theorem_3_4_5_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_3_4_5`

Title: Negative cubic value from G class invariants.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Theorem 3.4.5, p. 103.
Follows from: no rnote theorem of this shape; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (n : ℚ) (hn : 0 < n) (hn1 : 1 ≤ n) :
  let p : ℝ := ch03ClassG n ^ 4 + 1 / ch03ClassG n ^ 4
  (((ch03ClassG n) ^ 4) ≠ 0) ∧
  (ch03CubicConverges ((ch03SignedRoot (-(Real.exp ((-Real.pi) * (Real.sqrt (n : ℝ)))))) : ℂ)) ∧
  ((p + (Real.sqrt ((p ^ 2) - 4))) ≠ 0) ∧
  (Multipliable (fun k : ℕ => 1 - (-((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ)) * (((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ) ^ 2) ^ k)) ∧
  (ch03CubicReal (-Real.exp (-Real.pi * Real.sqrt (n : ℝ))) = -Real.sqrt ((p - Real.sqrt (p ^ 2 - 1)) / (p + Real.sqrt (p ^ 2 - 4))) * (Real.sqrt ((p ^ 2 - 2 + Real.sqrt ((p ^ 2 - 1) * (p ^ 2 - 4))) / 2) - Real.sqrt ((p ^ 2 - 4 + Real.sqrt ((p ^ 2 - 1) * (p ^ 2 - 4))) / 2))) := by
  dsimp only
  have hGpos : 0 < ch03ClassG n := classG_pos n hn
  have hGne : ch03ClassG n ≠ 0 := ne_of_gt hGpos
  refine ⟨pow_ne_zero 4 hGne, ?_, ?_, ?_, ?_⟩
  · -- convergence of the continued fraction at the signed cube root
    have hc : 0 < Real.pi * Real.sqrt (n : ℝ) := by positivity
    have hroot : ch03SignedRoot (-(Real.exp ((-Real.pi) * (Real.sqrt (n : ℝ))))) =
        -Real.exp (-(Real.pi * Real.sqrt (n : ℝ)) / 3) := by
      have harg : (-Real.pi) * (Real.sqrt (n : ℝ)) = -(Real.pi * Real.sqrt (n : ℝ)) := by ring
      rw [harg]
      exact (signed_root_exp (c := Real.pi * Real.sqrt (n : ℝ)) hc).2
    rw [hroot]
    have hcast : ((-Real.exp (-(Real.pi * Real.sqrt (n : ℝ)) / 3) : ℝ) : ℂ) =
        -((Real.exp (-(Real.pi * Real.sqrt (n : ℝ)) / 3) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast]
    have hnorm : ‖(-((Real.exp (-(Real.pi * Real.sqrt (n : ℝ)) / 3) : ℝ) : ℂ))‖ < 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_lt_one_iff]
      have : 0 < Real.pi * Real.sqrt (n : ℝ) / 3 := by positivity
      linarith
    exact (entry_3_3_1_a _ hnorm).1
  · -- p + sqrt(p^2 - 4) ≠ 0
    have hpos : 0 < ch03ClassG n ^ 4 + 1 / ch03ClassG n ^ 4 +
        Real.sqrt ((ch03ClassG n ^ 4 + 1 / ch03ClassG n ^ 4) ^ 2 - 4) := by positivity
    exact hpos.ne'
  · -- the infinite product converges
    have hq0 : 0 < Real.exp (-Real.pi * Real.sqrt (n : ℝ)) := Real.exp_pos _
    have hq1 : Real.exp (-Real.pi * Real.sqrt (n : ℝ)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : 0 < Real.pi * Real.sqrt (n : ℝ) := by positivity
      linarith
    have hq2 : ‖((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ) ^ 2‖ < 1 := by
      rw [Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
      exact pow_lt_one₀ hq0.le hq1 (by norm_num)
    have h := RNotes.qPochhammer_converges (-((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ))
      (((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ) ^ 2) hq2
    unfold RNotes.QPochhammerConverges at h
    have hfac : RNotes.qPochhammerFactor (-((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ))
        (((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ) ^ 2) =
        fun k : ℕ => 1 - (-((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ)) *
          (((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ) ^ 2) ^ k := by
      funext k
      simp [RNotes.qPochhammerFactor]
    rw [hfac] at h
    exact h.multipliable
  · -- main equality
    exact t345_main n hn1 rfl

