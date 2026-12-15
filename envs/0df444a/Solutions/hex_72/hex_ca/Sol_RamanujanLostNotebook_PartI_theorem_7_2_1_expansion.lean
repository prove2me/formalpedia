-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_7_2_1_expansion
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:08:51.379217+00:00
-- url     : https://prove2.me/submissions/c4ccd795-7be2-4214-bf12-6710595c96f1

import Definitions.hex_7a.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Character
import Definitions.hex_ed.hex_9e.Def_RamanujanLostNotebook_PartI_ch07_ch07Coefficient
import Definitions.hex_2d.hex_ce.Def_RamanujanLostNotebook_PartI_ch07_ch07L
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_c3.hex_00.Def_RamanujanLostNotebook_PartI_ch07_ch07Moment
import Definitions.hex_83.hex_35.Def_RamanujanLostNotebook_PartI_ch07_ch07OddG
import Definitions.hex_d6.hex_4b.Def_RamanujanLostNotebook_PartI_ch07_ch07Poch
import Definitions.hex_00.hex_a9.Def_RamanujanLostNotebook_PartI_ch07_ch07PochConverges
import Definitions.hex_38.hex_3e.Def_RamanujanLostNotebook_PartI_ch07_ch07Primitive
import Definitions.hex_8d.hex_29.Def_RamanujanLostNotebook_PartI_ch07_ch07Product
import Definitions.hex_8b.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Zeta
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_b3.hex_29.Def_RNotes_P2M_PartI_theorem_7_3_1_aux
import Definitions.hex_0b.hex_04.Def_RNotes_P2M_PartI_theorem_7_2_1_kernel
import Definitions.hex_cc.hex_1f.Def_RNotes_P2M_PartI_theorem_7_2_1_lambert
import Definitions.hex_ae.hex_95.Def_RNotes_P2M_PartI_theorem_7_2_1_const
import Definitions.hex_77.hex_2f.Def_RNotes_P2M_PartI_theorem_7_2_1_em
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_7_2_1_expansion`

Title: Odd-character all-orders expansion.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Theorem 7.2.1, p. 181, eq. (7.2.1)–(7.2.3).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open Filter Asymptotics
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (k : ℕ) (χ : ℕ → ℝ) (hk : 3 ≤ k)
    (hχ : ch07Primitive k χ) (hodd : χ (k - 1) = -1) :
    (∀ x : ℝ, 0 < x → ch07PochConverges k x ∧ 0 < ch07Product k χ x) ∧
    ∀ N : ℕ, 1 ≤ N →
      (fun x : ℝ => ch07OddG k χ x -
        ∑ n ∈ Finset.Icc 1 N, ch07Coefficient k χ (2 * n) * x ^ (2 * n))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ => x ^ (2 * N)) := by
  have hkpos : 0 < k := by omega
  constructor
  · intro x hx
    constructor
    · intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr1
      have hq0 : 0 < Real.exp (-(k : ℝ) * x) := Real.exp_pos _
      have hq1 : Real.exp (-(k : ℝ) * x) < 1 := by
        rw [Real.exp_lt_one_iff]
        have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
        nlinarith
      have hq : ‖((Real.exp (-(k : ℝ) * x) : ℝ) : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
        exact hq1
      exact ⟨(RNotes.qPochhammer_converges
          ((Real.exp (-(r : ℝ) * x) : ℝ) : ℂ) ((Real.exp (-(k : ℝ) * x) : ℝ) : ℂ) hq).multipliable,
        RNotes.P2M.PartI.Theorem731.ch07Poch_pos x hx hkpos hrpos⟩
    · unfold ch07Product
      apply Finset.prod_pos
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr1
      exact Real.rpow_pos_of_pos (RNotes.P2M.PartI.Theorem731.ch07Poch_pos x hx hkpos hrpos) _
  · intro N hN
    haveI : NeZero k := ⟨by omega⟩
    exact Ch721EM.ch07_expansion_of_derivative (k := k) (χ := χ) hk hχ N hN
      (Ch721EM.ch07_derivative_expansion (k := k) (χ := χ) hk hχ hodd N hN)
