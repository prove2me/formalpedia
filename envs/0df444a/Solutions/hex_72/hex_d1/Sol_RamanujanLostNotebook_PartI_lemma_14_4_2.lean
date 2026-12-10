-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_14_4_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T19:22:51.584804+00:00
-- url     : https://prove2.me/submissions/87468d68-135c-475d-a13a-a906e194b35b

import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_15.hex_f1.Def_RNotes_P2M_PartI_lemma_14_4_2_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_14_4_2`

Title: Reciprocal-parameter transformation of eta quotients.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Lemma 14.4.2, p. 324, eq. (14.4.5).
Follows from: Mathlib's Dedekind eta function and its proved S transformation
(`RNotes.PartIII.Chapter06.EtaSTTransform.eta_S`), with the book's `eulerF`
identified with the real q-Pochhammer product.
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hprod : α * β = Real.pi ^ 2) :
    let q := Real.exp (-2 * α)
    let Q := Real.exp (-2 * β)
    (eulerF ((Q : ℂ) ^ 5)).re ≠ 0 ∧
    (eulerF (Real.rpow q (1 / 5 : ℝ) : ℂ)).re ≠ 0 ∧
    (eulerF (Q : ℂ)).re ^ 5 / (eulerF ((Q : ℂ) ^ 5)).re * Real.log Q =
      Real.sqrt 5 * (eulerF (q : ℂ)).re ^ 5 /
        (eulerF (Real.rpow q (1 / 5 : ℝ) : ℂ)).re *
        Real.rpow q (1 / 5 : ℝ) * Real.log q := by
  dsimp only
  set q : ℝ := Real.exp (-2 * α) with hqdef
  set Q : ℝ := Real.exp (-2 * β) with hQdef
  have hq0 : 0 < q := by rw [hqdef]; exact Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hqdef, Real.exp_lt_one_iff]
    linarith
  have hQ0 : 0 < Q := by rw [hQdef]; exact Real.exp_pos _
  have hQ1 : Q < 1 := by
    rw [hQdef, Real.exp_lt_one_iff]
    linarith
  have hqabs : |q| < 1 := by rw [abs_of_pos hq0]; exact hq1
  have hQabs : |Q| < 1 := by rw [abs_of_pos hQ0]; exact hQ1
  have hq150 : 0 < Real.rpow q (1 / 5 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hq151 : Real.rpow q (1 / 5 : ℝ) < 1 := Real.rpow_lt_one hq0.le hq1 (by norm_num)
  have hq15abs : |Real.rpow q (1 / 5 : ℝ)| < 1 := by
    rw [abs_of_pos hq150]; exact hq151
  have hQ50 : 0 < Q ^ 5 := pow_pos hQ0 _
  have hQ51 : Q ^ 5 < 1 := pow_lt_one₀ hQ0.le hQ1 (by norm_num)
  have hQ5abs : |Q ^ 5| < 1 := by rw [abs_of_pos hQ50]; exact hQ51
  have hqE : eulerF (q : ℂ) = (RNotes.PartI.Chapter02.qPochR q q : ℂ) :=
    e1442_eulerF_real q hqabs
  have hq15E : eulerF (Real.rpow q (1 / 5 : ℝ) : ℂ) =
      (RNotes.PartI.Chapter02.qPochR (Real.rpow q (1 / 5 : ℝ))
        (Real.rpow q (1 / 5 : ℝ)) : ℂ) :=
    e1442_eulerF_real _ hq15abs
  have hQE : eulerF (Q : ℂ) = (RNotes.PartI.Chapter02.qPochR Q Q : ℂ) :=
    e1442_eulerF_real Q hQabs
  have hQ5E : eulerF ((Q : ℂ) ^ 5) =
      (RNotes.PartI.Chapter02.qPochR (Q ^ 5) (Q ^ 5) : ℂ) := by
    rw [← Complex.ofReal_pow]
    exact e1442_eulerF_real (Q ^ 5) hQ5abs
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ5E]
    simp only [Complex.ofReal_re]
    exact (RNotes.PartI.Chapter02.qPochR_pos (Q ^ 5) (Q ^ 5) hQ5abs hQ5abs).ne'
  · rw [hq15E]
    simp only [Complex.ofReal_re]
    exact (RNotes.PartI.Chapter02.qPochR_pos _ _ hq15abs hq15abs).ne'
  · have hmain := e1442_main α β hα hβ hprod
    change eulerF (Q : ℂ) ^ 5 / eulerF ((Q : ℂ) ^ 5) * (Real.log Q : ℂ) =
      (Real.sqrt 5 : ℂ) * eulerF (q : ℂ) ^ 5 /
        eulerF (Real.rpow q (1 / 5 : ℝ) : ℂ) *
        (Real.rpow q (1 / 5 : ℝ) : ℂ) * (Real.log q : ℂ) at hmain
    have hmain' := hmain
    rw [hQE, hQ5E, hqE, hq15E] at hmain'
    rw [hqE, hq15E, hQE, hQ5E]
    simp only [Complex.ofReal_re]
    apply Complex.ofReal_inj.mp
    push_cast
    exact hmain'
