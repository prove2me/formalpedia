-- Prove2me | solution 1 for SumsDifferences.NonShannon.companion_ineq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:22:41.46579+00:00
-- url     : https://prove2.me/submissions/8ccb9349-b466-4699-b334-a879634ec37c

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_40.hex_f5.Def_SumDifference_CompanionInequality
public import Theorems.hex_0a.hex_e2.Thm_SumsDifferences_NonShannon_HS_joint
public import Theorems.hex_62.hex_6c.Thm_SumsDifferences_NonShannon_HS_submod_lit
public import Theorems.hex_20.hex_5e.Thm_SumsDifferences_NonShannon_copy_step


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
universe u v
variable {ι G : Type*} [DecidableEq G] [Zero G]
set_option maxHeartbeats 4000000
namespace SumsDifferences.NonShannon
theorem _root_.solution (k : ℕ) : ∀ (sw : Bool) {G : Type u} [DecidableEq G] [Zero G] {ι : Type v}
    (s : Finset ι) (p : ι → ℝ) (_hp : ∀ i ∈ s, 0 ≤ p i) (_hsum : ∑ i ∈ s, p i = 1)
    (v : Fin 5 → ι → G), 0 ≤ compL (HS s p v) k sw := by
  induction k with
  | zero =>
    intro sw G _ _ ι s p hp hsum v
    have := HS_submod_lit hp hsum v (S := {0, 4}) (T := {1, 4}) (U := {0, 1, 4}) (V := {4})
      (by decide) (by decide)
    simp only [compL, Nat.cast_zero, zero_mul, add_zero, zero_sub, mul_neg, mul_one,
      neg_zero, zero_div]
    linarith
  | succ k ih =>
    intro sw G _ _ ι s p hp hsum v
    obtain ⟨s', p', v', hp', hsum', Hfst, Hsnd, CI⟩ := copy_step hp hsum v
    set w := jointFam v'
    have IH := ih sw s' p' hp' hsum' w
    have J0 : HS s' p' w {0} = HS s' p' v' {0, 4} := HS_joint hp' v' (j₀ := 0) (by decide) (by decide)
    have J1 : HS s' p' w {1} = HS s' p' v' {1, 4} := HS_joint hp' v' (j₀ := 1) (by decide) (by decide)
    have J2 : HS s' p' w {2} = HS s' p' v' {2, 4} := HS_joint hp' v' (j₀ := 2) (by decide) (by decide)
    have J4 : HS s' p' w {4} = HS s' p' v' {2, 4} := HS_joint hp' v' (j₀ := 4) (by decide) (by decide)
    have J01 : HS s' p' w {0, 1} = HS s' p' v' {0, 1, 4} := HS_joint hp' v' (j₀ := 0) (by decide) (by decide)
    have J02 : HS s' p' w {0, 2} = HS s' p' v' {0, 2, 4} := HS_joint hp' v' (j₀ := 0) (by decide) (by decide)
    have J03 : HS s' p' w {0, 3} = HS s' p' v' {0, 3, 4} := HS_joint hp' v' (j₀ := 0) (by decide) (by decide)
    have J04 : HS s' p' w {0, 4} = HS s' p' v' {0, 2, 4} := HS_joint hp' v' (j₀ := 0) (by decide) (by decide)
    have J12 : HS s' p' w {1, 2} = HS s' p' v' {1, 2, 4} := HS_joint hp' v' (j₀ := 1) (by decide) (by decide)
    have J13 : HS s' p' w {1, 3} = HS s' p' v' {1, 3, 4} := HS_joint hp' v' (j₀ := 1) (by decide) (by decide)
    have J14 : HS s' p' w {1, 4} = HS s' p' v' {1, 2, 4} := HS_joint hp' v' (j₀ := 1) (by decide) (by decide)
    have J23 : HS s' p' w {2, 3} = HS s' p' v' {2, 3, 4} := HS_joint hp' v' (j₀ := 2) (by decide) (by decide)
    have J012 : HS s' p' w {0, 1, 2} = HS s' p' v' {0, 1, 2, 4} := HS_joint hp' v' (j₀ := 0) (by decide) (by decide)
    have J013 : HS s' p' w {0, 1, 3} = HS s' p' v' {0, 1, 3, 4} := HS_joint hp' v' (j₀ := 0) (by decide) (by decide)
    have J014 : HS s' p' w {0, 1, 4} = HS s' p' v' {0, 1, 2, 4} := HS_joint hp' v' (j₀ := 0) (by decide) (by decide)
    have J023 : HS s' p' w {0, 2, 3} = HS s' p' v' {0, 2, 3, 4} := HS_joint hp' v' (j₀ := 0) (by decide) (by decide)
    have F0 : HS s' p' v' {0} = HS s p v {0} := Hfst _ (by decide)
    have F1 : HS s' p' v' {1} = HS s p v {1} := Hfst _ (by decide)
    have F2 : HS s' p' v' {2} = HS s p v {2} := Hfst _ (by decide)
    have F4 : HS s' p' v' {4} = HS s p v {4} := Hsnd _ (by decide)
    have F01 : HS s' p' v' {0, 1} = HS s p v {0, 1} := Hfst _ (by decide)
    have F02 : HS s' p' v' {0, 2} = HS s p v {0, 2} := Hfst _ (by decide)
    have F03 : HS s' p' v' {0, 3} = HS s p v {0, 3} := Hfst _ (by decide)
    have F04 : HS s' p' v' {0, 4} = HS s p v {0, 4} := Hsnd _ (by decide)
    have F12 : HS s' p' v' {1, 2} = HS s p v {1, 2} := Hfst _ (by decide)
    have F13 : HS s' p' v' {1, 3} = HS s p v {1, 3} := Hfst _ (by decide)
    have F14 : HS s' p' v' {1, 4} = HS s p v {1, 4} := Hsnd _ (by decide)
    have F23 : HS s' p' v' {2, 3} = HS s p v {2, 3} := Hfst _ (by decide)
    have F012 : HS s' p' v' {0, 1, 2} = HS s p v {0, 1, 2} := Hfst _ (by decide)
    have F013 : HS s' p' v' {0, 1, 3} = HS s p v {0, 1, 3} := Hfst _ (by decide)
    have F014 : HS s' p' v' {0, 1, 4} = HS s p v {0, 1, 4} := Hsnd _ (by decide)
    have F023 : HS s' p' v' {0, 2, 3} = HS s p v {0, 2, 3} := Hfst _ (by decide)
    have S0123_0124 := HS_submod_lit hp' hsum' v' (S := {0, 1, 2, 3}) (T := {0, 1, 2, 4}) (U := {0, 1, 2, 3, 4}) (V := {0, 1, 2}) (by decide) (by decide)
    have S0123_0134 := HS_submod_lit hp' hsum' v' (S := {0, 1, 2, 3}) (T := {0, 1, 3, 4}) (U := {0, 1, 2, 3, 4}) (V := {0, 1, 3}) (by decide) (by decide)
    have S0123_0234 := HS_submod_lit hp' hsum' v' (S := {0, 1, 2, 3}) (T := {0, 2, 3, 4}) (U := {0, 1, 2, 3, 4}) (V := {0, 2, 3}) (by decide) (by decide)
    have S013_134 := HS_submod_lit hp' hsum' v' (S := {0, 1, 3}) (T := {1, 3, 4}) (U := {0, 1, 3, 4}) (V := {1, 3}) (by decide) (by decide)
    have S023_234 := HS_submod_lit hp' hsum' v' (S := {0, 2, 3}) (T := {2, 3, 4}) (U := {0, 2, 3, 4}) (V := {2, 3}) (by decide) (by decide)
    have S02_04 := HS_submod_lit hp' hsum' v' (S := {0, 2}) (T := {0, 4}) (U := {0, 2, 4}) (V := {0}) (by decide) (by decide)
    have S034_134 := HS_submod_lit hp' hsum' v' (S := {0, 3, 4}) (T := {1, 3, 4}) (U := {0, 1, 3, 4}) (V := {3, 4}) (by decide) (by decide)
    have S034_234 := HS_submod_lit hp' hsum' v' (S := {0, 3, 4}) (T := {2, 3, 4}) (U := {0, 2, 3, 4}) (V := {3, 4}) (by decide) (by decide)
    have S03_04 := HS_submod_lit hp' hsum' v' (S := {0, 3}) (T := {0, 4}) (U := {0, 3, 4}) (V := {0}) (by decide) (by decide)
    have S12_14 := HS_submod_lit hp' hsum' v' (S := {1, 2}) (T := {1, 4}) (U := {1, 2, 4}) (V := {1}) (by decide) (by decide)
    have S13_14 := HS_submod_lit hp' hsum' v' (S := {1, 3}) (T := {1, 4}) (U := {1, 3, 4}) (V := {1}) (by decide) (by decide)
    have S14_34 := HS_submod_lit hp' hsum' v' (S := {1, 4}) (T := {3, 4}) (U := {1, 3, 4}) (V := {4}) (by decide) (by decide)
    have S23_24 := HS_submod_lit hp' hsum' v' (S := {2, 3}) (T := {2, 4}) (U := {2, 3, 4}) (V := {2}) (by decide) (by decide)
    have S24_34 := HS_submod_lit hp' hsum' v' (S := {2, 4}) (T := {3, 4}) (U := {2, 3, 4}) (V := {4}) (by decide) (by decide)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkk : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      rcases Nat.eq_zero_or_pos k with h0 | h1
      · simp [h0]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h1
        have : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := mul_nonneg hk (by linarith)
        linarith
    unfold compL at IH ⊢
    simp only [J0, J1, J2, J4, J01, J02, J03, J04, J12, J13, J14, J23, J012, J013, J014, J023] at IH
    cases sw
    · simp only [Bool.false_eq_true, if_false] at IH ⊢
      have hc : 0 ≤ (- 2 * HS s' p' v' {0} - 2 * HS s' p' v' {1} - HS s' p' v' {4} + 3 * HS s' p' v' {0, 1} + HS s' p' v' {0, 2} + HS s' p' v' {0, 3} + 2 * HS s' p' v' {0, 4} + HS s' p' v' {1, 2} + HS s' p' v' {1, 3} + 2 * HS s' p' v' {1, 4} - HS s' p' v' {2, 3} + HS s' p' v' {2, 4} - HS s' p' v' {0, 1, 2} - HS s' p' v' {0, 1, 3} - 3 * HS s' p' v' {0, 1, 4} - HS s' p' v' {0, 2, 4} - HS s' p' v' {1, 2, 4} + HS s' p' v' {0, 1, 2, 4}) := by linarith [CI, S034_134, S023_234, S0123_0234, S24_34, S02_04, S12_14, S0123_0134, S03_04, S13_14, S0123_0124]
      have hl : 0 ≤ (- 3 * HS s' p' v' {0} - 3 * HS s' p' v' {1} + 5 * HS s' p' v' {0, 1} + 2 * HS s' p' v' {0, 2} + HS s' p' v' {0, 3} + 3 * HS s' p' v' {0, 4} + 2 * HS s' p' v' {1, 2} + HS s' p' v' {1, 3} + 3 * HS s' p' v' {1, 4} - HS s' p' v' {2, 3} - 3 * HS s' p' v' {0, 1, 2} - HS s' p' v' {0, 1, 3} - 5 * HS s' p' v' {0, 1, 4} - 2 * HS s' p' v' {0, 2, 4} - HS s' p' v' {0, 3, 4} - 2 * HS s' p' v' {1, 2, 4} - HS s' p' v' {1, 3, 4} + HS s' p' v' {2, 3, 4} + 3 * HS s' p' v' {0, 1, 2, 4} + HS s' p' v' {0, 1, 3, 4}) := by linarith [CI, S023_234, S0123_0234, S02_04, S12_14, S0123_0134, S03_04, S13_14, S0123_0124]
      have hq : 0 ≤ (- HS s' p' v' {0} - HS s' p' v' {1} + 2 * HS s' p' v' {0, 1} + HS s' p' v' {0, 2} + HS s' p' v' {0, 4} + HS s' p' v' {1, 2} + HS s' p' v' {1, 4} - 2 * HS s' p' v' {0, 1, 2} - 2 * HS s' p' v' {0, 1, 4} - HS s' p' v' {0, 2, 4} - HS s' p' v' {1, 2, 4} + 2 * HS s' p' v' {0, 1, 2, 4}) := by linarith [CI, S02_04, S12_14, S0123_0124]
      have hkl := mul_nonneg hk hl
      have hkq := mul_nonneg hkk hq
      simp only [F0, F1, F4, F01, F02, F03, F04, F12, F13, F14, F23, F012, F013, F014] at IH hc hkl hkq
      push_cast
      linarith only [IH, hc, hkl, hkq]
    · simp only [if_true] at IH ⊢
      have hc : 0 ≤ (- 2 * HS s' p' v' {0} - HS s' p' v' {1} - HS s' p' v' {2} - HS s' p' v' {4} + 3 * HS s' p' v' {0, 1} + HS s' p' v' {0, 2} + HS s' p' v' {0, 3} + 2 * HS s' p' v' {0, 4} + HS s' p' v' {1, 2} - HS s' p' v' {1, 3} + 2 * HS s' p' v' {1, 4} + HS s' p' v' {2, 3} + HS s' p' v' {2, 4} - HS s' p' v' {0, 1, 2} - 3 * HS s' p' v' {0, 1, 4} - HS s' p' v' {0, 2, 3} - HS s' p' v' {0, 2, 4} - HS s' p' v' {1, 2, 4} + HS s' p' v' {0, 1, 2, 4}) := by linarith [CI, S034_234, S013_134, S14_34, S0123_0234, S02_04, S12_14, S0123_0134, S03_04, S23_24, S0123_0124]
      have hl : 0 ≤ (- 3 * HS s' p' v' {0} - 2 * HS s' p' v' {1} - HS s' p' v' {2} + 5 * HS s' p' v' {0, 1} + 2 * HS s' p' v' {0, 2} + HS s' p' v' {0, 3} + 3 * HS s' p' v' {0, 4} + 2 * HS s' p' v' {1, 2} - HS s' p' v' {1, 3} + 2 * HS s' p' v' {1, 4} + HS s' p' v' {2, 3} + HS s' p' v' {2, 4} - 3 * HS s' p' v' {0, 1, 2} - 5 * HS s' p' v' {0, 1, 4} - HS s' p' v' {0, 2, 3} - 2 * HS s' p' v' {0, 2, 4} - HS s' p' v' {0, 3, 4} - 2 * HS s' p' v' {1, 2, 4} + HS s' p' v' {1, 3, 4} - HS s' p' v' {2, 3, 4} + 3 * HS s' p' v' {0, 1, 2, 4} + HS s' p' v' {0, 2, 3, 4}) := by linarith [CI, S013_134, S0123_0234, S02_04, S12_14, S0123_0134, S03_04, S23_24, S0123_0124]
      have hq : 0 ≤ (- HS s' p' v' {0} - HS s' p' v' {1} + 2 * HS s' p' v' {0, 1} + HS s' p' v' {0, 2} + HS s' p' v' {0, 4} + HS s' p' v' {1, 2} + HS s' p' v' {1, 4} - 2 * HS s' p' v' {0, 1, 2} - 2 * HS s' p' v' {0, 1, 4} - HS s' p' v' {0, 2, 4} - HS s' p' v' {1, 2, 4} + 2 * HS s' p' v' {0, 1, 2, 4}) := by linarith [CI, S02_04, S12_14, S0123_0124]
      have hkl := mul_nonneg hk hl
      have hkq := mul_nonneg hkk hq
      simp only [F0, F1, F2, F4, F01, F02, F03, F04, F12, F13, F14, F23, F012, F014, F023] at IH hc hkl hkq
      push_cast
      linarith only [IH, hc, hkl, hkq]
end SumsDifferences.NonShannon
