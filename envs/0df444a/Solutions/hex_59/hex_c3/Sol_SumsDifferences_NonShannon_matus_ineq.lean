-- Prove2me | solution 1 for SumsDifferences.NonShannon.matus_ineq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:48.271811+00:00
-- url     : https://prove2.me/submissions/45f97ba5-3e0c-4de4-9eb9-294a9ab2e18f

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Theorems.hex_3f.hex_cb.Thm_SumsDifferences_NonShannon_HS_perm_lit
public import Theorems.hex_62.hex_6c.Thm_SumsDifferences_NonShannon_HS_submod_lit
public import Theorems.hex_20.hex_5e.Thm_SumsDifferences_NonShannon_copy_step

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]
set_option maxHeartbeats 2000000
namespace SumsDifferences.NonShannon
theorem _root_.solution (k : ℕ) : ∀ (sw : Bool) {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (_hp : ∀ i ∈ s, 0 ≤ p i) (_hsum : ∑ i ∈ s, p i = 1) (v : Fin 5 → ι → G),
    0 ≤ matusL (HS s p v) k sw := by
  induction k with
  | zero =>
    intro sw ι s p hp hsum v
    have := HS_submod_lit hp hsum v (S := {0, 1}) (T := {0, 4}) (U := {0, 1, 4}) (V := {0})
      (by decide) (by decide)
    simp only [matusL, Nat.cast_zero, zero_mul, add_zero, zero_sub, mul_neg, mul_one,
      neg_zero, zero_div]
    linarith
  | succ k ih =>
    intro sw ι s p hp hsum v
    obtain ⟨s', p', v', hp', hsum', Hfst, Hsnd, CI⟩ := copy_step hp hsum v
    set σ : Equiv.Perm (Fin 5) := Equiv.swap 1 2
    set w : Fin 5 → ι × ι → G := fun j => v' (σ j)
    have IH := ih (!sw) s' p' hp' hsum' w
    have P0 : HS s' p' w {0} = HS s' p' v' {0} := HS_perm_lit hp' v' σ (by decide)
    have P1 : HS s' p' w {1} = HS s' p' v' {2} := HS_perm_lit hp' v' σ (by decide)
    have P2 : HS s' p' w {2} = HS s' p' v' {1} := HS_perm_lit hp' v' σ (by decide)
    have P4 : HS s' p' w {4} = HS s' p' v' {4} := HS_perm_lit hp' v' σ (by decide)
    have P01 : HS s' p' w {0, 1} = HS s' p' v' {0, 2} := HS_perm_lit hp' v' σ (by decide)
    have P02 : HS s' p' w {0, 2} = HS s' p' v' {0, 1} := HS_perm_lit hp' v' σ (by decide)
    have P03 : HS s' p' w {0, 3} = HS s' p' v' {0, 3} := HS_perm_lit hp' v' σ (by decide)
    have P04 : HS s' p' w {0, 4} = HS s' p' v' {0, 4} := HS_perm_lit hp' v' σ (by decide)
    have P12 : HS s' p' w {1, 2} = HS s' p' v' {1, 2} := HS_perm_lit hp' v' σ (by decide)
    have P13 : HS s' p' w {1, 3} = HS s' p' v' {2, 3} := HS_perm_lit hp' v' σ (by decide)
    have P14 : HS s' p' w {1, 4} = HS s' p' v' {2, 4} := HS_perm_lit hp' v' σ (by decide)
    have P23 : HS s' p' w {2, 3} = HS s' p' v' {1, 3} := HS_perm_lit hp' v' σ (by decide)
    have P012 : HS s' p' w {0, 1, 2} = HS s' p' v' {0, 1, 2} := HS_perm_lit hp' v' σ (by decide)
    have P013 : HS s' p' w {0, 1, 3} = HS s' p' v' {0, 2, 3} := HS_perm_lit hp' v' σ (by decide)
    have P014 : HS s' p' w {0, 1, 4} = HS s' p' v' {0, 2, 4} := HS_perm_lit hp' v' σ (by decide)
    have P023 : HS s' p' w {0, 2, 3} = HS s' p' v' {0, 1, 3} := HS_perm_lit hp' v' σ (by decide)
    have F0 : HS s' p' v' {0} = HS s p v {0} := Hfst _ (by decide)
    have F1 : HS s' p' v' {1} = HS s p v {1} := Hfst _ (by decide)
    have F2 : HS s' p' v' {2} = HS s p v {2} := Hfst _ (by decide)
    have F3 : HS s' p' v' {3} = HS s p v {3} := Hfst _ (by decide)
    have F01 : HS s' p' v' {0, 1} = HS s p v {0, 1} := Hfst _ (by decide)
    have F02 : HS s' p' v' {0, 2} = HS s p v {0, 2} := Hfst _ (by decide)
    have F03 : HS s' p' v' {0, 3} = HS s p v {0, 3} := Hfst _ (by decide)
    have F12 : HS s' p' v' {1, 2} = HS s p v {1, 2} := Hfst _ (by decide)
    have F13 : HS s' p' v' {1, 3} = HS s p v {1, 3} := Hfst _ (by decide)
    have F23 : HS s' p' v' {2, 3} = HS s p v {2, 3} := Hfst _ (by decide)
    have F012 : HS s' p' v' {0, 1, 2} = HS s p v {0, 1, 2} := Hfst _ (by decide)
    have F013 : HS s' p' v' {0, 1, 3} = HS s p v {0, 1, 3} := Hfst _ (by decide)
    have F023 : HS s' p' v' {0, 2, 3} = HS s p v {0, 2, 3} := Hfst _ (by decide)
    have F123 : HS s' p' v' {1, 2, 3} = HS s p v {1, 2, 3} := Hfst _ (by decide)
    have F4 : HS s' p' v' {4} = HS s p v {4} := Hsnd _ (by decide)
    have F04 : HS s' p' v' {0, 4} = HS s p v {0, 4} := Hsnd _ (by decide)
    have F14 : HS s' p' v' {1, 4} = HS s p v {1, 4} := Hsnd _ (by decide)
    have F014 : HS s' p' v' {0, 1, 4} = HS s p v {0, 1, 4} := Hsnd _ (by decide)
    have S01_24 := HS_submod_lit hp' hsum' v' (S := {0, 2, 4}) (T := {1, 2, 4}) (U := {0, 1, 2, 4}) (V := {2, 4}) (by decide) (by decide)
    have S01_34 := HS_submod_lit hp' hsum' v' (S := {0, 3, 4}) (T := {1, 3, 4}) (U := {0, 1, 3, 4}) (V := {3, 4}) (by decide) (by decide)
    have S04_123 := HS_submod_lit hp' hsum' v' (S := {0, 1, 2, 3}) (T := {1, 2, 3, 4}) (U := {0, 1, 2, 3, 4}) (V := {1, 2, 3}) (by decide) (by decide)
    have S14_23 := HS_submod_lit hp' hsum' v' (S := {1, 2, 3}) (T := {2, 3, 4}) (U := {1, 2, 3, 4}) (V := {2, 3}) (by decide) (by decide)
    have S23_4 := HS_submod_lit hp' hsum' v' (S := {2, 4}) (T := {3, 4}) (U := {2, 3, 4}) (V := {4}) (by decide) (by decide)
    have S24_1 := HS_submod_lit hp' hsum' v' (S := {1, 2}) (T := {1, 4}) (U := {1, 2, 4}) (V := {1}) (by decide) (by decide)
    have S24_013 := HS_submod_lit hp' hsum' v' (S := {0, 1, 2, 3}) (T := {0, 1, 3, 4}) (U := {0, 1, 2, 3, 4}) (V := {0, 1, 3}) (by decide) (by decide)
    have S34_0 := HS_submod_lit hp' hsum' v' (S := {0, 3}) (T := {0, 4}) (U := {0, 3, 4}) (V := {0}) (by decide) (by decide)
    have S34_1 := HS_submod_lit hp' hsum' v' (S := {1, 3}) (T := {1, 4}) (U := {1, 3, 4}) (V := {1}) (by decide) (by decide)
    have S34_012 := HS_submod_lit hp' hsum' v' (S := {0, 1, 2, 3}) (T := {0, 1, 2, 4}) (U := {0, 1, 2, 3, 4}) (V := {0, 1, 2}) (by decide) (by decide)
    have S02_34 := HS_submod_lit hp' hsum' v' (S := {0, 3, 4}) (T := {2, 3, 4}) (U := {0, 2, 3, 4}) (V := {3, 4}) (by decide) (by decide)
    have S04_13 := HS_submod_lit hp' hsum' v' (S := {0, 1, 3}) (T := {1, 3, 4}) (U := {0, 1, 3, 4}) (V := {1, 3}) (by decide) (by decide)
    have S13_4 := HS_submod_lit hp' hsum' v' (S := {1, 4}) (T := {3, 4}) (U := {1, 3, 4}) (V := {4}) (by decide) (by decide)
    have S14_023 := HS_submod_lit hp' hsum' v' (S := {0, 1, 2, 3}) (T := {0, 2, 3, 4}) (U := {0, 1, 2, 3, 4}) (V := {0, 2, 3}) (by decide) (by decide)
    have S34_2 := HS_submod_lit hp' hsum' v' (S := {2, 3}) (T := {2, 4}) (U := {2, 3, 4}) (V := {2}) (by decide) (by decide)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hii : 0 ≤ (- HS s' p' v' {1} + HS s' p' v' {0, 1} + HS s' p' v' {1, 2} + HS s' p' v' {1, 4}
        - HS s' p' v' {2, 4} - HS s' p' v' {0, 1, 2} - HS s' p' v' {0, 1, 4}
        + HS s' p' v' {0, 2, 4}) := by linarith
    have hkii := mul_nonneg hk hii
    unfold matusL at IH ⊢
    cases sw
    · have hi : 0 ≤ (- HS s' p' v' {0} - 2 * HS s' p' v' {1} - HS s' p' v' {4}
          + 3 * HS s' p' v' {0, 1} + HS s' p' v' {0, 3} + HS s' p' v' {0, 4} + HS s' p' v' {1, 2}
          + HS s' p' v' {1, 3} + 2 * HS s' p' v' {1, 4} - HS s' p' v' {2, 3} - HS s' p' v' {0, 1, 2}
          - HS s' p' v' {0, 1, 3} - 3 * HS s' p' v' {0, 1, 4} + HS s' p' v' {0, 2, 4}) := by linarith
      simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false] at IH ⊢
      simp only [P0, P1, P2, P4, P01, P02, P03, P04, P12, P13, P14, P23, P012, P014, P023] at IH
      simp only [F0, F1, F2, F01, F02, F03, F12, F13, F23, F012, F013, F4, F04, F14, F014] at IH hi hkii
      push_cast
      linarith only [IH, hi, hkii]
    · have hi : 0 ≤ (- HS s' p' v' {0} - HS s' p' v' {1} - HS s' p' v' {2} - HS s' p' v' {4}
          + 3 * HS s' p' v' {0, 1} + HS s' p' v' {0, 3} + HS s' p' v' {0, 4} + HS s' p' v' {1, 2}
          - HS s' p' v' {1, 3} + 2 * HS s' p' v' {1, 4} + HS s' p' v' {2, 3} - HS s' p' v' {0, 1, 2}
          - 3 * HS s' p' v' {0, 1, 4} - HS s' p' v' {0, 2, 3} + HS s' p' v' {0, 2, 4}) := by linarith
      simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false] at IH ⊢
      simp only [P0, P1, P2, P4, P01, P02, P03, P04, P12, P13, P14, P23, P012, P013, P014] at IH
      simp only [F0, F1, F2, F01, F02, F03, F12, F13, F23, F012, F023, F4, F04, F14, F014] at IH hi hkii
      push_cast
      linarith only [IH, hi, hkii]
end SumsDifferences.NonShannon
