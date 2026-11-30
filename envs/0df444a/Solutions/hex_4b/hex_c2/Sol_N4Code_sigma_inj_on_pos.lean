-- Prove2me | solution 1 for N4Code.sigma_inj_on_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:47:00.527853+00:00
-- url     : https://prove2.me/submissions/06796dde-c681-418e-81ef-8f027477678d

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_80.hex_0a.Thm_N4Code_row0_false_of_colVal_356
import Theorems.hex_60.hex_a7.Thm_N4Code_flipCol_injective
import Theorems.hex_00.hex_03.Thm_N4Code_image_type_in_356
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3
import Theorems.hex_d5.hex_d6.Thm_N4Code_rowPermute_symm


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {C C' : Code n} (hC : IsLinear C) (hC' : IsLinear C')
    {ρ : Equiv (Fin 4) (Fin 4)} {p : Equiv (Fin n) (Fin n)} {f : Fin n → Bool}
    (hh : ∀ t : Fin n, C' (p t) = rowPermute ρ (if f t then flipCol (C t) else C t))
    {i j : ℕ} (hi : i = 3 ∨ i = 5 ∨ i = 6) (hj : j = 3 ∨ j = 5 ∨ j = 6)
    (ti tj : Fin n) (hti : colVal (C ti) = i) (htj : colVal (C tj) = j)
    (hne : i ≠ j) : actType ρ (f ti) i ≠ actType ρ (f tj) j := by
  intro h
  have hcti : C ti = col356 i := by
    rcases hi with h3 | h5 | h6
    · rw [h3]
      exact (colVal_eq_three_iff_col3 (C ti)).mp (by simpa [h3] using hti)
    · rw [h5]
      exact (colVal_eq_five_iff_col5 (C ti)).mp (by simpa [h5] using hti)
    · rw [h6]
      exact (colVal_eq_six_iff_col6 (C ti)).mp (by simpa [h6] using hti)
  have hctj : C tj = col356 j := by
    rcases hj with h3 | h5 | h6
    · rw [h3]
      exact (colVal_eq_three_iff_col3 (C tj)).mp (by simpa [h3] using htj)
    · rw [h5]
      exact (colVal_eq_five_iff_col5 (C tj)).mp (by simpa [h5] using htj)
    · rw [h6]
      exact (colVal_eq_six_iff_col6 (C tj)).mp (by simpa [h6] using htj)
  have hcv : colVal (rowPermute ρ (if f ti then flipCol (C ti) else C ti)) =
      colVal (rowPermute ρ (if f tj then flipCol (C tj) else C tj)) := by
    simpa [actType, hcti, hctj] using h
  have h3i : colVal (rowPermute ρ (if f ti then flipCol (C ti) else C ti)) = 3 ∨
      colVal (rowPermute ρ (if f ti then flipCol (C ti) else C ti)) = 5 ∨
      colVal (rowPermute ρ (if f ti then flipCol (C ti) else C ti)) = 6 :=
    image_type_in_356 hC hC' hh ti (by
      rcases hi with h3 | h5 | h6
      · exact Or.inl (by simpa [h3] using hti)
      · exact Or.inr (Or.inl (by simpa [h5] using hti))
      · exact Or.inr (Or.inr (by simpa [h6] using hti)))
  have h3j : colVal (rowPermute ρ (if f tj then flipCol (C tj) else C tj)) = 3 ∨
      colVal (rowPermute ρ (if f tj then flipCol (C tj) else C tj)) = 5 ∨
      colVal (rowPermute ρ (if f tj then flipCol (C tj) else C tj)) = 6 :=
    image_type_in_356 hC hC' hh tj (by
      rcases hj with h3 | h5 | h6
      · exact Or.inl (by simpa [h3] using htj)
      · exact Or.inr (Or.inl (by simpa [h5] using htj))
      · exact Or.inr (Or.inr (by simpa [h6] using htj)))
  have hcol : (if f ti then flipCol (C ti) else C ti) =
      (if f tj then flipCol (C tj) else C tj) := by
    have heq : rowPermute ρ (if f ti then flipCol (C ti) else C ti) =
        rowPermute ρ (if f tj then flipCol (C tj) else C tj) := by
      -- equal colVal of two linear-type columns → equal columns
      rcases h3i with h3i' | h5i' | h6i'
      · have h1 : rowPermute ρ (if f ti then flipCol (C ti) else C ti) = col3 :=
          (colVal_eq_three_iff_col3 _).mp h3i'
        have h2 : rowPermute ρ (if f tj then flipCol (C tj) else C tj) = col3 := by
          rcases h3j with h3j' | h5j' | h6j'
          · exact (colVal_eq_three_iff_col3 _).mp h3j'
          · exfalso; omega
          · exfalso; omega
        exact h1.trans h2.symm
      · have h1 : rowPermute ρ (if f ti then flipCol (C ti) else C ti) = col5 :=
          (colVal_eq_five_iff_col5 _).mp h5i'
        have h2 : rowPermute ρ (if f tj then flipCol (C tj) else C tj) = col5 := by
          rcases h3j with h3j' | h5j' | h6j'
          · exfalso; omega
          · exact (colVal_eq_five_iff_col5 _).mp h5j'
          · exfalso; omega
        exact h1.trans h2.symm
      · have h1 : rowPermute ρ (if f ti then flipCol (C ti) else C ti) = col6 :=
          (colVal_eq_six_iff_col6 _).mp h6i'
        have h2 : rowPermute ρ (if f tj then flipCol (C tj) else C tj) = col6 := by
          rcases h3j with h3j' | h5j' | h6j'
          · exfalso; omega
          · exfalso; omega
          · exact (colVal_eq_six_iff_col6 _).mp h6j'
        exact h1.trans h2.symm
    -- rowPermute is injective
    calc
      (if f ti then flipCol (C ti) else C ti)
          = rowPermute ρ.symm (rowPermute ρ (if f ti then flipCol (C ti) else C ti)) := by
            simpa using (rowPermute_symm ρ.symm _).symm
      _ = rowPermute ρ.symm (rowPermute ρ (if f tj then flipCol (C tj) else C tj)) := by
            rw [heq]
      _ = (if f tj then flipCol (C tj) else C tj) := by
            simpa using (rowPermute_symm ρ.symm _)
  -- the sources are equal; both C ti, C tj are two-bit columns of types i, j
  by_cases hf : f ti = f tj
  · -- same flip: C ti = C tj → colVal i = j
    have hc : C ti = C tj := by
      have h' : flipCol (C ti) = flipCol (C tj) ∨ C ti = C tj := by
        by_cases hb : f ti = true
        · have : f tj = true := by simpa [hf] using hb
          left
          simpa [hb, this] using hcol
        · have : f tj = false := by
            have hb' : f ti = false := by
              by_cases hb0 : f ti = true
              · exfalso
                exact hb hb0
              · cases h : f ti <;> simp [h] at hb0 ⊢
            simpa [hf, hb'] using hb'
          right
          simpa [hb, this] using hcol
      rcases h' with hflip | hid
      · -- flipCol (C ti) = flipCol (C tj) → C ti = C tj
        exact flipCol_injective hflip
      · exact hid
    have hcv' : colVal (C ti) = colVal (C tj) := congrArg colVal hc
    omega
  · -- different flips: one flipped, the other not — row-0 contradiction
    by_cases hb1 : f ti = true
    · have hb2' : f tj = false := by
        by_cases hb2 : f tj = true
        · exfalso
          exact hf (hb1.trans hb2.symm)
        · cases h : f tj <;> simp [h] at hb2 ⊢
      -- flipCol (C ti) = C tj (from hcol)
      have hc : flipCol (C ti) = C tj := by
        simpa [hb1, hb2'] using hcol
      have hbit : (flipCol (C ti)) 0 = true := by
        have hb : C ti 0 = false := row0_false_of_colVal_356 (by
          rcases hi with h3 | h5 | h6
          · exact Or.inl (by simpa [h3] using hti)
          · exact Or.inr (Or.inl (by simpa [h5] using hti))
          · exact Or.inr (Or.inr (by simpa [h6] using hti)))
        simp [flipCol, hb]
      have hb0 : C tj 0 = false := row0_false_of_colVal_356 (by
        rcases hj with h3 | h5 | h6
        · exact Or.inl (by simpa [h3] using htj)
        · exact Or.inr (Or.inl (by simpa [h5] using htj))
        · exact Or.inr (Or.inr (by simpa [h6] using htj)))
      rw [hc, hb0] at hbit
      simp at hbit
    · have hb1' : f ti = false := by
        by_cases hb0 : f ti = true
        · exfalso
          exact hb1 hb0
        · cases h : f ti <;> simp [h] at hb0 ⊢
      by_cases hb2 : f tj = true
      · -- C ti = flipCol (C tj) — row-0 contradiction
        have hc : C ti = flipCol (C tj) := by
          simpa [hb1', hb2] using hcol
        have hbit : (flipCol (C tj)) 0 = true := by
          have hb : C tj 0 = false := row0_false_of_colVal_356 (by
            rcases hj with h3 | h5 | h6
            · exact Or.inl (by simpa [h3] using htj)
            · exact Or.inr (Or.inl (by simpa [h5] using htj))
            · exact Or.inr (Or.inr (by simpa [h6] using htj)))
          simp [flipCol, hb]
        have hb0 : C ti 0 = false := row0_false_of_colVal_356 (by
          rcases hi with h3 | h5 | h6
          · exact Or.inl (by simpa [h3] using hti)
          · exact Or.inr (Or.inl (by simpa [h5] using hti))
          · exact Or.inr (Or.inr (by simpa [h6] using hti)))
        rw [← hc, hb0] at hbit
        simp at hbit
      · exfalso
        have hb2' : f tj = false := by
          by_cases hb3 : f tj = true
          · exfalso
            exact hb2 hb3
          · cases h : f tj <;> simp [h] at hb3 ⊢
        exact hf (hb1'.trans hb2'.symm)
end N4Code
