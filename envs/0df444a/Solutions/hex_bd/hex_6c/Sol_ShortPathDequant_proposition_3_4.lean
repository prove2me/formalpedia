-- Prove2me | solution 1 for ShortPathDequant.proposition_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:58:11.968221+00:00
-- url     : https://prove2.me/submissions/ead26476-8163-4b0a-9ad5-9e238fdd49d3

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_03.hex_d0.Def_ShortPathDequant_CSP

namespace ShortPathDequant

lemma sp34_numSat_lt {n k : ℕ} (I : WCSP n k) (j : Fin I.m) :
    (I.numSat j : ℝ) < 2 ^ I.arity j := by
  classical
  have h1 : I.numSat j < 2 ^ I.arity j := by
    obtain ⟨a, ha⟩ := (I.nontrivial j).2
    have hss : (Finset.univ.filter fun b => I.P j b = true) ⊂ Finset.univ :=
      Finset.filter_ssubset.2 ⟨a, Finset.mem_univ _, by simp [ha]⟩
    have := Finset.card_lt_card hss
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at this
    unfold WCSP.numSat WCSP.arity
    convert this
  exact_mod_cast h1

lemma sp34_C_diff {n k : ℕ} (I : WCSP n k) (j : Fin I.m) (x y : Cube n) :
    I.C j x - I.C j y ≤ if (∃ i ∈ I.vars j, x i ≠ y i) then I.Lambda j * I.w j else 0 := by
  split_ifs with hd
  · have hs := sp34_numSat_lt I j
    have hw : (0 : ℝ) < I.w j := by exact_mod_cast I.w_pos j
    have hs0 : (0 : ℝ) ≤ I.numSat j := Nat.cast_nonneg _
    have hden : 0 < (2 : ℝ) ^ I.arity j - I.numSat j := by linarith
    have key : I.Lambda j * I.w j =
        (I.numSat j : ℝ) / (2 ^ I.arity j - I.numSat j) * I.w j + I.w j := by
      unfold WCSP.Lambda; field_simp; ring
    have hq : 0 ≤ (I.numSat j : ℝ) / (2 ^ I.arity j - I.numSat j) * I.w j :=
      mul_nonneg (div_nonneg hs0 hden.le) hw.le
    rw [key]; unfold WCSP.C; split_ifs <;> linarith
  · push Not at hd
    have : I.localAssign x j = I.localAssign y j := funext fun i => hd i i.2
    simp [WCSP.C, this]

lemma sp34_Lambda_nonneg {n k : ℕ} (I : WCSP n k) (j : Fin I.m) : 0 ≤ I.Lambda j := by
  have hs := sp34_numSat_lt I j
  unfold WCSP.Lambda
  exact div_nonneg (by positivity) (by linarith)

end ShortPathDequant

open MeasureTheory ProbabilityTheory Finset ShortPathDequant
open scoped ENNReal

theorem solution {n k : ℕ} (I : WCSP n k) (xstar : Cube n) (hxstar : I.H xstar = Hmin I.H)
    (r : ℕ) (x : Cube n) (hx : x ∈ restrictedBall I.light xstar r) :
    I.H x ≤ Hmin I.H + 2 * I.LambdaMax * I.davg * r := by
  classical
  simp only [restrictedBall, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨hL, hd⟩ := hx
  set D := Finset.univ.filter fun i => xstar i ≠ x i with hD
  have hDcard : (D.card : ℝ) ≤ r := by
    have : D.card = hammingDist xstar x := rfl
    exact_mod_cast this ▸ hd
  have hwn : ∀ j, (0 : ℝ) ≤ I.w j := fun j => by exact_mod_cast (I.w_pos j).le
  have hLmax : ∀ j, I.Lambda j ≤ I.LambdaMax := fun j =>
    le_ciSup (Set.finite_range _).bddAbove j
  have hLmax0 : 0 ≤ I.LambdaMax := by
    rcases isEmpty_or_nonempty (Fin I.m) with h | ⟨⟨j⟩⟩
    · simp [WCSP.LambdaMax, Real.iSup_of_isEmpty]
    · exact (sp34_Lambda_nonneg I j).trans (hLmax j)
  have hdavg : 0 ≤ I.davg := by
    unfold WCSP.davg WCSP.Sigma WCSP.deg
    exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hwn j)
      (Nat.cast_nonneg _)
  have hterm : ∀ j i, 0 ≤ (if i ∈ I.vars j then I.Lambda j * I.w j else 0) := fun j i => by
    split_ifs
    · exact mul_nonneg (sp34_Lambda_nonneg I j) (hwn j)
    · exact le_rfl
  have h1 : I.H x - I.H xstar ≤
      ∑ j, ∑ i ∈ D, (if i ∈ I.vars j then I.Lambda j * I.w j else 0) := by
    unfold WCSP.H; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => (sp34_C_diff I j x xstar).trans ?_
    split_ifs with h
    · obtain ⟨i, hi, hne⟩ := h
      have hiD : i ∈ D := by simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and]; exact Ne.symm hne
      calc I.Lambda j * I.w j = (if i ∈ I.vars j then I.Lambda j * I.w j else 0) := by simp [hi]
        _ ≤ ∑ i ∈ D, (if i ∈ I.vars j then I.Lambda j * I.w j else 0) :=
          Finset.single_le_sum (f := fun i => if i ∈ I.vars j then I.Lambda j * I.w j else 0)
            (fun i _ => hterm j i) hiD
    · exact Finset.sum_nonneg fun i _ => hterm j i
  have h2 : ∑ j, ∑ i ∈ D, (if i ∈ I.vars j then I.Lambda j * I.w j else 0) ≤
      ∑ _i ∈ D, 2 * I.LambdaMax * I.davg := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i hi => ?_
    have hlight : i ∈ I.light := hL i (by simpa [hD] using hi)
    have hdeg : I.deg i ≤ 2 * I.davg := by simpa [WCSP.light] using hlight
    calc ∑ j, (if i ∈ I.vars j then I.Lambda j * I.w j else 0)
        ≤ ∑ j, (if i ∈ I.vars j then I.LambdaMax * I.w j else 0) :=
          Finset.sum_le_sum fun j _ => by
            split_ifs
            · exact mul_le_mul_of_nonneg_right (hLmax j) (hwn j)
            · exact le_rfl
      _ = I.LambdaMax * I.deg i := by
          rw [WCSP.deg, Finset.mul_sum, Finset.sum_filter]
      _ ≤ I.LambdaMax * (2 * I.davg) := mul_le_mul_of_nonneg_left hdeg hLmax0
      _ = 2 * I.LambdaMax * I.davg := by ring
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : (D.card : ℝ) * (2 * I.LambdaMax * I.davg) ≤ r * (2 * I.LambdaMax * I.davg) :=
    mul_le_mul_of_nonneg_right hDcard (mul_nonneg (mul_nonneg zero_le_two hLmax0) hdavg)
  rw [← hxstar]; linarith
