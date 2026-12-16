-- Prove2me | solution 1 for AfifurrahmanWicaksono2026.RSL2_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T01:26:47.533341+00:00
-- url     : https://prove2.me/submissions/e67cdc55-0a91-4ca5-875a-c8c8e61dbfd2

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib
open AfifurrahmanWicaksono2026

open Polynomial

theorem solution (H : ℕ) (hH : 1 ≤ H) : RSL 2 H + 2 = C2 H 1 + C2 H (-1) := by
  have diag_iff : ∀ A : Matrix (Fin 2) (Fin 2) ℤ, ¬ IsDiagonalizableC A ↔ ((A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 = 0 ∧
      ¬ (A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 = A 1 1)) := by
    intro A
    set a := A 0 0 with ha
    set b := A 0 1 with hb
    set c := A 1 0 with hc
    set d := A 1 1 with hd
    have hB : toC A = !![(a : ℂ), b; c, d] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [toC, ha, hb, hc, hd]
    constructor
    · intro hnd
      by_contra hcon
      apply hnd
      unfold IsDiagonalizableC
      rw [hB]
      by_cases hbc : b = 0 ∧ c = 0
      · refine ⟨1, isUnit_one, ![(a : ℂ), d], ?_⟩
        rw [hbc.1, hbc.2]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      · have hdisc : (a - d) ^ 2 + 4 * b * c ≠ 0 := by
          intro h0; apply hcon; refine ⟨h0, ?_⟩; rintro ⟨h1, h2, _⟩; exact hbc ⟨h1, h2⟩
        obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (((a : ℂ) - d) ^ 2 + 4 * b * c)
        have hs0 : s ≠ 0 := by
          rintro rfl; apply hdisc; exact_mod_cast (by simpa using hs : ((a : ℂ) - d) ^ 2 + 4 * b * c = 0)
        set l1 : ℂ := ((a : ℂ) + d + s) / 2 with hl1
        set l2 : ℂ := ((a : ℂ) + d - s) / 2 with hl2
        have r1 : l1 ^ 2 - ((a : ℂ) + d) * l1 + ((a : ℂ) * d - (b : ℂ) * c) = 0 := by
          rw [hl1]; linear_combination (1/4 : ℂ) * hs.symm
        have r2 : l2 ^ 2 - ((a : ℂ) + d) * l2 + ((a : ℂ) * d - (b : ℂ) * c) = 0 := by
          rw [hl2]; linear_combination (1/4 : ℂ) * hs.symm
        have hl12 : l1 - l2 = s := by rw [hl1, hl2]; ring
        by_cases hc0 : c = 0
        · have hb0 : b ≠ 0 := fun h => hbc ⟨h, hc0⟩
          have hcC : (c : ℂ) = 0 := by exact_mod_cast hc0
          have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb0
          let P : Matrix (Fin 2) (Fin 2) ℂ := !![l1 - d, b; l2 - d, b]
          have hdet : P.det ≠ 0 := by
            simp only [P, Matrix.det_fin_two_of]
            have : (l1 - d) * b - b * (l2 - d) = b * s := by rw [← hl12]; ring
            rw [this]; exact mul_ne_zero hbC hs0
          have hPA : P * !![(a : ℂ), b; c, d] = Matrix.diagonal ![l1, l2] * P := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [P, Matrix.mul_apply, Fin.sum_univ_two, hcC] <;>
              first
              | ring1
              | linear_combination r1
              | linear_combination r2
              | linear_combination (-1 : ℂ) * r1
              | linear_combination (-1 : ℂ) * r2
              | linear_combination (-1 : ℂ) * r1 - (b : ℂ) * hcC
              | linear_combination (-1 : ℂ) * r2 - (b : ℂ) * hcC
              | linear_combination r1 + (b : ℂ) * hcC
              | linear_combination r2 + (b : ℂ) * hcC
          refine ⟨P, (Matrix.isUnit_iff_isUnit_det P).mpr (IsUnit.mk0 _ hdet), ![l1, l2], ?_⟩
          rw [hPA, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hdet), Matrix.mul_one]
        · have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
          let P : Matrix (Fin 2) (Fin 2) ℂ := !![(c : ℂ), l1 - a; c, l2 - a]
          have hdet : P.det ≠ 0 := by
            simp only [P, Matrix.det_fin_two_of]
            have : (c : ℂ) * (l2 - a) - (l1 - a) * c = -(c * s) := by rw [← hl12]; ring
            rw [this]; exact neg_ne_zero.mpr (mul_ne_zero hcC hs0)
          have hPA : P * !![(a : ℂ), b; c, d] = Matrix.diagonal ![l1, l2] * P := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;>
              first
              | ring1
              | linear_combination r1
              | linear_combination r2
              | linear_combination (-1 : ℂ) * r1
              | linear_combination (-1 : ℂ) * r2
              | linear_combination (-1 : ℂ) * r1 - (b : ℂ) * hcC
              | linear_combination (-1 : ℂ) * r2 - (b : ℂ) * hcC
              | linear_combination r1 + (b : ℂ) * hcC
              | linear_combination r2 + (b : ℂ) * hcC
          refine ⟨P, (Matrix.isUnit_iff_isUnit_det P).mpr (IsUnit.mk0 _ hdet), ![l1, l2], ?_⟩
          rw [hPA, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hdet), Matrix.mul_one]
    · rintro ⟨hdisc, hns⟩ ⟨P, hP, dd, hPD⟩
      rw [hB] at hPD
      set Bm : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), b; c, d] with hBm
      have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
      have htr : (Matrix.diagonal dd).trace = Bm.trace := by
        rw [← hPD, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mul]
      have hdt : (Matrix.diagonal dd).det = Bm.det := by
        rw [← hPD, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, mul_comm, ← mul_assoc,
          Ring.inverse_mul_cancel _ hPdet, one_mul]
      simp [Matrix.trace_fin_two, Matrix.det_fin_two, hBm, Fin.prod_univ_two] at htr hdt
      have hdiscC : ((a : ℂ) - d) ^ 2 + 4 * b * c = 0 := by exact_mod_cast hdisc
      have heq : dd 0 = dd 1 := by
        have : (dd 0 - dd 1) ^ 2 = 0 := by
          linear_combination (dd 0 + dd 1 + (a + d)) * htr - 4 * hdt + hdiscC
        exact sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
      have hdiag : Matrix.diagonal dd = (dd 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [heq]
      have hBeq : Bm = (dd 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        have : Bm = P⁻¹ * (P * Bm * P⁻¹) * P := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mul,
            Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPdet, Matrix.mul_one]
        rw [this, hPD, hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.nonsing_inv_mul _ hPdet]
      have e01 := congrFun (congrFun hBeq 0) 1
      have e10 := congrFun (congrFun hBeq 1) 0
      have e00 := congrFun (congrFun hBeq 0) 0
      have e11 := congrFun (congrFun hBeq 1) 1
      simp [hBm] at e01 e10 e00 e11
      apply hns
      refine ⟨e01, e10, ?_⟩
      have : (a : ℂ) = d := by rw [e00, e11]
      exact_mod_cast this
  classical
  set B := Finset.Icc (-(H : ℤ)) (H : ℤ) with hBdef
  have toFin : ∀ (Q : ℤ × ℤ × ℤ × ℤ → Prop) [DecidablePred Q] (R : Matrix (Fin 2) (Fin 2) ℤ → Prop),
      (∀ A, R A ↔ Q (A 0 0, A 0 1, A 1 0, A 1 1)) →
      Nat.card {A : Matrix (Fin 2) (Fin 2) ℤ // InBox H A ∧ R A} = ((B ×ˢ B ×ˢ B ×ˢ B).filter Q).card := by
    intro Q _ R hR
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    exact
      { toFun := fun A => ⟨(A.1 0 0, A.1 0 1, A.1 1 0, A.1 1 1), by
          obtain ⟨A, hb, hc⟩ := A
          rw [hR] at hc
          have h00 := hb 0 0; have h01 := hb 0 1; have h10 := hb 1 0; have h11 := hb 1 1
          rw [abs_le] at h00 h01 h10 h11
          simp only [hBdef, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hc⟩⟩
        invFun := fun x => ⟨!![x.1.1, x.1.2.1; x.1.2.2.1, x.1.2.2.2], by
          obtain ⟨⟨a, b, c, d⟩, hx⟩ := x
          simp only [hBdef, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
          refine ⟨?_, ?_⟩
          · intro i j
            rw [abs_le]
            fin_cases i <;> fin_cases j <;> simp <;> omega
          · rw [hR]; simpa using hx.2⟩
        left_inv := fun A => by
          apply Subtype.ext
          simp only
          exact (Matrix.eta_fin_two A.1).symm
        right_inv := fun x => by
          apply Subtype.ext
          simp }
  have hcp : ∀ (α : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.charpoly = (Polynomial.X - Polynomial.C α) ^ 2 ↔
      (A 0 0 + A 1 1 = 2 * α ∧ A 0 0 * A 1 1 - A 0 1 * A 1 0 = α ^ 2) := by
    intro α A
    have e : (Polynomial.X - Polynomial.C α) ^ 2 = Polynomial.X ^ 2 - Polynomial.C (2 * α) * Polynomial.X + Polynomial.C (α ^ 2) := by
      simp only [map_mul, map_pow, map_ofNat]; ring
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, e]
    constructor
    · intro hA
      have h1 := congrArg (fun p => Polynomial.coeff p 1) hA
      have h0 := congrArg (fun p => Polynomial.coeff p 0) hA
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h1 h0
      norm_num at h1 h0
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h0⟩
      rw [h1, h0]
  have hR : RSL 2 H = ((B ×ˢ B ×ˢ B ×ˢ B).filter (fun x : ℤ × ℤ × ℤ × ℤ =>
      x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = 1 ∧ ((x.1 - x.2.2.2) ^ 2 + 4 * x.2.1 * x.2.2.1 = 0 ∧
        ¬ (x.2.1 = 0 ∧ x.2.2.1 = 0 ∧ x.1 = x.2.2.2)))).card := by
    unfold RSL
    apply toFin _ (fun A => A.det = 1 ∧ ¬ IsDiagonalizableC A)
    intro A
    rw [Matrix.det_fin_two, diag_iff]
  have hC1 : C2 H 1 = ((B ×ˢ B ×ˢ B ×ˢ B).filter (fun x : ℤ × ℤ × ℤ × ℤ =>
      x.1 + x.2.2.2 = 2 * 1 ∧ x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = 1 ^ 2)).card := by
    unfold C2
    apply toFin _ (fun A => A.charpoly = (Polynomial.X - Polynomial.C 1) ^ 2)
    intro A; exact hcp 1 A
  have hC2 : C2 H (-1) = ((B ×ˢ B ×ˢ B ×ˢ B).filter (fun x : ℤ × ℤ × ℤ × ℤ =>
      x.1 + x.2.2.2 = 2 * (-1) ∧ x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = (-1) ^ 2)).card := by
    unfold C2
    apply toFin _ (fun A => A.charpoly = (Polynomial.X - Polynomial.C (-1)) ^ 2)
    intro A; exact hcp (-1) A
  rw [hR, hC1, hC2, ← Finset.card_union_of_disjoint]
  · have hE : (({(1, 0, 0, 1), (-1, 0, 0, -1)} : Finset (ℤ × ℤ × ℤ × ℤ))).card = 2 := by decide
    set Fr := (B ×ˢ B ×ˢ B ×ˢ B).filter (fun x : ℤ × ℤ × ℤ × ℤ =>
      x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = 1 ∧ ((x.1 - x.2.2.2) ^ 2 + 4 * x.2.1 * x.2.2.1 = 0 ∧
        ¬ (x.2.1 = 0 ∧ x.2.2.1 = 0 ∧ x.1 = x.2.2.2))) with hFr
    set E : Finset (ℤ × ℤ × ℤ × ℤ) := {(1, 0, 0, 1), (-1, 0, 0, -1)} with hEdef
    have hdj : Disjoint Fr E := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b, c, d⟩ h1 h2
      simp only [hFr, hEdef, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      rcases h2 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> exact h1.2.2.2 ⟨rfl, rfl, rfl⟩
    rw [show Fr.card + 2 = (Fr ∪ E).card by rw [Finset.card_union_of_disjoint hdj, hE]]
    · congr 1
      ext ⟨a, b, c, d⟩
      simp only [hFr, hEdef, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, hBdef,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      have key : (a - d) ^ 2 + 4 * b * c = (a + d) ^ 2 - 4 * (a * d - b * c) := by ring
      constructor
      · rintro (⟨hbox, hdet, hdisc, hns⟩ | h)
        · have h4 : (a + d - 2) * (a + d + 2) = 0 := by
            have : (a + d) ^ 2 = 4 := by rw [key, hdet] at hdisc; linarith
            linear_combination this
          rcases mul_eq_zero.mp h4 with h | h
          · left; exact ⟨hbox, by linarith, by linarith⟩
          · right; exact ⟨hbox, by linarith, by linarith⟩
        · rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
          · left; refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩, by norm_num, by norm_num⟩
          · right; refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩, by norm_num, by norm_num⟩
      · rintro (⟨hbox, htr, hdet⟩ | ⟨hbox, htr, hdet⟩)
        · by_cases hs : b = 0 ∧ c = 0 ∧ a = d
          · right; left
            obtain ⟨rfl, rfl, rfl⟩ := hs
            refine ⟨by omega, rfl, rfl, by omega⟩
          · left
            refine ⟨hbox, by linarith, ?_, hs⟩
            rw [key, htr, hdet]; norm_num
        · by_cases hs : b = 0 ∧ c = 0 ∧ a = d
          · right; right
            obtain ⟨rfl, rfl, rfl⟩ := hs
            refine ⟨by omega, rfl, rfl, by omega⟩
          · left
            refine ⟨hbox, by linarith, ?_, hs⟩
            rw [key, htr, hdet]; norm_num
  · rw [Finset.disjoint_left]
    rintro ⟨a, b, c, d⟩ h1 h2
    simp only [Finset.mem_filter] at h1 h2
    linarith [h1.2.1, h2.2.1]


