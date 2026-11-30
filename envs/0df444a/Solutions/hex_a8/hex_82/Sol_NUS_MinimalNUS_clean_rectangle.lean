-- Prove2me | solution 1 for NUS.MinimalNUS.clean_rectangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:31:40.701937+00:00
-- url     : https://prove2.me/submissions/56995c6e-7e62-45e1-84d4-03efe22dfdc4

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Theorems.hex_3f.hex_2a.Thm_NUS_abs_det_le_prod_euclidean_row_norm
import Theorems.hex_91.hex_b9.Thm_NUS_exists_indep_family_of_finrank
import Theorems.hex_0b.hex_de.Thm_NUS_exists_coordinate_minor
import Theorems.hex_1d.hex_d7.Thm_NUS_MinimalNUS_rho_apply_eq_zero
import Theorems.hex_16.hex_c2.Thm_NUS_MinimalNUS_sum_rho_rectangle_side_eq_zero
import Theorems.hex_25.hex_da.Thm_NUS_MinimalNUS_sum_sq_rho_rectangle_le_four
import Theorems.hex_4f.hex_cc.Thm_NUS_MinimalNUS_sum_subtype_mul_eq_dot
import Theorems.hex_17.hex_1a.Thm_NUS_MinimalNUS_three_le_of_invariant
import Theorems.hex_47.hex_31.Thm_NUS_MinimalNUS_exists_minimal_rectangle
import Theorems.hex_b6.hex_86.Thm_NUS_MinimalNUS_finrank_rectRows_ge
import Theorems.hex_43.hex_f0.Thm_NUS_MinimalNUS_rho_cast_dot_a


set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}
namespace NUS.MinimalNUS
theorem _root_.solution [Fact p.Prime] (S : MinimalNUS p n) (P : S.Pairing)
    (X Y : Finset (Fin n)) (hX : X.Nonempty) (hY : Y.Nonempty) (hXY : Disjoint X Y)
    (hinv : ∀ t ∈ rectangle X Y, P.μ t ∈ rectangle X Y) :
    p ≤ 2 ^ (X.card + Y.card - 2) := by
  classical
  obtain ⟨X', Y', hXsub, hYsub, hX', hY', hinv', hmin⟩ :=
    exists_minimal_rectangle S P hX hY hinv
  have hXY' : Disjoint X' Y' := hXY.mono hXsub hYsub
  let U := X' ∪ Y'
  let d := U.card - 2
  have hUcard : U.card = X'.card + Y'.card := by
    simpa [U] using Finset.card_union_of_disjoint hXY'
  have hthree : 3 ≤ U.card := by
    rw [hUcard]
    exact three_le_of_invariant S P hX' hY' hinv'
  let rowQ : ↑(rectangle X' Y') → (↑U → ℚ) := fun t k =>
    ((S.rho P t.1 k.1 : ℤ) : ℚ)
  have hrank := finrank_rectRows_ge S P hX' hY' hinv' hmin
  change d ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range rowQ)) at hrank
  obtain ⟨r, hr⟩ := exists_indep_family_of_finrank rowQ d hrank
  obtain ⟨c, hc⟩ := exists_coordinate_minor (fun i => rowQ (r i)) hr
  let B : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => S.rho P (r i).1 (c j).1
  have hBne : B.det ≠ 0 := by
    intro hzero
    have hcast : (B.map (fun z : ℤ => (z : ℚ))).det = 0 := by
      rw [← Int.cast_det, hzero]
      norm_num
    apply hc
    change (B.map (fun z : ℤ => (z : ℚ))).det = 0
    exact hcast
  have hpdiv : (p : ℤ) ∣ B.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    let R : Matrix (Fin d) ↑U (ZMod p) := Matrix.of fun i k =>
      ((S.rho P (r i).1 k.1 : ℤ) : ZMod p)
    let K : Matrix ↑U (Fin 3) (ZMod p) := Matrix.of fun k q =>
      if q = 0 then if k.1 ∈ X' then 1 else 0
      else if q = 1 then if k.1 ∈ Y' then 1 else 0
      else S.a k.1
    obtain ⟨ix, hix⟩ := hX'
    obtain ⟨iy, hiy⟩ := hY'
    have hixY : ix ∉ Y' := fun h => Finset.disjoint_left.mp hXY' hix h
    have hiyX : iy ∉ X' := fun h => Finset.disjoint_left.mp hXY' h hiy
    have hextra : ∃ z, (z ∈ X' ∧ z ≠ ix) ∨ (z ∈ Y' ∧ z ≠ iy) := by
      by_contra h
      push Not at h
      have hxle : X'.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        exact (h a).1 ha |>.trans ((h b).1 hb).symm
      have hyle : Y'.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        exact (h a).2 ha |>.trans ((h b).2 hb).symm
      rw [hUcard] at hthree
      omega
    obtain ⟨z, hz⟩ := hextra
    have hKli : LinearIndependent (ZMod p) (fun q => K.col q) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have ex := congrFun hg ⟨ix, Finset.mem_union_left Y' hix⟩
      have ey := congrFun hg ⟨iy, Finset.mem_union_right X' hiy⟩
      simp [K, hix, hixY, hiy, hiyX, Fin.sum_univ_succ] at ex ey
      have eg : g 2 = 0 := by
        rcases hz with ⟨hz, hzne⟩ | ⟨hz, hzne⟩
        · have ez := congrFun hg ⟨z, Finset.mem_union_left Y' hz⟩
          have hznot : z ∉ Y' := fun h => Finset.disjoint_left.mp hXY' hz h
          simp [K, hz, hznot, Fin.sum_univ_succ] at ez
          have hm : g 2 * (S.a z - S.a ix) = 0 := by
            linear_combination ez - ex
          rcases mul_eq_zero.mp hm with h0 | h0
          · exact h0
          · exact absurd (sub_eq_zero.mp h0) (fun e => hzne (S.a.injective e))
        · have ez := congrFun hg ⟨z, Finset.mem_union_right X' hz⟩
          have hznot : z ∉ X' := fun h => Finset.disjoint_left.mp hXY' h hz
          simp [K, hz, hznot, Fin.sum_univ_succ] at ez
          have hm : g 2 * (S.a z - S.a iy) = 0 := by
            linear_combination ez - ey
          rcases mul_eq_zero.mp hm with h0 | h0
          · exact h0
          · exact absurd (sub_eq_zero.mp h0) (fun e => hzne (S.a.injective e))
      have e0 : g 0 = 0 := by simpa [eg] using ex
      have e1 : g 1 = 0 := by simpa [eg] using ey
      intro q
      fin_cases q <;> assumption
    have hKrank : K.rank = 3 := by
      have h := hKli.rank_matrix
      simpa using h
    have hRK : R * K = 0 := by
      ext i q
      rw [Matrix.mul_apply]
      have hsupp : ∀ k, k ∉ U → S.rho P (r i).1 k = 0 := by
        intro k hk
        obtain ⟨a, ha, b, hb, ht⟩ := (r i).2
        obtain ⟨a', ha', b', hb', hEq⟩ := hinv' s(a, b) ⟨a, ha, b, hb, rfl⟩
        rw [ht]
        apply rho_apply_eq_zero S P hEq
        · intro e; subst k; exact hk (Finset.mem_union_left _ ha)
        · intro e; subst k; exact hk (Finset.mem_union_right _ hb)
        · intro e; subst k; exact hk (Finset.mem_union_left _ ha')
        · intro e; subst k; exact hk (Finset.mem_union_right _ hb')
      fin_cases q
      · have hs := (sum_rho_rectangle_side_eq_zero S P hXY' hinv' (r i)).1
        change ∑ k : ↑U, ((S.rho P (r i).1 k.1 : ℤ) : ZMod p) *
          (if k.1 ∈ X' then 1 else 0) = 0
        rw [show (∑ k : ↑U, ((S.rho P (r i).1 k.1 : ℤ) : ZMod p) *
            (if k.1 ∈ X' then 1 else 0)) =
            (∑ k : Fin n, ((S.rho P (r i).1 k : ℤ) : ZMod p) *
              (if k ∈ X' then 1 else 0)) by
              simpa [mul_comm, dotProduct] using sum_subtype_mul_eq_dot (R := ZMod p) hsupp
                (fun k => if k ∈ X' then 1 else 0)]
        rw [← Finset.sum_subset (Finset.subset_univ X')]
        · simpa using congrArg (fun z : ℤ => (z : ZMod p)) hs
        · intro k _ hk
          simp [hk]
      · have hs := (sum_rho_rectangle_side_eq_zero S P hXY' hinv' (r i)).2
        change ∑ k : ↑U, ((S.rho P (r i).1 k.1 : ℤ) : ZMod p) *
          (if k.1 ∈ Y' then 1 else 0) = 0
        rw [show (∑ k : ↑U, ((S.rho P (r i).1 k.1 : ℤ) : ZMod p) *
            (if k.1 ∈ Y' then 1 else 0)) =
            (∑ k : Fin n, ((S.rho P (r i).1 k : ℤ) : ZMod p) *
              (if k ∈ Y' then 1 else 0)) by
              simpa [mul_comm, dotProduct] using sum_subtype_mul_eq_dot (R := ZMod p) hsupp
                (fun k => if k ∈ Y' then 1 else 0)]
        rw [← Finset.sum_subset (Finset.subset_univ Y')]
        · simpa using congrArg (fun z : ℤ => (z : ZMod p)) hs
        · intro k _ hk
          simp [hk]
      ·
        have hdot := S.rho_cast_dot_a P (r i).1
        rw [← sum_subtype_mul_eq_dot hsupp (fun k => S.a k)] at hdot
        simpa [R, K, mul_comm] using hdot
    have hranksum := Matrix.rank_add_rank_le_card_of_mul_eq_zero hRK
    rw [hKrank] at hranksum
    have hRrank : R.rank ≤ d - 1 := by
      have hdU : d = U.card - 2 := rfl
      rw [Fintype.card_coe] at hranksum
      omega
    by_contra hdet
    let BM : Matrix (Fin d) (Fin d) (ZMod p) := B.map (fun z : ℤ => (z : ZMod p))
    have hdetM : BM.det ≠ 0 := by
      rw [← Int.cast_det]
      exact hdet
    have hsmallLI : LinearIndependent (ZMod p)
        (fun i => BM.row i) :=
      Matrix.linearIndependent_rows_of_det_ne_zero hdetM
    have hfullLI : LinearIndependent (ZMod p) (fun i => R.row i) := by
      rw [Fintype.linearIndependent_iff] at hsmallLI ⊢
      intro g hg
      apply hsmallLI g
      funext j
      have e := congrFun hg (c j)
      simpa [R, BM, B] using e
    have hfullrank : R.rank = d := by
      have h := hfullLI.rank_matrix
      simpa using h
    omega
  have hBbound : B.det.natAbs ≤ 2 ^ d := by
    let BR : Matrix (Fin d) (Fin d) ℝ := B.map (fun z : ℤ => (z : ℝ))
    have hrow : ∀ i, ‖(WithLp.toLp 2 (BR i) : EuclideanSpace ℝ (Fin d))‖ ≤ 2 := by
      intro i
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      constructor
      · norm_num
      have hsel : ∑ j : Fin d, (((S.rho P (r i).1 (c j).1 : ℤ) : ℝ) ^ 2) ≤
          ∑ k : Fin n, (((S.rho P (r i).1 k : ℤ) : ℝ) ^ 2) := by
        let emb : Fin d ↪ Fin n := c.trans ⟨Subtype.val, Subtype.val_injective⟩
        rw [show (∑ j : Fin d, (((S.rho P (r i).1 (c j).1 : ℤ) : ℝ) ^ 2)) =
            ∑ k ∈ Finset.univ.map emb,
              (((S.rho P (r i).1 k : ℤ) : ℝ) ^ 2) by
              rw [Finset.sum_map]
              rfl]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun k _ _ => sq_nonneg _)
      have hfour := sum_sq_rho_rectangle_le_four S P hXY' hinv' (r i)
      simp only [Real.norm_eq_abs, sq_abs]
      dsimp only [BR, Matrix.map_apply]
      change (∑ j : Fin d, (((B i j : ℤ) : ℝ) ^ 2)) ≤ 2 ^ 2
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
      change @LE.le ℝ Real.instPreorder.toLE
        (∑ j : Fin d, (((S.rho P (r i).1 (c j).1 : ℤ) : ℝ) ^ 2)) 4
      exact hsel.trans hfour
    have hhad := abs_det_le_prod_euclidean_row_norm BR
    have hprod : ∏ i, ‖(WithLp.toLp 2 (BR i) : EuclideanSpace ℝ (Fin d))‖ ≤
        (2 : ℝ) ^ d := by
      calc
        ∏ i, ‖(WithLp.toLp 2 (BR i) : EuclideanSpace ℝ (Fin d))‖ ≤ ∏ _ : Fin d, (2 : ℝ) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hrow i)
        _ = (2 : ℝ) ^ d := by simp
    have hreal : |(B.det : ℝ)| ≤ (2 : ℝ) ^ d := by
      rw [Int.cast_det]
      exact hhad.trans hprod
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
    exact_mod_cast hreal
  have hpB : p ≤ B.det.natAbs := by
    obtain ⟨q, hq⟩ := hpdiv
    have hq0 : q ≠ 0 := by
      intro h
      rw [h, mul_zero] at hq
      exact hBne hq
    rw [hq, Int.natAbs_mul]
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    have hq1 : 1 ≤ q.natAbs := (Int.natAbs_pos.mpr hq0).nat_succ_le
    simpa using Nat.mul_le_mul_left p hq1
  calc
    p ≤ B.det.natAbs := hpB
    _ ≤ 2 ^ d := hBbound
    _ ≤ 2 ^ (X.card + Y.card - 2) := by
      apply Nat.pow_le_pow_right (by omega)
      dsimp [d, U]
      have hx := Finset.card_le_card hXsub
      have hy := Finset.card_le_card hYsub
      rw [Finset.card_union_of_disjoint hXY']
      omega
end NUS.MinimalNUS
