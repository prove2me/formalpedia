-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LGenK.fieldA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:01:26.451122+00:00
-- url     : https://prove2.me/submissions/0767ba37-a55f-48f5-92ca-241e72de83ff

import Mathlib
import Definitions.hex_b2.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKA
import Theorems.hex_17.hex_41.Thm_PositivityTheory_Rg_Rsw_L_LGenK_cj_apply
import Theorems.hex_1b.hex_92.Thm_PositivityTheory_Rg_Rsw_L_LGenK_det_prod_transvec
import Theorems.hex_c9.hex_fa.Thm_PositivityTheory_Rg_Rsw_L_LGenK_cj_mul
import Theorems.hex_22.hex_09.Thm_PositivityTheory_Rg_Rsw_L_LGenK_cj_sub
import Theorems.hex_6c.hex_33.Thm_PositivityTheory_Rg_Rsw_L_LGenK_cj_one
import Theorems.hex_6f.hex_fa.Thm_PositivityTheory_Rg_Rsw_L_LGenK_cj_cj
import Theorems.hex_fc.hex_0a.Thm_PositivityTheory_Rg_Rsw_L_LGenK_cj_diagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
namespace PositivityTheory.Rg.Rsw.L.LGenK
theorem _root_.solution {K : Type} [Field K] (s : K →+* K) (hs : ∀ x, s (s x) = x) (c d X Y : Matrix n n K)
    (h : c * X + d * Y = 1) (hl : c * cj s d = d * cj s c) :
    ∃ B : Matrix n n K, cj s B = B ∧ (d + c * B).det ≠ 0 := by
  obtain ⟨L, L', D, hD⟩ := Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal c
  set P := (L.map TransvectionStruct.toMatrix).prod with hPdef
  set Q := (L'.map TransvectionStruct.toMatrix).prod with hQdef
  have hP : P.det = 1 := det_prod_transvec L
  have hQ : Q.det = 1 := det_prod_transvec L'
  have hPu : IsUnit P.det := by rw [hP]; exact isUnit_one
  have hQu : IsUnit Q.det := by rw [hQ]; exact isUnit_one
  have hQQ : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQu
  have hQQ' : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul _ hQu
  set R' := cj s Q⁻¹ with hR'
  have hR1 : cj s Q * R' = 1 := by rw [hR', ← cj_mul, hQQ', cj_one]
  have hR2 : R' * cj s Q = 1 := by rw [hR', ← cj_mul, hQQ, cj_one]
  set d' := P * d * R' with hd'
  set H := diagonal D * cj s d' with hH
  have hH' : H = P * (c * cj s d) * cj s P := by
    rw [hH, hd', ← hD, cj_mul, cj_mul, hR', cj_cj s hs]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q, hQQ, Matrix.one_mul]
  have hHh : cj s H = H := by
    rw [hH', cj_mul, cj_mul, cj_mul, cj_cj s hs, cj_cj s hs, ← hl]
    simp only [Matrix.mul_assoc]
  have hHij : ∀ i j, H i j = D i * s (d' j i) := by
    intro i j; rw [hH, Matrix.diagonal_mul]; rfl
  have hHsym : ∀ i j, H i j = s (D j) * d' i j := by
    intro i j
    have := congrFun (congrFun hHh i) j
    rw [cj_apply, hHij j i, map_mul, hs] at this
    exact this.symm
  set e : n → K := fun i => D i * (D i)⁻¹ with he
  have hse : ∀ i, s (e i) = e i := by
    intro i; by_cases h0 : D i = 0
    · simp [he, h0]
    · simp [he, h0, mul_inv_cancel₀]
  set E : Matrix n n K := diagonal e with hE
  set Dp : Matrix n n K := diagonal fun i => (D i)⁻¹ with hDp
  obtain ⟨b', hb'⟩ : ∃ b', b' = Dp * (E - E * H * E) * cj s Dp := ⟨_, rfl⟩
  have hcE : cj s E = E := by rw [hE, cj_diagonal]; congr 1; funext i; exact hse i
  have hb'h : cj s b' = b' := by
    rw [hb', cj_mul, cj_mul, cj_sub, cj_mul, cj_mul, cj_cj s hs, hcE, hHh]
    simp only [Matrix.mul_assoc]
  refine ⟨Q * b' * cj s Q, ?_, ?_⟩
  · rw [cj_mul, cj_mul, cj_cj s hs, hb'h, Matrix.mul_assoc]
  have hM : P * (d + c * (Q * b' * cj s Q)) * R' = d' + diagonal D * b' := by
    rw [Matrix.mul_add, Matrix.add_mul, hd', ← hD]
    congr 1
    simp only [Matrix.mul_assoc, hR1, Matrix.mul_one]

  have hcol : ∀ i j, D j ≠ 0 → (d' + diagonal D * b') i j = if i = j then (s (D j))⁻¹ else 0 := by
    intro i j hj
    have hsj : s (D j) ≠ 0 := fun h0 => hj (by rw [← hs (D j), h0, map_zero])
    have hb'ij : b' i j = (D i)⁻¹ * ((if i = j then e i else 0) - e i * H i j * e j) * s ((D j)⁻¹) := by
      rw [hb', cj_diagonal, Matrix.mul_diagonal, hDp, Matrix.diagonal_mul, Matrix.sub_apply, hE,
        Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply]
    rw [Matrix.add_apply, Matrix.diagonal_mul, hb'ij, map_inv₀]
    have hej : e j = 1 := by simp [he, hj]
    rw [hej, mul_one]
    by_cases hi : D i = 0
    · have hd0 : d' i j = 0 := by
        have := hHsym i j
        rw [hHij, hi, zero_mul] at this
        exact (mul_eq_zero.1 this.symm).resolve_left hsj
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [hi, hd0, hij]
    · have hei : e i = 1 := by simp [he, hi]
      rw [hei, hHsym]
      split_ifs with hij
      · subst hij; field_simp; ring
      · field_simp; ring
  intro hdet
  have hM0 : (d' + diagonal D * b').det = 0 := by
    rw [← hM, det_mul, det_mul, hdet]; simp
  obtain ⟨p, hp0, hp⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hM0
  apply hp0
  have h1 : ∀ j, D j ≠ 0 → p j = 0 := by
    intro j hj
    have := congrFun hp j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
    rw [Finset.sum_congr rfl fun i _ => by rw [hcol i j hj]] at this
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    have hsj : s (D j) ≠ 0 := fun h0 => hj (by rw [← hs (D j), h0, map_zero])
    exact (mul_eq_zero.1 this).resolve_right (inv_ne_zero hsj)
  have hpD : p ᵥ* diagonal D = 0 := by
    funext j; rw [Matrix.vecMul_diagonal]
    by_cases hj : D j = 0
    · simp [hj]
    · simp [h1 j hj]
  have hpd' : p ᵥ* d' = 0 := by
    have := hp
    rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul p (diagonal D) b', hpD, Matrix.zero_vecMul, add_zero] at this
    exact this
  set q := p ᵥ* P with hq
  have hqc : q ᵥ* c = 0 := by
    have e1 : q ᵥ* c ᵥ* Q = 0 := by
      rw [hq, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hD]; exact hpD
    calc q ᵥ* c = q ᵥ* c ᵥ* (Q * Q⁻¹) := by rw [hQQ, Matrix.vecMul_one]
      _ = 0 := by rw [← Matrix.vecMul_vecMul, e1, Matrix.zero_vecMul]
  have hqd : q ᵥ* d = 0 := by
    have e1 : q ᵥ* d ᵥ* R' = 0 := by
      rw [hq, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc]; exact hpd'
    calc q ᵥ* d = q ᵥ* d ᵥ* (R' * cj s Q) := by rw [hR2, Matrix.vecMul_one]
      _ = 0 := by rw [← Matrix.vecMul_vecMul, e1, Matrix.zero_vecMul]
  have hq0 : q = 0 := by
    calc q = q ᵥ* (c * X + d * Y) := by rw [h, Matrix.vecMul_one]
      _ = 0 := by rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hqc, hqd]; simp
  calc p = p ᵥ* (P * P⁻¹) := by rw [Matrix.mul_nonsing_inv _ hPu, Matrix.vecMul_one]
    _ = 0 := by rw [← Matrix.vecMul_vecMul, ← hq, hq0, Matrix.zero_vecMul]
end PositivityTheory.Rg.Rsw.L.LGenK
