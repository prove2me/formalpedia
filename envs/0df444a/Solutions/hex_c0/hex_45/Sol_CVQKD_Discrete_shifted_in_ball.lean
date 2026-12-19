-- Prove2me | solution 1 for CVQKD.Discrete.shifted_in_ball
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:07.479981+00:00
-- url     : https://prove2.me/submissions/9ef06bf4-12dc-47d7-b362-a87794b8ac3d

import Definitions.hex_06.hex_15.Def_CVQKD_Discrete_Protocol_TiltGeometry
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian

noncomputable section

section
/-! The two-bank affine score tilt preserves the full matrix ball. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder ComplexConjugate
namespace CVQKD.Discrete

private theorem bank_inverse {u p : ℝ} (hu : u^2*p=1) :
    bank u * bank p * bank u = 1 := by
  unfold bank
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    have h : u * p * u = 1 := by rw [← hu]; ring
    exact_mod_cast h
  · simp

private theorem scale_tilt {p q u v : ℝ} (hu : u^2*p=1) (hv : v^2*q=1)
    (w : ℂ) (X Y : M2) :
    scaling u v * tilted p q w X Y * (scaling u v)ᴴ =
      mixed (shifted u v w X) (shifted u v w Y) := by
  simp only [scaling,tilted,mixed,shifted,fromBlocks_conjTranspose,conjTranspose_zero,
    fromBlocks_multiply,bank_star,zero_mul,mul_zero,zero_add,add_zero,neg_zero,conjTranspose_mul,mul_neg,neg_mul]
  rw [bank_inverse hu, bank_inverse hv]
  simp only [Matrix.mul_assoc]

private theorem mixed_positive_iff (X : M2) : (mixed X X).PosDef ↔ (1-X*Xᴴ).PosDef := by
  let _ : Invertible (1 : M2) := invertibleOne
  have h : (mixed X X).PosSemidef ↔ (1-X*Xᴴ).PosSemidef := by
    simpa [mixed] using
      (Matrix.PosDef.fromBlocks₂₂ (1 : M2) (-X) (Matrix.PosDef.one (n := Fin 2) (R := ℂ)))
  have he : (mixed X X).det = (1-X*Xᴴ).det := by
    rw [mixed,det_fromBlocks_one₂₂,neg_mul_neg]
  constructor
  · intro hm
    exact (h.mp hm.posSemidef).posDef_iff_det_ne_zero.mpr (he ▸ hm.det_pos.ne')
  · intro hm
    exact (h.mpr hm.posSemidef).posDef_iff_det_ne_zero.mpr (he.symm ▸ hm.det_pos.ne')

/-- Factor the score into the square with coefficient (conj a,-1) and the residual
h - |a|². This also covers a singular score. -/
private theorem score_positive {a : ℂ} {h : ℝ} (hh : ‖a‖^2 ≤ h) :
    (fromBlocks (corner h) (-(corner (conj a))) (-(corner a)) (corner 1)).PosSemidef := by
  let V : M4 := fromBlocks (-(corner (conj a))) 0 (corner 1) 0
  let U : M4 := fromBlocks (corner 1) 0 0 0
  have he := (posSemidef_self_mul_conjTranspose V).add
    ((posSemidef_self_mul_conjTranspose U).smul (sub_nonneg.mpr hh))
  simp only [V,U,fromBlocks_conjTranspose,conjTranspose_neg,conjTranspose_zero,corner_star,
    map_one,starRingEnd_self_apply,fromBlocks_multiply,mul_zero,zero_mul,add_zero,
    neg_mul,mul_neg,neg_neg,corner_mul,one_mul,mul_one,fromBlocks_smul,
    smul_zero,fromBlocks_add,corner_smul,corner_add] at he
  have hc : conj a * a + ((h-‖a‖^2:ℝ):ℂ) = h := by
    rw [mul_comm,Complex.mul_conj,Complex.sq_norm,Complex.ofReal_sub]
    ring
  simpa only [hc] using he

private theorem tilted_positive {a : ℂ} {h s : ℝ} (hh : ‖a‖^2 ≤ h) (hs : 0 ≤ s)
    (X : M2) (hX : (1-X*Xᴴ).PosDef) :
    (tilted (1+s*h) (1+s) (s*conj a) X X).PosDef := by
  have he := ((mixed_positive_iff X).mpr hX).add_posSemidef ((score_positive hh).smul hs)
  simpa only [mixed,tilted,fromBlocks_smul,fromBlocks_add,smul_neg,corner_smul,mul_one,
    ← Complex.ofReal_mul,corner_bank,conjTranspose_add,corner_star,map_mul,Complex.conj_ofReal,
    starRingEnd_self_apply,neg_add] using he
end CVQKD.Discrete
end

/-! The two-bank affine score tilt preserves the full matrix ball. -/
set_option autoImplicit false
open Matrix
open scoped ComplexOrder ComplexConjugate
open CVQKD
open CVQKD.Discrete

theorem solution {a : ℂ} {h s u v : ℝ}
    (hh : ‖a‖^2 ≤ h) (hs : 0 ≤ s) (hu : u^2*(1+s*h)=1) (hv : v^2*(1+s)=1)
    (X : M2) (hX : (1-X*Xᴴ).PosDef) :
    (1 - shifted u v (s*conj a) X * (shifted u v (s*conj a) X)ᴴ).PosDef := by
  have hu0 : u ≠ 0 := by intro hz; simp [hz] at hu
  have hv0 : v ≠ 0 := by intro hz; simp [hz] at hv
  have he : IsUnit (scaling u v) := by
    rw [Matrix.isUnit_iff_isUnit_det,scale_det,isUnit_iff_ne_zero]
    exact_mod_cast mul_ne_zero hu0 hv0
  have hpos := (Matrix.IsUnit.posDef_star_right_conjugate_iff he).mpr
    (tilted_positive hh hs X hX)
  rw [star_eq_conjTranspose,scale_tilt hu hv] at hpos
  exact (mixed_positive_iff _).mp hpos
