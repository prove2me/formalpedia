-- Prove2me | solution 1 for CtxSearchTSR.remark_2_3
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:32:47.317829+00:00
-- url     : https://prove2.me/submissions/1981d726-0d86-4591-98e9-dfffaea04168

import Mathlib
import Definitions.hex_9f.hex_92.Def_CtxSearchTSR_Algorithm2
import Definitions.hex_1c.hex_66.Def_CtxSearchTSR_Potentials
open Matrix

open CtxSearchTSR

namespace CtxSearchTSRPD

theorem sym {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) : Rᵀ = R := by
  have h := hR.1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

theorem mulVec_eq_vecMul {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef)
    (x : Fin d → ℝ) : R *ᵥ x = x ᵥ* R := by
  have h := Matrix.mulVec_transpose R x
  rwa [sym R hR] at h

theorem outer_mulVec {d : ℕ} (u v w : Fin d → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [Matrix.vecMulVec_mulVec]
  simp

theorem cross {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x v : Fin d → ℝ) :
    x ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ (R *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← mulVec_eq_vecMul R hR, dotProduct_comm]

theorem expand {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x v : Fin d → ℝ)
    (t : ℝ) :
    (v + t • x) ⬝ᵥ (R *ᵥ (v + t • x)) =
      v ⬝ᵥ (R *ᵥ v) + 2 * t * (v ⬝ᵥ (R *ᵥ x)) + t ^ 2 * (x ⬝ᵥ (R *ᵥ x)) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    cross R hR x v]
  ring

theorem nonneg_qf {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (y : Fin d → ℝ) :
    0 ≤ y ⬝ᵥ (R *ᵥ y) := by
  have h := hR.posSemidef.dotProduct_mulVec_nonneg y
  simpa using h

theorem a_pos {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) : 0 < x ⬝ᵥ (R *ᵥ x) := by
  have h := hR.dotProduct_mulVec_pos hx
  simpa using h

theorem cs {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) (v : Fin d → ℝ) :
    (v ⬝ᵥ (R *ᵥ x)) ^ 2 ≤ (v ⬝ᵥ (R *ᵥ v)) * (x ⬝ᵥ (R *ᵥ x)) := by
  have ha := a_pos R hR x hx
  have h := nonneg_qf R hR (v + (-(v ⬝ᵥ (R *ᵥ x)) / (x ⬝ᵥ (R *ᵥ x))) • x)
  rw [expand R hR] at h
  have e : v ⬝ᵥ (R *ᵥ v) + 2 * (-(v ⬝ᵥ (R *ᵥ x)) / (x ⬝ᵥ (R *ᵥ x))) * (v ⬝ᵥ (R *ᵥ x)) +
      (-(v ⬝ᵥ (R *ᵥ x)) / (x ⬝ᵥ (R *ᵥ x))) ^ 2 * (x ⬝ᵥ (R *ᵥ x)) =
      v ⬝ᵥ (R *ᵥ v) - (v ⬝ᵥ (R *ᵥ x)) ^ 2 / (x ⬝ᵥ (R *ᵥ x)) := by
    field_simp
    ring
  rw [e] at h
  exact (div_le_iff₀ ha).mp (by linarith)

theorem herm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (c : ℝ)
    (u : Fin d → ℝ) : (A - c • Matrix.vecMulVec u u).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sub, hA.eq]
  congr 1
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

theorem qf {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (u v : Fin d → ℝ) :
    v ⬝ᵥ ((A - c • Matrix.vecMulVec u u) *ᵥ v) = v ⬝ᵥ (A *ᵥ v) - c * (v ⬝ᵥ u) ^ 2 := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, outer_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm u v]
  ring

theorem psd {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) :
    (R - (x ⬝ᵥ (R *ᵥ x))⁻¹ • Matrix.vecMulVec (R *ᵥ x) (R *ᵥ x)).PosSemidef := by
  have ha := a_pos R hR x hx
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (herm R hR.1 _ _)
  intro v
  rw [star_trivial, qf, sub_nonneg, inv_mul_le_iff₀ ha]
  have := cs R hR x hx v
  linarith [mul_comm (v ⬝ᵥ (R *ᵥ v)) (x ⬝ᵥ (R *ᵥ x))]

theorem E4 {d : ℕ} (R V : Matrix (Fin d) (Fin d) ℝ) (a : ℝ) :
    R - (4 * a)⁻¹ • V - (3 / 4 : ℝ) • R = (1 / 4 : ℝ) • (R - a⁻¹ • V) := by
  rw [mul_inv]
  module

theorem E6 {d : ℕ} (R V : Matrix (Fin d) (Fin d) ℝ) (a : ℝ) :
    R - (4 * a)⁻¹ • V = (3 / 4 : ℝ) • R + (1 / 4 : ℝ) • (R - a⁻¹ • V) := by
  rw [mul_inv]
  module

theorem pd_minus {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) :
    (R - (4 * (x ⬝ᵥ (R *ᵥ x)))⁻¹ • Matrix.vecMulVec (R *ᵥ x) (R *ᵥ x)).PosDef := by
  rw [E6]
  exact (hR.smul (by norm_num)).add_posSemidef ((psd R hR x hx).smul (by norm_num))

theorem upd_minus {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) (m : Fin d → ℝ) (e Y : ℝ) (hq : e * Y = -1) :
    (update ⟨m, R⟩ x e Y).R =
      R - (4 * (x ⬝ᵥ (R *ᵥ x)))⁻¹ • Matrix.vecMulVec (R *ᵥ x) (R *ᵥ x) := by
  have ha := a_pos R hR x hx
  show R + (e * Y / (x ⬝ᵥ (R *ᵥ x) * (3 - e * Y))) • Matrix.vecMulVec (R *ᵥ x) (R *ᵥ x) = _
  have hc : (-1 : ℝ) / (x ⬝ᵥ (R *ᵥ x) * (3 - -1)) = -(4 * (x ⬝ᵥ (R *ᵥ x)))⁻¹ := by
    field_simp
    norm_num
  rw [hq, hc, neg_smul, sub_eq_add_neg]

end CtxSearchTSRPD

theorem solution {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) :
    let u := R *ᵥ x
    let a := x ⬝ᵥ (R *ᵥ x)
    (∀ v : Fin d → ℝ, (v ⬝ᵥ u) ^ 2 ≤ (v ⬝ᵥ (R *ᵥ v)) * (x ⬝ᵥ (R *ᵥ x))) ∧
      (R - a⁻¹ • vecMulVec u u).PosSemidef ∧
      (∀ (m : Fin d → ℝ) (e Y : ℝ), ((e = 1 ∧ Y = -1) ∨ (e = -1 ∧ Y = 1)) →
        (update ⟨m, R⟩ x e Y).R = R - (4 * a)⁻¹ • vecMulVec u u) ∧
      (R - (4 * a)⁻¹ • vecMulVec u u - (3 / 4 : ℝ) • R).PosSemidef ∧
      ((3 / 4 : ℝ) • R).PosDef ∧
      (R - (4 * a)⁻¹ • vecMulVec u u).PosDef := by
  intro u a
  open CtxSearchTSRPD in
  refine ⟨fun v => cs R hR x hx v, psd R hR x hx, ?_, ?_, hR.smul (by norm_num),
    pd_minus R hR x hx⟩
  · rintro m e Y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact upd_minus R hR x hx m 1 (-1) (by norm_num)
    · exact upd_minus R hR x hx m (-1) 1 (by norm_num)
  · have h := (psd R hR x hx).smul (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← E4] at h
    exact h
