-- Prove2me | solution 1 for star_real_smul_opX_add
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:15:00.779154+00:00
-- url     : https://prove2.me/submissions/403fbff3-77ac-454d-8771-044a60096120

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex

theorem hz_inner_shiftAdj (x y : L2N) : ⟪shiftAdj x, y⟫_ℂ = ⟪x, shift y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum : Summable fun n => ⟪(x : ℕ → ℂ) n, (shift y : ℕ → ℂ) n⟫_ℂ := lp.summable_inner x (shift y)
  rw [hsum.tsum_eq_zero_add]
  have h0 : (shift y : ℕ → ℂ) 0 = 0 := rfl
  have hs : ∀ n : ℕ, (shift y : ℕ → ℂ) (n + 1) = y n := fun n => rfl
  rw [h0, inner_zero_right, zero_add]
  simp only [hs, shiftAdj_apply]

theorem hz_adjoint_shift : ContinuousLinearMap.adjoint shift = shiftAdj :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 hz_inner_shiftAdj).symm

theorem hz_star_shift : star shift = shiftAdj := by
  rw [ContinuousLinearMap.star_eq_adjoint]; exact hz_adjoint_shift

theorem hz_star_shiftAdj : star shiftAdj = shift := by
  rw [← hz_star_shift, star_star]

theorem hz_star_opX (k : ℝ) : star (opX k) = -opX k := by
  unfold opX
  rw [star_smul, star_add, hz_star_shift, hz_star_shiftAdj, add_comm shiftAdj shift, ← neg_smul]
  congr 1
  apply Complex.ext <;> simp <;> ring

theorem hz_star_opY (k : ℝ) : star (opY k) = -opY k := by
  unfold opY
  rw [star_smul, star_sub, hz_star_shift, hz_star_shiftAdj,
    show shift - shiftAdj = -(shiftAdj - shift) by abel, smul_neg]
  congr 2
  apply Complex.ext <;> simp

theorem solution (k a b : ℝ) :
    star ((a : ℂ) • opX k + (b : ℂ) • opY k) = -((a : ℂ) • opX k + (b : ℂ) • opY k) := by
  simp only [star_add, star_smul, hz_star_opX, hz_star_opY, Complex.star_def, Complex.conj_ofReal, smul_neg, neg_add]
