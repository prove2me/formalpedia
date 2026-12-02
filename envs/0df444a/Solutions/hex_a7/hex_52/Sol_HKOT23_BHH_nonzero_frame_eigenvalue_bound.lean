-- Prove2me | solution 1 for HKOT23.BHH.nonzero_frame_eigenvalue_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:53.975064+00:00
-- url     : https://prove2.me/submissions/2a2713fb-15a6-45c0-abc5-c9e2de75510f

import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (B : Matrix I J ℂ)
    (v : EuclideanSpace ℂ I) (hv : ‖v‖=1) (lam eps : ℝ) (hlam : lam ≠ 0)
    (heigen : (B*B.conjTranspose).mulVec v.ofLp=(lam:ℂ) • v.ofLp)
    (hGram : ‖B.conjTranspose*B-1‖ ≤ eps) : |lam-1| ≤ eps := by
  let u := B.conjTranspose.mulVec v.ofLp
  have hlamC : (lam:ℂ) ≠ 0 := by exact_mod_cast hlam
  have hu : u ≠ 0 := by
    intro hz
    have hAv : (B*B.conjTranspose).mulVec v.ofLp=0 := by
      rw [← Matrix.mulVec_mulVec]
      change B.mulVec u=0
      rw [hz,Matrix.mulVec_zero]
    rw [heigen] at hAv
    have hv0 : v.ofLp=0 := (smul_eq_zero.mp hAv).resolve_left hlamC
    have hvzero : v=0 := by ext i; exact congrFun hv0 i
    rw [hvzero,norm_zero] at hv
    norm_num at hv
  have htransfer : (B.conjTranspose*B).mulVec u=(lam:ℂ) • u := by
    calc
      _ = B.conjTranspose.mulVec ((B*B.conjTranspose).mulVec v.ofLp) := by
        dsimp only [u]
        simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
      _ = _ := by rw [heigen,Matrix.mulVec_smul]
  have herror : (B.conjTranspose*B-1).mulVec u=((lam-1:ℝ):ℂ) • u := by
    rw [Matrix.sub_mulVec,htransfer,Matrix.one_mulVec]
    simp only [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
  let w : EuclideanSpace ℂ J := WithLp.toLp 2 u
  have hw : w ≠ 0 := by
    intro hz
    apply hu
    have he := congrArg WithLp.ofLp hz
    exact he
  let T := (Matrix.toEuclideanCLM (n := J) (𝕜 := ℂ)) (B.conjTranspose*B-1)
  have hTw : T w=((lam-1:ℝ):ℂ) • w := by
    ext i
    exact congrFun herror i
  have hb : ‖T w‖ ≤ eps*‖w‖ := by
    exact (T.le_opNorm w).trans (mul_le_mul_of_nonneg_right hGram (norm_nonneg _))
  rw [hTw,norm_smul,Complex.norm_real,Real.norm_eq_abs] at hb
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hw)).mp (by simpa only [mul_comm] using hb)
