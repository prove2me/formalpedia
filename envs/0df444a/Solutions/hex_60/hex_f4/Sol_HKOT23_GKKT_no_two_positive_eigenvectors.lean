-- Prove2me | solution 1 for HKOT23.GKKT.no_two_positive_eigenvectors
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:55.849191+00:00
-- url     : https://prove2.me/submissions/49162edf-d99a-43c6-bf72-32a4b3785652

import Mathlib
set_option autoImplicit false
open scoped ComplexOrder
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →L[ℂ] E) (u v w : E)
    (hv : ‖v‖=1) (hw : ‖w‖=1) (hvw : inner ℂ v w=0)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hTv : T v=(a:ℂ) • v) (hTw : T w=(b:ℂ) • w)
    (hq : ∀ z : E, inner ℂ u z=0 → (inner ℂ z (T z)).re ≤ 0) : False := by
  have hselfv : inner ℂ v v=1 := by rw [inner_self_eq_norm_sq_to_K,hv]; norm_num
  have hselfw : inner ℂ w w=1 := by rw [inner_self_eq_norm_sq_to_K,hw]; norm_num
  have hwv : inner ℂ w v=0 := by rw [← inner_conj_symm w v,hvw,map_zero]
  have hqv : (inner ℂ v (T v)).re=a := by rw [hTv,inner_smul_right,hselfv,mul_one,Complex.ofReal_re]
  have hqw : (inner ℂ w (T w)).re=b := by rw [hTw,inner_smul_right,hselfw,mul_one,Complex.ofReal_re]
  have hc : inner ℂ u v ≠ 0 := by
    intro h
    have hh := hq v h
    rw [hqv] at hh
    linarith
  let c := inner ℂ u v
  let e := inner ℂ u w
  let z := e • v-c • w
  have huz : inner ℂ u z=0 := by
    simp only [z,inner_sub_right,inner_smul_right,c,e]
    ring
  have heval : inner ℂ z (T z)=
      (a:ℂ)*(Complex.normSq e:ℂ)+(b:ℂ)*(Complex.normSq c:ℂ) := by
    simp only [z,map_sub,map_smul,hTv,hTw,inner_sub_left,inner_sub_right,
      inner_smul_left,inner_smul_right,hselfv,hselfw,hvw,hwv,mul_zero,zero_mul,
      mul_one,sub_zero,zero_sub]
    simp only [Complex.normSq_eq_conj_mul_self,← Complex.star_def]
    ring
  have hevalR : (inner ℂ z (T z)).re=a*Complex.normSq e+b*Complex.normSq c := by
    rw [heval]
    simp
  have hn : 0 < Complex.normSq c := Complex.normSq_pos.mpr hc
  have hh := hq z huz
  rw [hevalR] at hh
  nlinarith [mul_nonneg ha.le (Complex.normSq_nonneg e),mul_pos hb hn]
