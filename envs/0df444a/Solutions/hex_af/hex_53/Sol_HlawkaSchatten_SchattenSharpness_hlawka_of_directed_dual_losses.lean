-- Prove2me | solution 1 for HlawkaSchatten.SchattenSharpness.hlawka_of_directed_dual_losses
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-18T00:54:19.920076+00:00
-- url     : https://prove2.me/submissions/a37a8718-f69a-4f56-8b5a-ba12fcdfc11f

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem weighted_square {K L a : ℝ} (hk : 0 < K)
    (ha : a^2 ≤ K*(K-L)) (x y : ℝ) :
    2*a*x*y ≤ K*x^2+(K-L)*y^2 := by
  apply le_of_mul_le_mul_left _ hk
  linarith only [sq_nonneg (K*x-a*y),mul_le_mul_of_nonneg_right ha (sq_nonneg y)]

private theorem column_bound {K L a b : ℝ} (hk : 0 < K)
    (ha : a^2 ≤ K*(K-L)) (hb : b^2 ≤ K*(K-1))
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (2*a+4*b)*x*y*z ≤
    K*((x+y)*z^2+(x+z)*y^2+(y+z)*x^2)-L*y*z^2-x*z^2-z*x^2 := by
  linarith only [mul_le_mul_of_nonneg_left (weighted_square hk ha x z) hy.le,
    mul_le_mul_of_nonneg_left (weighted_square hk hb y z) hx.le,
    mul_le_mul_of_nonneg_left (weighted_square hk hb y x) hz.le]

private theorem opposite_bound {K L c D e f u v w r s x y z : ℝ}
    (hy : 0 < y) (hx : 0 < x) (hz : 0 < z)
    (p : K*D < e+L*u+r*x) (q : K*D < f+L*v+s*y)
    (edge : (r+s)*z ≤ c*w) :
    (K*D-e-L*u)*y*z^2 + (K*D-f-L*v)*x*z^2 < c*w*x*y*z := by
  linarith only [mul_lt_mul_of_pos_right p (mul_pos hy (sq_pos_of_pos hz)),
    mul_lt_mul_of_pos_right q (mul_pos hx (sq_pos_of_pos hz)),
    mul_le_mul_of_nonneg_right edge (mul_pos (mul_pos hx hy) hz).le]

private theorem combine_costs {K L a b x y z D u v w r s t : ℝ} (hk : 0 < K)
    (ha : a^2 ≤ K*(K-L)) (hb : b^2 ≤ K*(K-1))
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hD : D = u+v+w+r+s+t)
    (xy : (K*D-(w+s)-L*u)*y*z^2+(K*D-(u+t)-L*w)*x*z^2 <
          (2*a+4*b)*(s+t)*x*y*z)
    (xz : (K*D-(w+s)-L*v)*z*y^2+(K*D-(v+r)-L*s)*x*y^2 <
          (2*a+4*b)*(w+r)*x*z*y)
    (yz : (K*D-(u+t)-L*r)*z*x^2+(K*D-(v+r)-L*t)*y*x^2 <
          (2*a+4*b)*(u+v)*y*z*x) : False := by
  subst D
  linarith only [xy,xz,yz,
    mul_le_mul_of_nonneg_right (column_bound hk ha hb hx hy hz) hu,
    mul_le_mul_of_nonneg_right (column_bound hk ha hb hx hz hy) hv,
    mul_le_mul_of_nonneg_right (column_bound hk ha hb hy hx hz) hw,
    mul_le_mul_of_nonneg_right (column_bound hk ha hb hy hz hx) hr,
    mul_le_mul_of_nonneg_right (column_bound hk ha hb hz hx hy) hs,
    mul_le_mul_of_nonneg_right (column_bound hk ha hb hz hy hx) ht]

theorem solution (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K L a b : ℝ) (hL : 1 < L) (hK : L ≤ K)
    (ha : a^2 ≤ K*(K-L)) (hb : b^2 ≤ K*(K-1)) (hc : 0 ≤ 2*a+4*b)
    (binary : ∀ F G : E →L[ℝ] ℝ, ‖F‖ = 1 → ‖G‖ = 1 →
       ‖L • F - G‖ + ‖L • G - F‖ - 2*(L-1) ≤
        (2*a+4*b)*(2-‖F+G‖)) (A B C : E) :
    ‖A‖+‖B‖+‖C‖-‖A+B+C‖ ≤
      K*((‖A‖+‖B‖-‖A+B‖)+(‖A‖+‖C‖-‖A+C‖)+(‖B‖+‖C‖-‖B+C‖)) := by
  rcases subsingleton_or_nontrivial E with h|h
  · simp [Subsingleton.elim A 0,Subsingleton.elim B 0,Subsingleton.elim C 0]
  obtain ⟨f,hf,ef⟩ := exists_dual_vector' ℝ (B+C)
  obtain ⟨g,hg,eg⟩ := exists_dual_vector' ℝ (A+C)
  obtain ⟨h,hh,eh⟩ := exists_dual_vector' ℝ (A+B)
  change f (B+C) = ‖B+C‖ at ef
  change g (A+C) = ‖A+C‖ at eg
  change h (A+B) = ‖A+B‖ at eh
  rw [← ef, ← eg, ← eh,map_add,map_add,map_add]
  let d (X : E) (F : E →L[ℝ] ℝ) := ‖X‖-F X
  let r (F G : E →L[ℝ] ℝ) := ‖L • G - F‖ - (L-1)
  have ev (F : E →L[ℝ] ℝ) (X : E) : F X ≤ ‖F‖*‖X‖ :=
    (le_abs_self _).trans (F.le_opNorm _)
  have nn (X : E) (F : E →L[ℝ] ℝ) (u : ‖F‖ = 1) : 0 ≤ d X F :=
    sub_nonneg.mpr (by simpa only [u,one_mul] using ev F X)
  have edge (F G : E →L[ℝ] ℝ) (u : ‖F‖ = 1) (v : ‖G‖ = 1) (X : E) :
      (r F G+r G F)*‖X‖ ≤ (2*a+4*b)*(d X F+d X G) := by
    have sm : F X+G X ≤ ‖F+G‖*‖X‖ := ev (F+G) X
    unfold r d
    linarith only [mul_le_mul_of_nonneg_right (binary F G u v) (norm_nonneg X),
      mul_le_mul_of_nonneg_left sm hc]
  have cost (F G : E →L[ℝ] ℝ) (X : E) : d X F ≤ L*d X G+r F G*‖X‖ := by
    have e : L*G X-F X ≤ ‖L • G-F‖*‖X‖ := ev (L • G-F) X
    unfold d r
    linarith only [e]
  let D := d A g+d A h+d B f+d B h+d C f+d C g
  have hD : 0 ≤ D := by
    unfold D
    linarith only [nn A g hg,nn A h hh,nn B f hf,nn B h hh,nn C f hf,nn C g hg]
  have hkd : D ≤ K*D := by
    simpa using mul_le_mul_of_nonneg_right (le_trans hL.le hK) hD
  by_contra! bad
  have large (F : E →L[ℝ] ℝ) (u : ‖F‖ = 1) :
      K*D < d A F+d B F+d C F := by
    have e := ev F (A+B+C)
    rw [u,one_mul,map_add,map_add] at e
    unfold D d
    linarith only [bad,e]
  have pos {X : E} {F : E →L[ℝ] ℝ} (p : 0 < d X F) : 0 < ‖X‖ := by
    apply norm_pos_iff.mpr
    intro e
    simp [d,e] at p
  have ax : 0 < ‖A‖ := by
    apply pos (F := f)
    have hi := large f hf
    unfold D at hkd hi
    linarith only [hi,hkd,nn A g hg,nn A h hh,nn B h hh,nn C g hg]
  have by' : 0 < ‖B‖ := by
    apply pos (F := g)
    have hi := large g hg
    unfold D at hkd hi
    linarith only [hi,hkd,nn A h hh,nn B f hf,nn B h hh,nn C f hf]
  have cz : 0 < ‖C‖ := by
    apply pos (F := h)
    have hi := large h hh
    unfold D at hkd hi
    linarith only [hi,hkd,nn A g hg,nn B f hf,nn C f hf,nn C g hg]
  have arm (X : E) (F G : E →L[ℝ] ℝ) {t : ℝ} (p : K*D < d X F+t) :
      K*D < t+L*d X G+r F G*‖X‖ := by
    linarith only [p,cost F G X]
  have af : K*D < d A f+(d B f+d C f) := by linarith only [large f hf]
  have bg : K*D < d B g+(d A g+d C g) := by linarith only [large g hg]
  have ch : K*D < d C h+(d A h+d B h) := by linarith only [large h hh]
  exact combine_costs (by linarith only [hK,hL] : 0 < K) ha hb ax by' cz
    (nn A g hg) (nn A h hh) (nn B f hf) (nn B h hh) (nn C f hf) (nn C g hg)
    (D := D) rfl
    (opposite_bound by' ax cz (arm A f g af) (arm B g f bg) (edge f g hf hg C))
    (opposite_bound cz ax by' (arm A f h af) (arm C h f ch) (edge f h hf hh B))
    (opposite_bound cz by' ax (arm B g h bg) (arm C h g ch) (edge g h hg hh A))
