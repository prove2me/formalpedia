-- Prove2me | solution 1 for KissingNumber.NegativeGraph.common_negative_neighbors_project
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-14T19:36:29.116653+00:00
-- url     : https://prove2.me/submissions/b3b4bd40-01d4-4e74-aa82-1ad6343f44cd

import Definitions.hex_77.hex_0a.Def_KissingNumber
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

namespace KissingNumber

/-- Unit vectors indexed by a finite set of labels, with kissing separation. -/
def IsIndexedKissingCode (d N : ℕ) (x : Fin N → Ambient d) : Prop :=
  (∀ i, ‖x i‖ = 1) ∧ (∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ (1 : ℝ) / 2)

end KissingNumber

open scoped InnerProductSpace
namespace KissingNumber.NegativeGraph

/-- Deleting a unit axis realizes the residual Gram entries in dimension four.
The axis-coordinate product is subtracted with its sign, not its magnitude. -/
theorem residual_gram_four (e : Ambient 5) (he : ‖e‖ = 1) :
    ∃ R : Ambient 5 → Ambient 4, ∀ x y,
      ⟪R x,R y⟫_ℝ = ⟪x,y⟫_ℝ - ⟪x,e⟫_ℝ * ⟪y,e⟫_ℝ := by
  let K : Submodule ℝ (Ambient 5) := ℝ ∙ e
  have he0 : e ≠ 0 := by intro h; simpa [h] using he
  have hK : Module.finrank ℝ K = 1 := finrank_span_singleton he0
  have hd := K.finrank_add_finrank_orthogonal
  rw [hK, finrank_euclideanSpace_fin] at hd
  have h4 : Module.finrank ℝ Kᗮ = 4 := by omega
  let B := (stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr h4)
  let P (x : Ambient 5) : Kᗮ :=
    ⟨x - ⟪x,e⟫_ℝ • e, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by
      simp [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he])⟩
  refine ⟨fun x => B.repr (P x), fun x y => ?_⟩
  rw [B.repr.inner_map_map]
  change ⟪x - ⟪x,e⟫_ℝ • e,y - ⟪y,e⟫_ℝ • e⟫_ℝ = _
  have h (z : Ambient 5) : ⟪e,z⟫_ℝ = ⟪z,e⟫_ℝ := real_inner_comm _ _
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    he, one_pow, h y]
  ring

end KissingNumber.NegativeGraph

open scoped InnerProductSpace
namespace KissingNumber.NegativeGraph

/-- Removing a unit axis from `Ambient (n+1)` yields a Gram model in `Ambient n`. -/
theorem residual_gram_succ (n : ℕ) (e : Ambient (n+1)) (he : ‖e‖ = 1) :
    ∃ R : Ambient (n+1) → Ambient n, ∀ x y,
      ⟪R x,R y⟫_ℝ = ⟪x,y⟫_ℝ - ⟪x,e⟫_ℝ * ⟪y,e⟫_ℝ := by
  let K : Submodule ℝ (Ambient (n+1)) := ℝ ∙ e
  have he0 : e ≠ 0 := by intro h; simpa [h] using he
  have hK : Module.finrank ℝ K = 1 := finrank_span_singleton he0
  have hd := K.finrank_add_finrank_orthogonal
  rw [hK, finrank_euclideanSpace_fin] at hd
  have hn : Module.finrank ℝ Kᗮ = n := by omega
  let B := (stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr hn)
  let P (x : Ambient (n+1)) : Kᗮ :=
    ⟨x - ⟪x,e⟫_ℝ • e, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by
      simp [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he])⟩
  refine ⟨fun x => B.repr (P x), fun x y => ?_⟩
  rw [B.repr.inner_map_map]
  change ⟪x - ⟪x,e⟫_ℝ • e,y - ⟪y,e⟫_ℝ • e⟫_ℝ = _
  have h (z : Ambient (n+1)) : ⟪e,z⟫_ℝ = ⟪z,e⟫_ℝ := real_inner_comm _ _
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    he, one_pow, h y]
  ring

/-- The signed residual Gram after removing two orthonormal axes. -/
theorem residual_gram_three (e f : Ambient 5) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e,f⟫_ℝ = 0) : ∃ R : Ambient 5 → Ambient 3, ∀ x y,
      ⟪R x,R y⟫_ℝ = ⟪x,y⟫_ℝ - ⟪x,e⟫_ℝ * ⟪y,e⟫_ℝ - ⟪x,f⟫_ℝ * ⟪y,f⟫_ℝ := by
  obtain ⟨P, hP⟩ := residual_gram_four e he
  have hfe : ⟪f,e⟫_ℝ = 0 := (real_inner_comm _ _).trans hef
  have hPf2 : ‖P f‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hP, real_inner_self_eq_norm_sq, hf, hfe]
    ring
  have hPf : ‖P f‖ = 1 := by nlinarith [norm_nonneg (P f)]
  obtain ⟨Q, hQ⟩ := residual_gram_succ 3 (P f) hPf
  refine ⟨Q ∘ P, fun x y => ?_⟩
  simp only [Function.comp_apply, hQ, hP, hfe, mul_zero, sub_zero]

end KissingNumber.NegativeGraph

namespace KissingNumber.NegativeGraph

/-- A nonnegative linear functional on a quadrant circular arc is bounded
below by its minimum at the endpoints. `r` need only be above the arc. -/
lemma cap_arc_lower (H b s r R A B L : ℝ)
    (hb : 0 ≤ b) (hs : b ≤ s) (hH : s ≤ H) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hR2 : R^2 = H^2-b^2) (hr2 : H^2-s^2 ≤ r^2) (hB : 0 ≤ B)
    (hleft : L ≤ A*b+B*R) (hright : L ≤ A*H) : L ≤ A*s+B*r := by
  by_cases he : b = H
  · have hh : s = H := le_antisymm hH (he ▸ hs)
    rw [hh]
    linarith only [hright, mul_nonneg hB hr]
  have hD : 0 < H-b := by linarith only [lt_of_le_of_ne (hs.trans hH) he]
  let k := (H-s)/(H-b)
  have hk0 : 0 ≤ k := div_nonneg (sub_nonneg.mpr hH) hD.le
  have hk1 : k ≤ 1 := (div_le_one hD).mpr (by linarith only [hs])
  have hk : k*(H-b) = H-s := div_mul_cancel₀ _ hD.ne'
  have hkr : k*R ≤ r := by
    have haux : k*(H+b) ≤ H+s :=
      (mul_le_mul_of_nonneg_right hk1 (by linarith only [hb, hs, hH])).trans (by linarith)
    have hdiff := mul_le_mul_of_nonneg_left haux (sub_nonneg.mpr hH)
    have hsq : (k*R)^2 ≤ r^2 := by
      calc
        (k*R)^2 = k^2*(H^2-b^2) := by rw [mul_pow, hR2]
        _ = (H-s)*(k*(H+b)) := by rw [← hk]; ring
        _ ≤ (H-s)*(H+s) := hdiff
        _ ≤ r^2 := by linarith only [hr2]
    by_contra! hcontra
    nlinarith only [mul_pos (sub_pos.mpr hcontra)
      (show 0 < k*R+r by linarith only [hcontra, hr]), hsq]
  have hh₁ := mul_le_mul_of_nonneg_left hleft hk0
  have hh₂ := mul_le_mul_of_nonneg_left hright (sub_nonneg.mpr hk1)
  have hh₃ := mul_le_mul_of_nonneg_left hkr hB
  have hh₄ : s = k*b+(1-k)*H := by linarith only [hk]
  rw [hh₄]
  nlinarith only [hh₁, hh₂, hh₃]

lemma cap_projection_endpoint (t u : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hu : 0 ≤ u) : 1/2+t*u ≤ Real.sqrt (1-t^2)*(Real.sqrt (1/3)*(1+u)) := by
  have hq : 0 ≤ 1-t^2 := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht'), ht']
  have hh : 1/2 ≤ Real.sqrt (1-t^2)*Real.sqrt (1/3 : ℝ) := by
    rw [← Real.sqrt_mul hq, ← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)]
    apply Real.sqrt_le_sqrt
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 1/2+t by linarith only [ht])]
  have := mul_le_mul_of_nonneg_right hh (show 0 ≤ 1+u by linarith only [hu])
  nlinarith only [this, mul_nonneg hu (sub_nonneg.mpr ht')]

private lemma cap_projection_low (t u : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    let c := Real.sqrt (1/3 : ℝ)
    let R (v : ℝ) := Real.sqrt ((2/3)*(1+v)*(1-2*v))
    1/2+t*u ≤ (c*(1+t))*(c*(1+u)) + R t*R u/4 := by
  dsimp only
  let c := Real.sqrt (1/3 : ℝ)
  have hc : c*c = 1/3 := Real.mul_self_sqrt (by norm_num)
  have hl (v : ℝ) (h : 0 ≤ v) (h' : v ≤ 1/2) :
      Real.sqrt (2/3 : ℝ)*(1-2*v) ≤ Real.sqrt ((2/3)*(1+v)*(1-2*v)) := by
    have hv : 0 ≤ 1-2*v := by linarith only [h']
    calc
      _ = Real.sqrt ((2/3)*((1-2*v)^2)) := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2/3), Real.sqrt_sq hv]
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith only [mul_nonneg h hv])
  have hprod := mul_le_mul (hl t ht ht') (hl u hu hu')
    (mul_nonneg (Real.sqrt_nonneg _) (by linarith only [hu'])) (Real.sqrt_nonneg _)
  have hp (a b : ℝ) : (c*a)*(c*b) = 1/3*a*b := by
    rw [mul_mul_mul_comm, hc, mul_assoc]
  change _ ≤ (c*(1+t))*(c*(1+u)) + _
  rw [hp]
  have hk (a b : ℝ) : (Real.sqrt (2/3 : ℝ)*a)*(Real.sqrt (2/3 : ℝ)*b) = 2/3*a*b := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2/3), mul_assoc]
  rw [hk] at hprod
  nlinarith only [hprod]

/-- A pair in the intersection of two negative caps has a sharper residual
separation than follows by dropping the caps and just deleting coordinates. -/
theorem common_negative_cap_scalar (s h t u r q : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hu : 0 ≤ u) (hu' : u ≤ 1/2)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hs2 : s^2+t^2+r^2 = 1) (hh2 : h^2+u^2+q^2 = 1)
    (hs : Real.sqrt (1/3)*(1+t) ≤ s) (hh : Real.sqrt (1/3)*(1+u) ≤ h) :
    1/2+t*u ≤ s*h+r*q/4 := by
  let c := Real.sqrt (1/3 : ℝ)
  let f (v : ℝ) := Real.sqrt (1-v^2)
  let g (v : ℝ) := c*(1+v)
  let R (v : ℝ) := Real.sqrt ((2/3)*(1+v)*(1-2*v))
  have hc : c^2 = 1/3 := Real.sq_sqrt (by norm_num)
  have hg (v : ℝ) (hv : 0 ≤ v) : 0 ≤ g v :=
    mul_nonneg (Real.sqrt_nonneg _) (by linarith only [hv])
  have hf (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1/2) : (f v)^2 = 1-v^2 :=
    Real.sq_sqrt (by nlinarith only [mul_nonneg hv (sub_nonneg.mpr hv'), hv'])
  have hR (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1/2) : (R v)^2 = (f v)^2-(g v)^2 := by
    rw [hf v hv hv', Real.sq_sqrt (mul_nonneg (by linarith only [hv]) (by linarith only [hv']))]
    simp only [g, mul_pow, hc]
    ring
  have hsf : s ≤ f t := by
    by_contra! hbad
    nlinarith only [hf t ht ht', hs2, sq_nonneg r,
      mul_pos (sub_pos.mpr hbad) (show 0 < s+f t by linarith only [hbad, Real.sqrt_nonneg (1-t^2)])]
  have hhf : h ≤ f u := by
    by_contra! hbad
    nlinarith only [hf u hu hu', hh2, sq_nonneg q,
      mul_pos (sub_pos.mpr hbad) (show 0 < h+f u by linarith only [hbad, Real.sqrt_nonneg (1-u^2)])]
  have he1 : 1/2+t*u ≤ f t*h := by
    exact (cap_projection_endpoint t u ht ht' hu).trans
      (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _))
  have he2 : 1/2+t*u ≤ f u*g t := by
    simpa only [mul_comm t u] using cap_projection_endpoint u t hu hu' ht
  have hl : 1/2+t*u ≤ g t*h + R t*q/4 := by
    have H := cap_arc_lower (f u) (g u) h q (R u) (g t) (R t/4) (1/2+t*u)
      (hg u hu) hh hhf hq (Real.sqrt_nonneg _) (hR u hu hu')
      (by linarith only [hf u hu hu', hh2]) (by positivity)
    have hp := cap_projection_low t u ht ht' hu hu'
    change 1/2+t*u ≤ g t*g u + R t*R u/4 at hp
    have hres := H (by linarith only [hp]) (by simpa only [mul_comm (g t)] using he2)
    linarith only [hres]
  have H := cap_arc_lower (f t) (g t) s r (R t) h (q/4) (1/2+t*u)
    (hg t ht) hs hsf hr (Real.sqrt_nonneg _) (hR t ht ht')
    (by linarith only [hf t ht ht', hs2]) (by positivity)
  have hfin := H (by linarith only [hl]) (by simpa only [mul_comm h] using he1)
  linarith only [hfin]

end KissingNumber.NegativeGraph

open scoped InnerProductSpace
namespace KissingNumber.NegativeGraph

private theorem anchor_axes (p q : Ambient 5) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hlo : -1 < ⟪p,q⟫_ℝ) (hhi : ⟪p,q⟫_ℝ ≤ 1/2) :
    ∃ (a b : ℝ) (e f : Ambient 5),
      0 < a ∧ a ≤ Real.sqrt (3/4) ∧ 1/2 ≤ b ∧ ‖e‖ = 1 ∧ ‖f‖ = 1 ∧
      ⟪e,f⟫_ℝ = 0 ∧ p = a • e + b • f ∧ q = a • e - b • f := by
  let m := (1/2:ℝ) • (p+q)
  let d := (1/2:ℝ) • (p-q)
  let a := ‖m‖
  let b := ‖d‖
  have hm : a^2 = (1+⟪p,q⟫_ℝ)/2 := by
    dsimp only [a, m]
    rw [← real_inner_self_eq_norm_sq]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hp, hq, real_inner_comm q p]
    ring
  have hd : b^2 = (1-⟪p,q⟫_ℝ)/2 := by
    dsimp only [b, d]
    rw [← real_inner_self_eq_norm_sq]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hp, hq, real_inner_comm q p]
    ring
  have hab : ⟪m,d⟫_ℝ = 0 := by
    simp only [m, d, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      real_inner_self_eq_norm_sq, hp, hq, one_pow]
    rw [real_inner_comm q p]
    ring
  have ha : 0 < a := by
    by_contra! hn
    have hz : a = 0 := le_antisymm hn (norm_nonneg _)
    rw [hz] at hm
    nlinarith only [hm, hlo]
  have hb : 1/2 ≤ b := by
    by_contra! hn
    nlinarith only [hd, hhi, mul_pos (sub_pos.mpr hn)
      (show 0 < b+1/2 by linarith only [norm_nonneg d])]
  have ha' : a ≤ Real.sqrt (3/4) := by
    rw [← Real.sqrt_sq ha.le]
    exact Real.sqrt_le_sqrt (by linarith only [hm,hhi])
  have hb' : 0 < b := by linarith only [hb]
  let e := a⁻¹ • m
  let f := b⁻¹ • d
  have hea : a • e = m := by simp [e, smul_smul, ha.ne']
  have hfb : b • f = d := by simp [f, smul_smul, hb'.ne']
  refine ⟨a,b,e,f,ha,ha',hb,?_,?_,?_,?_,?_⟩
  · rw [show ‖e‖ = |a⁻¹| * a by simp [e, a, norm_smul, Real.norm_eq_abs]]
    rw [abs_of_pos (inv_pos.mpr ha), inv_mul_cancel₀ ha.ne']
  · rw [show ‖f‖ = |b⁻¹| * b by simp [f, b, norm_smul, Real.norm_eq_abs]]
    rw [abs_of_pos (inv_pos.mpr hb'), inv_mul_cancel₀ hb'.ne']
  · simp [e, f, real_inner_smul_left, real_inner_smul_right, hab]
  · rw [hea,hfb]; dsimp [m,d]; module
  · rw [hea,hfb]; dsimp [m,d]; module

private theorem cap_axis_bounds (a b : ℝ) (e f x : Ambient 5)
    (ha : 0 < a) (ha' : a ≤ Real.sqrt (3/4)) (hb : 1/2 ≤ b)
    (hp : ⟪x,a • e+b • f⟫_ℝ < -1/2) (hq : ⟪x,a • e-b • f⟫_ℝ < -1/2) :
    Real.sqrt (1/3) * (1+|⟪x,f⟫_ℝ|) < -⟪x,e⟫_ℝ := by
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right] at hp hq
  let s := -⟪x,e⟫_ℝ
  let t := |⟪x,f⟫_ℝ|
  have hbt : (1/2)*t ≤ b*t := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have h1 : (1+t)/2 < a*s := by
    rcases le_total 0 ⟪x,f⟫_ℝ with h|h
    · simp only [s, t, abs_of_nonneg h] at *; linarith only [hbt,hp]
    · simp only [s, t, abs_of_nonpos h] at *; linarith only [hbt,hq]
  have hs : 0 ≤ s := by
    by_contra! hbad
    linarith only [h1, abs_nonneg ⟪x,f⟫_ℝ, mul_neg_of_pos_of_neg ha hbad]
  have hc : Real.sqrt (3/4 : ℝ)*Real.sqrt (1/3) = 1/2 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3/4)]
    norm_num
  have H := h1.trans_le (mul_le_mul_of_nonneg_right ha' hs)
  by_contra! hbad
  have hh := mul_le_mul_of_nonneg_left hbad (Real.sqrt_nonneg (3/4))
  change Real.sqrt (3/4)*s ≤ Real.sqrt (3/4)*(Real.sqrt (1/3)*(1+t)) at hh
  rw [← mul_assoc, hc] at hh
  linarith only [H,hh]

private theorem cap_latitude (s t r : ℝ) (ht : 0 ≤ t)
    (hs : Real.sqrt (1/3)*(1+t) < s) (hn : s^2+t^2+r^2=1) : t ≤ 1/2 := by
  let c := Real.sqrt (1/3 : ℝ)
  have hc : c^2 = 1/3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ c*(1+t) := mul_nonneg (Real.sqrt_nonneg _) (by linarith only [ht])
  change c*(1+t) < s at hs
  have hl := mul_pos (sub_pos.mpr hs) (show 0 < s+c*(1+t) by linarith only [hs,h0])
  have hb : (c*(1+t))^2 = (1+t)^2/3 := by rw [mul_pow,hc]; ring
  by_contra! hbad
  nlinarith only [hl,hb,hn,sq_nonneg r,
    mul_pos (sub_pos.mpr hbad) (show 0 < t+1 by linarith only [ht])]

private theorem cap_residual_nonzero (s h t u r : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hu : 0 ≤ u)
    (hs : 0 ≤ s) (hh : Real.sqrt (1/3)*(1+u) < h)
    (hn : s^2+t^2+r^2=1) (hsh : s*h ≤ 1/2+t*u) (hr : 0 ≤ r) : 0 < r := by
  by_contra! hbad
  have hz := le_antisymm hbad hr
  have hk : s = Real.sqrt (1-t^2) := by
    rw [← Real.sqrt_sq hs]
    congr 1
    rw [hz] at hn
    nlinarith only [hn]
  rw [hk] at hsh
  have hv := cap_projection_endpoint t u ht ht' hu
  have hrp : 0 < Real.sqrt (1-t^2) := Real.sqrt_pos.2 (by
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht'), ht'])
  linarith only [hsh, hv, mul_lt_mul_of_pos_left hh hrp]

/-- Two common negative caps give a normalized three-dimensional Gram model. -/
theorem common_negative_cap_projection {N : ℕ} (hN : 2 ≤ N)
    (p q : Ambient 5) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hlo : -1 < ⟪p,q⟫_ℝ) (hhi : ⟪p,q⟫_ℝ ≤ 1/2)
    (x : Fin N → Ambient 5) (hcode : IsIndexedKissingCode 5 N x)
    (hx : ∀ i, ⟪x i,p⟫_ℝ < -1/2 ∧ ⟪x i,q⟫_ℝ < -1/2) :
    ∃ y : Fin N → Ambient 3, (∀ i, ‖y i‖ = 1) ∧
      ∀ i j, i ≠ j → ⟪y i,y j⟫_ℝ ≤ 1/4 := by
  obtain ⟨a,b,e,f,ha,ha',hb,he,hf,hef,hp',hq'⟩ := anchor_axes p q hp hq hlo hhi
  obtain ⟨R,hR⟩ := residual_gram_three e f he hf hef
  let s (i : Fin N) := -⟪x i,e⟫_ℝ
  let t (i : Fin N) := |⟪x i,f⟫_ℝ|
  let r (i : Fin N) := ‖R (x i)‖
  have hs i : Real.sqrt (1/3)*(1+t i) < s i :=
    cap_axis_bounds a b e f (x i) ha ha' hb (hp' ▸ (hx i).1) (hq' ▸ (hx i).2)
  have hs0 i : 0 ≤ s i := le_trans
    (mul_nonneg (Real.sqrt_nonneg _) (by dsimp [t]; positivity)) (hs i).le
  have hn i : s i ^ 2 + t i ^ 2 + r i ^ 2 = 1 := by
    dsimp only [s,t,r]
    rw [neg_sq,sq_abs,← real_inner_self_eq_norm_sq,hR,real_inner_self_eq_norm_sq,hcode.1 i]
    ring
  have ht i : t i ≤ 1/2 := cap_latitude _ _ _ (abs_nonneg _) (hs i) (hn i)
  have hcross i j (hij : i ≠ j) :
      ⟪R (x i),R (x j)⟫_ℝ ≤ 1/2 + t i*t j - s i*s j := by
    have hf' : - (t i*t j) ≤ ⟪x i,f⟫_ℝ * ⟪x j,f⟫_ℝ := by
      dsimp [t]
      rw [← abs_mul]
      exact neg_abs_le _
    rw [hR]
    dsimp only [s]
    nlinarith only [hf',hcode.2 i j hij]
  have hr i : 0 < r i := by
    let j : Fin N := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hij : i ≠ j := by
      intro H
      have hh := congrArg Fin.val H
      by_cases hc : i.val = 0 <;> simp [j,hc] at hh
    by_contra! hri
    have hr0 : r i = 0 := le_antisymm hri (norm_nonneg _)
    have hz : R (x i) = 0 := norm_eq_zero.mp hr0
    have hCS := hcross i j hij
    rw [hz] at hCS
    simp only [inner_zero_left] at hCS
    have hsh : s i * s j ≤ 1/2 + t i * t j := by linarith only [hCS]
    exact (not_lt_of_ge hri) (cap_residual_nonzero (s i) (s j) (t i) (t j) (r i)
      (abs_nonneg _) (ht i) (abs_nonneg _) (hs0 i) (hs j) (hn i) hsh (norm_nonneg _))
  refine ⟨fun i => (r i)⁻¹ • R (x i), fun i => ?_, fun i j hij => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr i))]
    exact inv_mul_cancel₀ (hr i).ne'
  · simp only [real_inner_smul_left,real_inner_smul_right]
    have hQ := common_negative_cap_scalar (s i) (s j) (t i) (t j) (r i) (r j)
      (abs_nonneg _) (ht i) (abs_nonneg _) (ht j) (hr i).le (hr j).le
      (hn i) (hn j) (hs i).le (hs j).le
    have hA : ⟪R (x i),R (x j)⟫_ℝ ≤ (r i*r j)/4 := by linarith only [hQ,hcross i j hij]
    calc
      _ ≤ (r j)⁻¹ * ((r i)⁻¹ * (r i*r j/4)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr (hr i).le))
          (inv_nonneg.mpr (hr j).le)
      _ = 1/4 := by field_simp [(hr i).ne', (hr j).ne']

end KissingNumber.NegativeGraph

theorem solution {N : ℕ} (hN : 2 ≤ N)
    (p q : KissingNumber.Ambient 5) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hlo : -1 < ⟪p,q⟫_ℝ) (hhi : ⟪p,q⟫_ℝ ≤ 1/2)
    (x : Fin N → KissingNumber.Ambient 5)
    (hxNorm : ∀ i, ‖x i‖ = 1)
    (hxSep : ∀ i j, i ≠ j → ⟪x i,x j⟫_ℝ ≤ 1/2)
    (hx : ∀ i, ⟪x i,p⟫_ℝ < -1/2 ∧ ⟪x i,q⟫_ℝ < -1/2) :
    ∃ y : Fin N → KissingNumber.Ambient 3, (∀ i, ‖y i‖ = 1) ∧
      ∀ i j, i ≠ j → ⟪y i,y j⟫_ℝ ≤ 1/4 := by
  exact KissingNumber.NegativeGraph.common_negative_cap_projection hN p q hp hq hlo hhi x ⟨hxNorm, hxSep⟩ hx

#print axioms solution
