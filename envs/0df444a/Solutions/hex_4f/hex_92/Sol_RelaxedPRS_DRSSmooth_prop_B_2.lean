-- Prove2me | solution 1 for RelaxedPRS.DRSSmooth.prop_B_2
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:59:14.596197+00:00
-- url     : https://prove2.me/submissions/a868b023-a108-4fe6-8274-88827ed437e7

import Mathlib
import Definitions.hex_98.hex_41.Def_RelaxedPRS_DRSSmooth_Setting

open scoped InnerProductSpace Topology
open InnerProductSpace Filter Set
open ThreeOpSplitting.ConvexRates
open RelaxedPRS.StrongCvx (IsPRSRun TPRS refl xf xg)
open RelaxedPRS.DRSSmooth (gE errF)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

set_option backward.isDefEq.respectTransparency false

private theorem line_deriv (g : H → ℝ) (hg : Differentiable ℝ g) (x d : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => g (x + s • d)) ⟪gradient g (x + t • d), d⟫_ℝ t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • d) d t := by
    simpa using ((hasDerivAt_id' t).smul_const d).const_add x
  exact (hg _).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline

private theorem smooth_lower (g : H → ℝ) {β : ℝ} (hg : IsSmoothConvex β g) (x y : H) :
    g x + ⟪gradient g x, y - x⟫_ℝ ≤ g y := by
  let L := AffineMap.lineMap (k := ℝ) x y
  have hcv : ConvexOn ℝ univ (g ∘ L) := by simpa using hg.1.comp_affineMap L
  have hfun : g ∘ L = fun s : ℝ => g (x + s • (y - x)) := by
    funext s
    simp only [L, Function.comp_def, AffineMap.lineMap_apply_module']
    rw [add_comm]
  have hd : HasDerivAt (g ∘ L) ⟪gradient g x, y - x⟫_ℝ 0 := by
    rw [hfun]
    simpa only [zero_smul, add_zero] using line_deriv g hg.2.1 x (y - x) 0
  have hh := hcv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hd
  simpa only [slope_def_field, L, Function.comp_apply, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, sub_zero, div_one, le_sub_iff_add_le, add_comm] using hh

private theorem smooth_upper (g : H → ℝ) {β : ℝ} (hg : IsSmoothConvex β g) (x y : H) :
    g y ≤ g x + ⟪gradient g x, y - x⟫_ℝ + β⁻¹ / 2 * ‖y - x‖ ^ 2 := by
  let d := y - x
  let F := fun t : ℝ => g (x + t • d)
  let R := fun t : ℝ => t * ⟪gradient g x, d⟫_ℝ + (β⁻¹ / 2 * ‖d‖ ^ 2) * t ^ 2 - F t
  have hd (t : ℝ) : HasDerivAt R
      (⟪gradient g x, d⟫_ℝ + (β⁻¹ / 2 * ‖d‖ ^ 2) * (2 * t) -
        ⟪gradient g (x + t • d), d⟫_ℝ) t := by
    simpa only [R, F, one_mul, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply] using
      (((hasDerivAt_id' t).mul_const ⟪gradient g x, d⟫_ℝ).fun_add
        (((hasDerivAt_id' t).pow 2).const_mul (β⁻¹ / 2 * ‖d‖ ^ 2))).fun_sub
          (line_deriv g hg.2.1 x d t)
  have hmono : MonotoneOn R (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := (interior_subset ht).1
    have hl := hg.2.2 (x + t • d) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at hl
    have hcs := real_inner_le_norm (gradient g (x + t • d) - gradient g x) d
    rw [inner_sub_left] at hcs
    have hb := hcs.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg d))
    rw [(hd t).deriv]
    linarith only [hb]
  have hh := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hxy : x + d = y := by dsimp [d]; abel
  simp only [R, F, zero_mul, zero_smul, add_zero, zero_pow (by decide : 2 ≠ 0),
    one_mul, one_pow, one_smul, mul_one, hxy] at hh
  change g y ≤ g x + ⟪gradient g x, d⟫_ℝ + β⁻¹ / 2 * ‖d‖ ^ 2
  linarith only [hh]

private theorem smooth_gap (g : H → ℝ) {β : ℝ} (hβ : 0 < β) (hg : IsSmoothConvex β g)
    (x y : H) :
    β / 2 * ‖gradient g y - gradient g x‖ ^ 2 ≤ g y - g x - ⟪gradient g x, y - x⟫_ℝ := by
  let d := gradient g y - gradient g x
  let w := y - β • d
  have hw : w - y = -(β • d) := by dsimp [w]; abel
  have hw' : w - x = y - x - β • d := by dsimp [w]; abel
  have hl := smooth_lower g hg x w
  have hu := smooth_upper g hg y w
  rw [hw', inner_sub_right, real_inner_smul_right] at hl
  rw [hw, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos hβ] at hu
  have hsq : ⟪gradient g y, d⟫_ℝ - ⟪gradient g x, d⟫_ℝ = ‖d‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  have hc : β⁻¹ / 2 * (β * ‖d‖) ^ 2 = β / 2 * ‖d‖ ^ 2 := by
    field_simp [hβ.ne']
  rw [hc] at hu
  change β / 2 * ‖d‖ ^ 2 ≤ _
  linarith only [hl, hu, congrArg (β * ·) hsq]

private theorem smooth_cocoercive (g : H → ℝ) {β : ℝ} (hβ : 0 < β)
    (hg : IsSmoothConvex β g) (x y : H) :
    β * ‖gradient g y - gradient g x‖ ^ 2 ≤ ⟪gradient g y - gradient g x, y - x⟫_ℝ := by
  have hxy := smooth_gap g hβ hg x y
  have hyx := smooth_gap g hβ hg y x
  rw [norm_sub_rev (gradient g x) (gradient g y), ← neg_sub y x, inner_neg_right] at hyx
  rw [inner_sub_left]
  linarith only [hxy, hyx]

private theorem prox_gradient (g : H → ℝ) (hg : Differentiable ℝ g) {γ : ℝ} (hγ : 0 < γ)
    (P : H → H) (hP : IsProx γ (gE g) P) (u : H) :
    u = P u + γ • gradient g (P u) := by
  let x := P u
  have hd (d : H) : ⟪gradient g x, d⟫_ℝ + (2 * ⟪x - u, d⟫_ℝ) / (2 * γ) = 0 := by
    let V := fun t : ℝ => x + t • d
    let F := fun t : ℝ => g (V t) + ‖V t - u‖ ^ 2 / (2 * γ)
    have hline : HasDerivAt (fun t : ℝ => V t - u) d 0 := by
      simpa [V] using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x).sub_const u
    have hder : HasDerivAt F
        (⟪gradient g x, d⟫_ℝ + (2 * ⟪x - u, d⟫_ℝ) / (2 * γ)) 0 := by
      simpa only [F, V, zero_smul, add_zero] using
        (line_deriv g hg x d 0).fun_add (hline.norm_sq.div_const (2 * γ))
    have hmin : IsMinOn F univ 0 := by
      intro t _
      change F 0 ≤ F t
      have h := hP u (V t)
      simpa only [F, V, zero_smul, add_zero, x, gE, ← EReal.coe_add, EReal.coe_le_coe_iff] using h
    exact hder.deriv.symm.trans (isLocalMinOn_univ_iff.mp hmin.localize).deriv_eq_zero
  let d := x - u + γ • gradient g x
  have hdd : ⟪d, d⟫_ℝ = 0 := by
    have hh := hd d
    field_simp [hγ.ne'] at hh
    change ⟪x - u + γ • gradient g x, d⟫_ℝ = 0
    rw [inner_add_left, real_inner_smul_left]
    linarith only [hh]
  have hz := (inner_self_eq_zero (𝕜 := ℝ)).mp hdd
  change u = x + γ • gradient g x
  calc
    u = (x + γ • gradient g x) - d := by dsimp [d]; abel
    _ = _ := by rw [hz, sub_zero]

omit [CompleteSpace H] in
private theorem prox_finite (f : H → EReal) (hf : IsProperClosedConvex f)
    {γ : ℝ} (P : H → H) (hP : IsProx γ f P) (u : H) : f (P u) ≠ ⊤ := by
  obtain ⟨y, hy⟩ := hf.2.1
  intro he
  have hh := hP u y
  rw [he, EReal.top_add_coe] at hh
  exact (not_lt_of_ge hh) (EReal.add_lt_top hy (EReal.coe_ne_top _))

omit [CompleteSpace H] in
private theorem prox_support (f : H → EReal) (hf : IsProperClosedConvex f)
    {γ : ℝ} (hγ : 0 < γ) (P : H → H) (hP : IsProx γ f P) (u y : H) (hy : f y ≠ ⊤) :
    (f (P u)).toReal + ⟪γ⁻¹ • (u - P u), y - P u⟫_ℝ ≤ (f y).toReal := by
  let x := P u
  have hx : f x ≠ ⊤ := prox_finite f hf P hP u
  have hxc := EReal.coe_toReal hx (hf.1 x)
  have hyc := EReal.coe_toReal hy (hf.1 y)
  let d := y - x
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ (2 * γ) * ((f y).toReal - (f x).toReal) + 2 * ⟪x - u, d⟫_ℝ + t * ‖d‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    let v := x + t • d
    let c := (1 - t) * (f x).toReal + t * (f y).toReal
    have hv : f v ≤ (c : EReal) := by
      have hxmem : (x, (f x).toReal) ∈ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := by
        change f x ≤ _
        rw [hxc]
      have hymem : (y, (f y).toReal) ∈ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := by
        change f y ≤ _
        rw [hyc]
      have h := hf.2.2.2 hxmem hymem (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le
        (show 1 - t + t = 1 by ring)
      change f ((1 - t) • x + t • y) ≤ (c : EReal) at h
      have hv' : v = (1 - t) • x + t • y := by
        dsimp [v, d]
        rw [sub_smul, one_smul, smul_sub]
        abel
      rwa [hv']
    have hp := (hP u v).trans (add_le_add_left hv _)
    rw [show P u = x from rfl, ← hxc, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hp
    have hnorm : ‖v - u‖ ^ 2 = ‖x - u‖ ^ 2 + 2 * t * ⟪x - u, d⟫_ℝ + t ^ 2 * ‖d‖ ^ 2 := by
      rw [show v - u = (x - u) + t • d by dsimp [v]; abel, norm_add_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      ring
    rw [hnorm] at hp
    have hp' := (le_div_iff₀ (show 0 < 2 * γ by positivity)).mp
      (show (f x).toReal + ‖x - u‖ ^ 2 / (2 * γ) - c ≤
        (‖x - u‖ ^ 2 + 2 * t * ⟪x - u, d⟫_ℝ + t ^ 2 * ‖d‖ ^ 2) / (2 * γ) by linarith only [hp])
    have hq : 0 ≤ t * ((2 * γ) * ((f y).toReal - (f x).toReal) +
        2 * ⟪x - u, d⟫_ℝ + t * ‖d‖ ^ 2) := by
      dsimp [c] at hp'
      have hs : (‖x - u‖ ^ 2 / (2 * γ)) * (2 * γ) = ‖x - u‖ ^ 2 :=
        div_mul_cancel₀ _ (by positivity)
      rw [sub_mul, add_mul, hs] at hp'
      linarith only [hp']
    exact nonneg_of_mul_nonneg_right hq ht.1
  have hc : Continuous (fun t : ℝ =>
      (2 * γ) * ((f y).toReal - (f x).toReal) + 2 * ⟪x - u, d⟫_ℝ + t * ‖d‖ ^ 2) := by
    fun_prop
  have hlim := ge_of_tendsto hc.continuousAt.continuousWithinAt hevent
  simp only [zero_mul, add_zero] at hlim
  change (f x).toReal + ⟪γ⁻¹ • (u - x), d⟫_ℝ ≤ (f y).toReal
  rw [real_inner_smul_left, ← neg_sub x u, inner_neg_left, inv_mul_eq_div]
  have hdiv : -⟪x - u, d⟫_ℝ / γ ≤ (f y).toReal - (f x).toReal := by
    apply (div_le_iff₀ hγ).mpr
    linarith only [hlim]
  linarith only [hdiv]

theorem solution (f : H → EReal)
    (hf : IsProperClosedConvex f)
    (g : H → ℝ) (β : ℝ) (hβ : 0 < β)
    (hg : IsSmoothConvex β g)
    (γ : ℝ) (hγ : 0 < γ) (Pf Pg : H → H)
    (hPf : IsProx γ f Pf)
    (hPg : IsProx γ (gE g) Pg)
    (z : ℕ → H) (hz : IsPRSRun Pf Pg (fun _ => 1 / 2) z)
    (zs : H) (_hzs : TPRS Pf Pg zs = zs) :
    ∀ (θ : ℝ), 0 ≤ θ → θ ≤ 1 → ∀ (k : ℕ), 1 ≤ k →
      2 * γ * errF f g Pf Pg z zs k +
      (2 * γ * β - γ ^ 3 / β) *
        ‖gradient g (xg Pg (z (k + 1))) - gradient g (xg Pg (z k))‖ ^ 2 +
      ‖xg Pg (z (k + 1)) - xg Pg (z k)‖ ^ 2 ≤
      2 * γ * errF f g Pf Pg z zs (k - 1) +
      θ * γ ^ 2 * ‖gradient g (xg Pg (z k)) - gradient g (xg Pg (z (k - 1)))‖ ^ 2 +
      (1 - θ) * γ ^ 2 / β ^ 2 * ‖xg Pg (z k) - xg Pg (z (k - 1))‖ ^ 2 := by
  intro θ _ hθ k hk
  let A := fun i => xg Pg (z i)
  let B := fun i => xf Pf Pg (z i)
  let G := fun i => gradient g (A i)
  let F := fun x => (f x).toReal + g x
  have hrun (i : ℕ) : z (i + 1) = z i + B i - A i := by
    rw [hz i]
    change (1 - (1 / 2 : ℝ)) • z i + (1 / 2 : ℝ) • ((2 : ℝ) • B i - ((2 : ℝ) • A i - z i)) = _
    module
  have hprox (i : ℕ) : z i = A i + γ • G i := prox_gradient g hg.2.1 hγ Pg hPg (z i)
  have hgap (i : ℕ) : B i - A (i + 1) = γ • (G (i + 1) - G i) := by
    calc
      B i - A (i + 1) = z (i + 1) - z i + A i - A (i + 1) := by rw [hrun]; abel
      _ = _ := by rw [hprox (i + 1), hprox i, smul_sub]; abel
  have hgap_sq (i : ℕ) : ‖B i - A (i + 1)‖ ^ 2 = γ ^ 2 * ‖G (i + 1) - G i‖ ^ 2 := by
    rw [hgap, norm_smul, Real.norm_eq_abs, abs_of_pos hγ, mul_pow]
  have hstep (i : ℕ) (y : H) (hy : f y ≠ ⊤) :
      2 * γ * (F (B i) - F y) + (2 * γ * β - γ ^ 3 / β) * ‖G (i + 1) - G i‖ ^ 2 +
        ‖A (i + 1) - y‖ ^ 2 + ‖A (i + 1) - A i‖ ^ 2 ≤ ‖A i - y‖ ^ 2 := by
    let s := γ⁻¹ • (refl Pg (z i) - B i)
    have hs : γ • (s + G (i + 1)) = A i - A (i + 1) := by
      rw [smul_add, show γ • s = (2 : ℝ) • A i - z i - B i by
        dsimp only [s]; rw [smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]; rfl]
      calc
        _ = A i - A (i + 1) + (γ • G (i + 1) - γ • G i - (B i - A (i + 1))) := by
          rw [hprox i]; module
        _ = _ := by rw [hgap, smul_sub]; abel
    have hf' : (f (B i)).toReal + ⟪s, y - B i⟫_ℝ ≤ (f y).toReal := by
      exact prox_support f hf hγ Pf hPf (refl Pg (z i)) y hy
    have hglo := smooth_lower g hg (A (i + 1)) y
    have hghi := smooth_upper g hg (A (i + 1)) (B i)
    change g (A (i + 1)) + ⟪G (i + 1), y - A (i + 1)⟫_ℝ ≤ g y at hglo
    change g (B i) ≤ g (A (i + 1)) + ⟪G (i + 1), B i - A (i + 1)⟫_ℝ + _ at hghi
    have hdes : F (B i) - F y ≤
        ⟪s + G (i + 1), B i - y⟫_ℝ + β⁻¹ / 2 * ‖B i - A (i + 1)‖ ^ 2 := by
      dsimp only [F]
      simp only [inner_add_left, inner_sub_right] at hf' hglo hghi ⊢
      linarith only [hf', hglo, hghi]
    have hscaled := mul_le_mul_of_nonneg_left hdes (show 0 ≤ 2 * γ by positivity)
    have hin : γ * ⟪s + G (i + 1), B i - y⟫_ℝ = ⟪A i - A (i + 1), B i - y⟫_ℝ := by
      rw [← real_inner_smul_left, hs]
    have hquad : (2 * γ) * (β⁻¹ / 2 * ‖B i - A (i + 1)‖ ^ 2) =
        γ ^ 3 / β * ‖G (i + 1) - G i‖ ^ 2 := by
      rw [hgap_sq, div_eq_mul_inv]
      ring
    rw [mul_add, show (2 * γ) * ⟪s + G (i + 1), B i - y⟫_ℝ =
      2 * ⟪A i - A (i + 1), B i - y⟫_ℝ by rw [mul_assoc, hin], hquad] at hscaled
    have hcoco := smooth_cocoercive g hβ hg (A i) (A (i + 1))
    change β * ‖G (i + 1) - G i‖ ^ 2 ≤ ⟪G (i + 1) - G i, A (i + 1) - A i⟫_ℝ at hcoco
    have hpenalty : ⟪A i - A (i + 1), B i - A (i + 1)⟫_ℝ ≤
        -(γ * β * ‖G (i + 1) - G i‖ ^ 2) := by
      rw [hgap, real_inner_smul_right, ← neg_sub (A (i + 1)) (A i), inner_neg_left,
        real_inner_comm (G (i + 1) - G i) (A (i + 1) - A i)]
      linarith only [mul_le_mul_of_nonneg_left hcoco hγ.le]
    have hsplit : B i - y = (B i - A (i + 1)) + (A (i + 1) - y) := by abel
    rw [hsplit, inner_add_right] at hscaled
    have hcos : ‖A i - y‖ ^ 2 = ‖A i - A (i + 1)‖ ^ 2 +
        2 * ⟪A i - A (i + 1), A (i + 1) - y⟫_ℝ + ‖A (i + 1) - y‖ ^ 2 := by
      rw [show A i - y = (A i - A (i + 1)) + (A (i + 1) - y) by abel, norm_add_sq_real]
    rw [norm_sub_rev (A i) (A (i + 1))] at hcos
    linarith only [hscaled, hpenalty, hcos]
  have hprev : k - 1 + 1 = k := by omega
  have hprev_sq := hgap_sq (k - 1)
  rw [hprev, norm_sub_rev (B (k - 1)) (A k)] at hprev_sq
  have hbound := hstep k (B (k - 1)) (prox_finite f hf Pf hPf (refl Pg (z (k - 1))))
  rw [hprev_sq] at hbound
  have hLip := hg.2.2 (A k) (A (k - 1))
  change ‖G k - G (k - 1)‖ ≤ β⁻¹ * ‖A k - A (k - 1)‖ at hLip
  have hLipSq : ‖G k - G (k - 1)‖ ^ 2 ≤ (β⁻¹ * ‖A k - A (k - 1)‖) ^ 2 := by
    gcongr
  have hweighted := mul_le_mul_of_nonneg_left hLipSq
    (show 0 ≤ (1 - θ) * γ ^ 2 by positivity)
  have hweightEq : (1 - θ) * γ ^ 2 * (β⁻¹ * ‖A k - A (k - 1)‖) ^ 2 =
      (1 - θ) * γ ^ 2 / β ^ 2 * ‖A k - A (k - 1)‖ ^ 2 := by
    rw [mul_pow, inv_pow, div_eq_mul_inv]
    ring
  rw [hweightEq] at hweighted
  change 2 * γ * errF f g Pf Pg z zs k + (2 * γ * β - γ ^ 3 / β) * ‖G (k + 1) - G k‖ ^ 2 +
    ‖A (k + 1) - A k‖ ^ 2 ≤ 2 * γ * errF f g Pf Pg z zs (k - 1) +
      θ * γ ^ 2 * ‖G k - G (k - 1)‖ ^ 2 + (1 - θ) * γ ^ 2 / β ^ 2 * ‖A k - A (k - 1)‖ ^ 2
  have herr (i : ℕ) : errF f g Pf Pg z zs i = F (B i) - F (xg Pg zs) := by
    unfold errF
    change F (B i) - (f (xg Pg zs)).toReal - g (xg Pg zs) = _
    unfold F
    ring
  rw [herr, herr]
  linarith only [hbound, hweighted, sq_nonneg ‖A (k + 1) - B (k - 1)‖]
