-- Prove2me | solution 1 for HOTrap.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-12-08T08:22:12.093139+00:00
-- url     : https://prove2.me/submissions/8b43ce87-4fca-436f-9e4d-46dd8b05990c

import Mathlib
import Definitions.hex_a0.hex_23.Def_HOTrap_HolderNear
import Definitions.hex_25.hex_f9.Def_HOTrap_LineRule
import Definitions.hex_ef.hex_6c.Def_HOTrap_LineRule_estimate
import Definitions.hex_03.hex_c2.Def_HOTrap_LineRule_IsMeasurable
import Definitions.hex_5d.hex_b8.Def_HOTrap_seedLaw
import Definitions.hex_6c.hex_3f.Def_HOTrap_taylorConst
import Definitions.hex_88.hex_9a.Def_HOTrap_taylorPoly
import Theorems.hex_61.hex_f3.Thm_HOTrap_lemma_A_3
import Theorems.hex_ee.hex_32.Thm_Concentration_hoeffding_two_sided

/-!
# Lemma 4.2 (high-order line integration)

Zhou–Sugiyama–Suzuki, arXiv:2610.02791, Lemma 4.2 and Appendix C.1.

Both rules are the same composite scheme on `n` equal panels of `[u, v]`.  On panel `j` the
directional derivative `g(t) = ⟨∇f(u + t(v-u)), v-u⟩` is interpolated at the `p` equispaced nodes
`(j + i/p)/n`, `i < p`; the interpolant is integrated exactly, and the residual `g - P_j` is sampled
at one extra node `(j + ζ_j)/n`.  With `ζ_j = 0` the residual vanishes and the rule is the
deterministic interpolatory quadrature.  With `ζ_j` uniform on `[0,1]` the sampled residual is an
unbiased estimate of the quadrature error, and Hoeffding's inequality controls the sum.

* `L42a`-part: Lagrange basis, Taylor expansion along the segment (from Lemma A.3 applied to `Df`),
  the fundamental theorem of calculus on a panel, the interpolation residual bound.
* `L42b`-part: the estimator identity, the rule and its measurability.
* `L42c`-part: panel counts, the seed law, Hoeffding, the freezing lemma for conditional
  expectations.
* `L42d`-part: assembly.
-/

open MeasureTheory

universe u

namespace HOTrap.LineQuad

open Set

/-! ### Lagrange basis on the equispaced nodes `i / p`, `i < p` -/

/-- The `i`-th Lagrange basis polynomial for the nodes `0, 1/p, …, (p-1)/p`, as a function. -/
noncomputable def lag (p i : ℕ) (x : ℝ) : ℝ :=
  (Lagrange.basis (Finset.range p) (fun k : ℕ => (k : ℝ) / p) i).eval x

/-- The interpolatory quadrature weights on `[0,1]`. -/
noncomputable def wt (p i : ℕ) : ℝ := ∫ s in (0 : ℝ)..1, lag p i s

theorem nodes_injOn (p : ℕ) (hp : 1 ≤ p) :
    Set.InjOn (fun k : ℕ => (k : ℝ) / p) (Finset.range p : Set ℕ) := by
  intro a _ b _ hab
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have := (div_left_inj' hp0).mp hab
  exact_mod_cast this

theorem continuous_lag (p i : ℕ) : Continuous (lag p i) := by
  unfold lag
  exact Polynomial.continuous _

theorem lag_node_self (p : ℕ) (hp : 1 ≤ p) {i : ℕ} (hi : i < p) : lag p i ((i : ℝ) / p) = 1 :=
  Lagrange.eval_basis_self (nodes_injOn p hp) (Finset.mem_range.mpr hi)

theorem lag_node_ne (p : ℕ) {i j : ℕ} (hij : i ≠ j) (hj : j < p) : lag p i ((j : ℝ) / p) = 0 :=
  Lagrange.eval_basis_of_ne (v := fun k : ℕ => (k : ℝ) / p) hij (Finset.mem_range.mpr hj)

/-- Interpolation at `p` nodes reproduces polynomials of degree `< p`. -/
theorem interp_exact (p : ℕ) (hp : 1 ≤ p) (Q : Polynomial ℝ) (hQ : Q.degree < p) (x : ℝ) :
    Q.eval x = ∑ i ∈ Finset.range p, lag p i x * Q.eval ((i : ℝ) / p) := by
  have h := Lagrange.eq_interpolate (s := Finset.range p) (v := fun k : ℕ => (k : ℝ) / p)
    (f := Q) (nodes_injOn p hp) (by simpa using hQ)
  calc Q.eval x
      = (Lagrange.interpolate (Finset.range p) (fun k : ℕ => (k : ℝ) / p)
          (fun i => Q.eval ((i : ℝ) / p))).eval x := congrArg (Polynomial.eval x) h
    _ = ∑ i ∈ Finset.range p, lag p i x * Q.eval ((i : ℝ) / p) := by
        rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [lag, mul_comm]

/-- A uniform bound for the Lagrange basis on `[0,1]`. -/
theorem exists_lag_bound (p : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i < p, ∀ s ∈ Icc (0 : ℝ) 1, |lag p i s| ≤ B := by
  have hcont : ContinuousOn (fun s : ℝ => ∑ i ∈ Finset.range p, |lag p i s|) (Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact continuous_finsetSum _ fun i _ => (continuous_lag p i).abs
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨B, (norm_nonneg _).trans (hB 0 h0), fun i hi s hs => ?_⟩
  have h1 := hB s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)] at h1
  exact (Finset.single_le_sum (f := fun i => |lag p i s|) (fun i _ => abs_nonneg _)
    (Finset.mem_range.mpr hi)).trans h1

/-! ### Smoothness along the segment -/

theorem holderNear_fderiv {d : ℕ} (q : ℕ) (β L : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : HolderNear S (q + 1) β L f) :
    HolderNear S q β L (fderiv ℝ f) := by
  obtain ⟨U, hSU, hU, hC, hH⟩ := hf
  refine ⟨U, hSU, hU, hC.fderiv_of_isOpen hU (by norm_cast), fun x hx y hy => ?_⟩
  have key : ‖iteratedFDeriv ℝ q (fderiv ℝ f) x - iteratedFDeriv ℝ q (fderiv ℝ f) y‖ =
      ‖iteratedFDeriv ℝ (q + 1) f x - iteratedFDeriv ℝ (q + 1) f y‖ := by
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
    simp only [Function.comp_apply]
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
  rw [key]
  exact hH x hx y hy

theorem taylorConst_nonneg' (j : ℕ) (β : ℝ) (hβ : 0 < β) : 0 ≤ taylorConst j β := by
  unfold taylorConst
  exact Finset.prod_nonneg fun i _ => by positivity

theorem taylorConst_le_one (j : ℕ) (β : ℝ) (hβ : 0 < β) : taylorConst j β ≤ 1 := by
  unfold taylorConst
  refine Finset.prod_le_one (fun i _ => by positivity) fun i hi => ?_
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
  exact inv_le_one_of_one_le₀ (by linarith)

theorem mem_segment_line {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : u + t • (v - u) ∈ segment ℝ u v := by
  rw [segment_eq_image']
  exact ⟨t, ⟨ht0, ht1⟩, rfl⟩

/-- **Taylor expansion of the directional derivative along the segment.** Around the point with
parameter `a`, the function `t ↦ Df(u + t(v-u))[v-u]` is a polynomial of degree `< p` in the
increment `τ`, up to an error `L ‖v-u‖^{p+β} τ^{p-1+β}`. -/
theorem line_taylor {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (β L : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hL : 0 ≤ L) (f : EuclideanSpace ℝ (Fin d) → ℝ) (u v : EuclideanSpace ℝ (Fin d))
    (hf : HolderNear (segment ℝ u v) p β L f) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ c : ℕ → ℝ, ∀ τ : ℝ, 0 ≤ τ → a + τ ≤ 1 →
      |fderiv ℝ f (u + (a + τ) • (v - u)) (v - u) - ∑ k ∈ Finset.range p, c k * τ ^ k|
        ≤ L * ‖v - u‖ ^ ((p : ℝ) + β) * τ ^ ((p : ℝ) - 1 + β) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hF := holderNear_fderiv q β L _ f hf
  set w := v - u with hw
  set cc := u + a • w with hcc
  refine ⟨fun k => ((k.factorial : ℝ))⁻¹ *
    (iteratedFDeriv ℝ k (fderiv ℝ f) cc (fun _ => w)) w, ?_⟩
  intro τ hτ0 hτ1
  have hpt : cc + τ • w = u + (a + τ) • w := by rw [hcc, add_smul, add_assoc]
  have h1 := HOTrap.lemma_A_3 q β L hβ0 hβ1 hL (segment ℝ u v) (convex_segment u v)
    (fderiv ℝ f) hF cc (mem_segment_line u v ha0 ha1) 0 (Nat.zero_le _) (τ • w)
    (by rw [hpt]; exact mem_segment_line u v (by linarith) hτ1)
  rw [norm_iteratedFDeriv_zero] at h1
  simp only [Nat.sub_zero] at h1
  have h2 : |(fderiv ℝ f (cc + τ • w) - taylorPoly (fderiv ℝ f) q cc (cc + τ • w)) w| ≤
      ‖fderiv ℝ f (cc + τ • w) - taylorPoly (fderiv ℝ f) q cc (cc + τ • w)‖ * ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact ContinuousLinearMap.le_opNorm _ _
  have h3 : (taylorPoly (fderiv ℝ f) q cc (cc + τ • w)) w =
      ∑ k ∈ Finset.range (q + 1), ((k.factorial : ℝ))⁻¹ *
        (iteratedFDeriv ℝ k (fderiv ℝ f) cc (fun _ => w)) w * τ ^ k := by
    unfold taylorPoly
    simp only [add_sub_cancel_left]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : iteratedFDeriv ℝ k (fderiv ℝ f) cc (fun _ => τ • w) =
        τ ^ k • iteratedFDeriv ℝ k (fderiv ℝ f) cc (fun _ => w) := by
      rw [ContinuousMultilinearMap.map_smul_univ]
      simp
    rw [hk]
    simp only [smul_apply, smul_eq_mul]
    ring
  have h4 : ‖τ • w‖ ^ ((q : ℝ) + β) * ‖w‖ = ‖w‖ ^ (((q + 1 : ℕ) : ℝ) + β) *
      τ ^ (((q + 1 : ℕ) : ℝ) - 1 + β) := by
    rw [norm_smul, Real.norm_of_nonneg hτ0, Real.mul_rpow hτ0 (norm_nonneg w)]
    have e1 : ((q + 1 : ℕ) : ℝ) + β = ((q : ℝ) + β) + 1 := by push_cast; ring
    have e2 : ((q + 1 : ℕ) : ℝ) - 1 + β = (q : ℝ) + β := by push_cast; ring
    rw [e1, e2, Real.rpow_add_one' (norm_nonneg w) (by positivity)]
    ring
  have hT0 := taylorConst_nonneg' q β hβ0
  have hT1 := taylorConst_le_one q β hβ0
  have hrp : 0 ≤ ‖τ • w‖ ^ ((q : ℝ) + β) := Real.rpow_nonneg (norm_nonneg _) _
  calc |fderiv ℝ f (u + (a + τ) • w) w - ∑ k ∈ Finset.range (q + 1),
          ((k.factorial : ℝ))⁻¹ * (iteratedFDeriv ℝ k (fderiv ℝ f) cc (fun _ => w)) w * τ ^ k|
      = |(fderiv ℝ f (cc + τ • w) - taylorPoly (fderiv ℝ f) q cc (cc + τ • w)) w| := by
        rw [sub_apply, h3, hpt]
    _ ≤ ‖fderiv ℝ f (cc + τ • w) - taylorPoly (fderiv ℝ f) q cc (cc + τ • w)‖ * ‖w‖ := h2
    _ ≤ (taylorConst q β * L * ‖τ • w‖ ^ ((q : ℝ) + β)) * ‖w‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
    _ ≤ (1 * L * ‖τ • w‖ ^ ((q : ℝ) + β)) * ‖w‖ := by gcongr
    _ = L * ‖w‖ ^ (((q + 1 : ℕ) : ℝ) + β) * τ ^ (((q + 1 : ℕ) : ℝ) - 1 + β) := by
        rw [one_mul, mul_assoc, h4, mul_assoc]

/-- Continuity and differentiability along the segment. -/
theorem line_contDeriv {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (β L : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (u v : EuclideanSpace ℝ (Fin d))
    (hf : HolderNear (segment ℝ u v) p β L f) :
    ContinuousOn (fun t : ℝ => fderiv ℝ f (u + t • (v - u)) (v - u)) (Icc 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (u + s • (v - u)))
      (fderiv ℝ f (u + t • (v - u)) (v - u)) t := by
  obtain ⟨U, hSU, hU, hC, -⟩ := hf
  have hp' : (1 : WithTop ℕ∞) ≤ (p : WithTop ℕ∞) := by exact_mod_cast hp
  have hmaps : MapsTo (fun t : ℝ => u + t • (v - u)) (Icc 0 1) U := fun t ht =>
    hSU (mem_segment_line u v ht.1 ht.2)
  constructor
  · have h1 : ContinuousOn (fderiv ℝ f) U := hC.continuousOn_fderiv_of_isOpen hU hp'
    have h2 : ContinuousOn (fun t : ℝ => fderiv ℝ f (u + t • (v - u))) (Icc 0 1) :=
      h1.comp (by fun_prop) hmaps
    exact h2.clm_apply continuousOn_const
  · intro t ht
    have hdiff : DifferentiableAt ℝ f (u + t • (v - u)) :=
      (hC.differentiableOn (by exact_mod_cast (show p ≠ 0 by omega))).differentiableAt
        (hU.mem_nhds (hmaps ht))
    have hline : HasDerivAt (fun s : ℝ => u + s • (v - u)) (v - u) t := by
      simpa using ((hasDerivAt_id t).smul_const (v - u)).const_add u
    exact hdiff.hasFDerivAt.comp_hasDerivAt t hline

/-- **The fundamental theorem of calculus on one panel** `[a, a + h] ⊆ [0,1]`. -/
theorem panel_ftc {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (β L : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (u v : EuclideanSpace ℝ (Fin d))
    (hf : HolderNear (segment ℝ u v) p β L f) (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hah : a + h ≤ 1) :
    h * ∫ s in (0 : ℝ)..1, fderiv ℝ f (u + (a + h * s) • (v - u)) (v - u)
      = f (u + (a + h) • (v - u)) - f (u + a • (v - u)) := by
  obtain ⟨hcont, hder⟩ := line_contDeriv p hp β L f u v hf
  have hmaps : MapsTo (fun s : ℝ => a + h * s) (Icc 0 1) (Icc 0 1) := by
    intro s hs
    exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (u + (a + h * s) • (v - u)))
      (h * fderiv ℝ f (u + (a + h * s) • (v - u)) (v - u)) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have h1 := hder (a + h * s) (hmaps hs)
    have h2 : HasDerivAt (fun s : ℝ => a + h * s) h s := by
      simpa using ((hasDerivAt_id s).const_mul h).const_add a
    have h3 := HasDerivAt.comp s h1 h2
    rw [mul_comm] at h3
    exact h3
  have hint : IntervalIntegrable
      (fun s => h * fderiv ℝ f (u + (a + h * s) • (v - u)) (v - u)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (hcont.comp (by fun_prop) hmaps)
  have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [intervalIntegral.integral_const_mul] at h5
  simpa using h5

/-- **Interpolation residual on one panel.** -/
theorem residual_bound_gen {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (β L : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hL : 0 ≤ L) (B : ℝ) (hB : ∀ i < p, ∀ s ∈ Icc (0 : ℝ) 1, |lag p i s| ≤ B)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (u v : EuclideanSpace ℝ (Fin d))
    (hf : HolderNear (segment ℝ u v) p β L f) (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hah : a + h ≤ 1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    |fderiv ℝ f (u + (a + h * s) • (v - u)) (v - u) -
        ∑ i ∈ Finset.range p,
          lag p i s * fderiv ℝ f (u + (a + h * ((i : ℝ) / p)) • (v - u)) (v - u)|
      ≤ (1 + B * ∑ i ∈ Finset.range p, (i : ℝ)) * (L * ‖v - u‖ ^ ((p : ℝ) + β)) *
          h ^ ((p : ℝ) - 1 + β) := by
  obtain ⟨c, hc⟩ := line_taylor p hp β L hβ0 hβ1 hL f u v hf a ha (by linarith)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by omega) 0 ⟨le_rfl, zero_le_one⟩)
  set M := L * ‖v - u‖ ^ ((p : ℝ) + β) with hM
  have hM0 : 0 ≤ M := by positivity
  set e := (p : ℝ) - 1 + β with he
  have he0 : 0 < e := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  set g : ℝ → ℝ := fun x => fderiv ℝ f (u + (a + h * x) • (v - u)) (v - u) with hg
  let Q : Polynomial ℝ :=
    ∑ k ∈ Finset.range p, Polynomial.C (c k * h ^ k) * Polynomial.X ^ k
  have hQeval : ∀ x, Q.eval x = ∑ k ∈ Finset.range p, c k * (h * x) ^ k := by
    intro x
    simp [Q, Polynomial.eval_finsetSum, mul_pow, mul_assoc]
  have hQdeg : Q.degree < p := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe p)]
    intro k hk
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    rw [Nat.cast_withBot]
    exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk)
  have hr : ∀ x ∈ Icc (0 : ℝ) 1, |g x - Q.eval x| ≤ M * (h * x) ^ e := by
    intro x hx
    rw [hQeval]
    exact hc (h * x) (mul_nonneg hh hx.1) (by nlinarith [hx.1, hx.2])
  have hhe : 0 ≤ h ^ e := Real.rpow_nonneg hh _
  have hr' : ∀ x ∈ Icc (0 : ℝ) 1, |g x - Q.eval x| ≤ M * h ^ e := by
    intro x hx
    refine (hr x hx).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    exact Real.rpow_le_rpow (mul_nonneg hh hx.1) (by nlinarith [hx.1, hx.2]) he0.le
  have hinterp := interp_exact p hp Q hQdeg s
  have hsplit : g s - ∑ i ∈ Finset.range p, lag p i s * g ((i : ℝ) / p)
      = (g s - Q.eval s) -
        ∑ i ∈ Finset.range p, lag p i s * (g ((i : ℝ) / p) - Q.eval ((i : ℝ) / p)) := by
    rw [hinterp]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hterm : ∀ i ∈ Finset.range p,
      |lag p i s * (g ((i : ℝ) / p) - Q.eval ((i : ℝ) / p))| ≤ B * (i : ℝ) * (M * h ^ e) := by
    intro i hi
    have hip : i < p := Finset.mem_range.mp hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      have h00 := hr 0 ⟨le_rfl, zero_le_one⟩
      rw [mul_zero, Real.zero_rpow he0.ne', mul_zero] at h00
      have : g ((0 : ℕ) / (p : ℝ)) - Q.eval (((0 : ℕ) : ℝ) / p) = 0 := by
        simpa using abs_nonpos_iff.mp h00
      rw [this]
      simp
    · have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
      have hmem : (i : ℝ) / p ∈ Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_one hp0]
        exact_mod_cast hip.le
      have h1 := hr' _ hmem
      have h2 := hB i hip s hs
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hpos
      rw [abs_mul]
      calc |lag p i s| * |g ((i : ℝ) / p) - Q.eval ((i : ℝ) / p)|
          ≤ B * (M * h ^ e) := mul_le_mul h2 h1 (abs_nonneg _) hB0
        _ ≤ B * (i : ℝ) * (M * h ^ e) := by
            have : 0 ≤ B * (M * h ^ e) := by positivity
            nlinarith
  change |g s - ∑ i ∈ Finset.range p, lag p i s * g ((i : ℝ) / p)| ≤ _
  rw [hsplit]
  calc |(g s - Q.eval s) -
        ∑ i ∈ Finset.range p, lag p i s * (g ((i : ℝ) / p) - Q.eval ((i : ℝ) / p))|
      ≤ |g s - Q.eval s| +
        |∑ i ∈ Finset.range p, lag p i s * (g ((i : ℝ) / p) - Q.eval ((i : ℝ) / p))| :=
        abs_sub _ _
    _ ≤ M * h ^ e + ∑ i ∈ Finset.range p, B * (i : ℝ) * (M * h ^ e) :=
        add_le_add (hr' s hs) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm))
    _ = (1 + B * ∑ i ∈ Finset.range p, (i : ℝ)) * M * h ^ e := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring

end HOTrap.LineQuad

namespace HOTrap.LineQuad

open Set

/-! ### The estimator in closed form -/

/-- The directional derivative of an oracle field along the segment. -/
noncomputable def gline {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  inner ℝ (G (u + t • (v - u))) (v - u)

theorem gline_gradient {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    gline (gradient f) u v t = fderiv ℝ f (u + t • (v - u)) (v - u) := by
  unfold gline gradient
  exact InnerProductSpace.toDual_symm_apply

/-- The interpolation residual on panel `j` of `n`, in the local variable `s ∈ [0,1]`. -/
noncomputable def res {d : ℕ} (p : ℕ) (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) (n j : ℕ) (s : ℝ) : ℝ :=
  gline G u v ((j : ℝ) / n + 1 / (n : ℝ) * s) -
    ∑ i ∈ Finset.range p, lag p i s * gline G u v ((j : ℝ) / n + 1 / (n : ℝ) * ((i : ℝ) / p))

/-- The value of the composite rule with `n` panels and offsets `ζ`. -/
noncomputable def ruleVal {d : ℕ} (p : ℕ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ζ : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, 1 / (n : ℝ) *
    (∑ i ∈ Finset.range p, (wt p i - lag p i (ζ j)) *
        gline G u v ((j : ℝ) / n + 1 / (n : ℝ) * ((i : ℝ) / p))
      + gline G u v ((j : ℝ) / n + 1 / (n : ℝ) * ζ j))

/-- The constant of the rule. -/
noncomputable def Kc (p : ℕ) (B : ℝ) : ℝ := 1 + B * ∑ i ∈ Finset.range p, (i : ℝ)

theorem Kc_ge_one (p : ℕ) (B : ℝ) (hB : 0 ≤ B) : 1 ≤ Kc p B := by
  unfold Kc
  have : 0 ≤ ∑ i ∈ Finset.range p, (i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg i
  nlinarith [mul_nonneg hB this]

theorem Kc_rpow_le (p : ℕ) (hp : 1 ≤ p) (B : ℝ) (hB : 0 ≤ B) (β ν : ℝ) (hβ0 : 0 < β)
    (hν : ν = (p : ℝ) + β) : Kc p B ^ (1 / (ν - 1)) ≤ Kc p B := by
  rcases Nat.lt_or_ge p 2 with h | h
  · have hp1 : p = 1 := by omega
    subst hp1
    simp [Kc]
  · have hK := Kc_ge_one p B hB
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast h
    have he : 1 ≤ ν - 1 := by rw [hν]; linarith
    have h1 : 1 / (ν - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact he
    calc Kc p B ^ (1 / (ν - 1)) ≤ Kc p B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK h1
      _ = Kc p B := Real.rpow_one _

theorem panel_param {n j : ℕ} (hj : j < n) :
    0 ≤ (j : ℝ) / n ∧ 0 ≤ 1 / (n : ℝ) ∧ (j : ℝ) / n + 1 / (n : ℝ) ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hj)
  refine ⟨by positivity, by positivity, ?_⟩
  rw [← add_div, div_le_one hn]
  exact_mod_cast hj

/-- The residual bound on every panel. -/
theorem res_bound {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (β L ν : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hL : 0 ≤ L) (hν : ν = (p : ℝ) + β) (B : ℝ)
    (hB : ∀ i < p, ∀ s ∈ Icc (0 : ℝ) 1, |lag p i s| ≤ B)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (u v : EuclideanSpace ℝ (Fin d))
    (hf : HolderNear (segment ℝ u v) p β L f) {n j : ℕ} (hj : j < n) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    |res p (gradient f) u v n j s| ≤ Kc p B * (L * ‖v - u‖ ^ ν) * (1 / (n : ℝ)) ^ (ν - 1) := by
  obtain ⟨h1, h2, h3⟩ := panel_param hj
  have key := residual_bound_gen p hp β L hβ0 hβ1 hL B hB f u v hf _ _ h1 h2 h3 s hs
  have e1 : ν - 1 = (p : ℝ) - 1 + β := by rw [hν]; ring
  rw [e1, hν]
  unfold res Kc
  simp only [gline_gradient]
  exact key

/-- The algebraic identity on one panel. -/
theorem panel_identity_gen {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (β L : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (u v : EuclideanSpace ℝ (Fin d))
    (hf : HolderNear (segment ℝ u v) p β L f) (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hah : a + h ≤ 1) (ζ : ℝ) :
    h * (∑ i ∈ Finset.range p, (wt p i - lag p i ζ) *
          fderiv ℝ f (u + (a + h * ((i : ℝ) / p)) • (v - u)) (v - u)
        + fderiv ℝ f (u + (a + h * ζ) • (v - u)) (v - u))
      = (f (u + (a + h) • (v - u)) - f (u + a • (v - u))) +
        h * ((fderiv ℝ f (u + (a + h * ζ) • (v - u)) (v - u) -
              ∑ i ∈ Finset.range p, lag p i ζ *
                fderiv ℝ f (u + (a + h * ((i : ℝ) / p)) • (v - u)) (v - u))
          - ∫ s in (0 : ℝ)..1, (fderiv ℝ f (u + (a + h * s) • (v - u)) (v - u) -
              ∑ i ∈ Finset.range p, lag p i s *
                fderiv ℝ f (u + (a + h * ((i : ℝ) / p)) • (v - u)) (v - u))) := by
  have hftc := panel_ftc p hp β L f u v hf a h ha hh hah
  obtain ⟨hcont, -⟩ := line_contDeriv p hp β L f u v hf
  have hmaps : MapsTo (fun s : ℝ => a + h * s) (Icc 0 1) (Icc 0 1) := by
    intro s hs
    exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  set g : ℝ → ℝ := fun x => fderiv ℝ f (u + (a + h * x) • (v - u)) (v - u) with hg
  change h * (∑ i ∈ Finset.range p, (wt p i - lag p i ζ) * g ((i : ℝ) / p) + g ζ)
      = (f (u + (a + h) • (v - u)) - f (u + a • (v - u))) +
        h * ((g ζ - ∑ i ∈ Finset.range p, lag p i ζ * g ((i : ℝ) / p))
          - ∫ s in (0 : ℝ)..1, (g s - ∑ i ∈ Finset.range p, lag p i s * g ((i : ℝ) / p)))
  have hftc' : h * ∫ s in (0 : ℝ)..1, g s =
      f (u + (a + h) • (v - u)) - f (u + a • (v - u)) := hftc
  have hint_g : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hcont.comp (by fun_prop) hmaps
  have hint_l : ∀ i ∈ Finset.range p,
      IntervalIntegrable (fun s => lag p i s * g ((i : ℝ) / p)) volume 0 1 :=
    fun i _ => ((continuous_lag p i).mul continuous_const).intervalIntegrable _ _
  have hint_s : IntervalIntegrable
      (fun s => ∑ i ∈ Finset.range p, lag p i s * g ((i : ℝ) / p)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun i _ => (continuous_lag p i).mul continuous_const
  have hI : ∫ s in (0 : ℝ)..1, (g s - ∑ i ∈ Finset.range p, lag p i s * g ((i : ℝ) / p))
      = (∫ s in (0 : ℝ)..1, g s) - ∑ i ∈ Finset.range p, wt p i * g ((i : ℝ) / p) := by
    rw [intervalIntegral.integral_sub hint_g hint_s, intervalIntegral.integral_finsetSum hint_l]
    simp only [intervalIntegral.integral_mul_const, wt]
  rw [hI, ← hftc']
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- **The estimator identity**: the rule equals the exact increment plus the centred residuals. -/
theorem global_identity {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (β L : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (u v : EuclideanSpace ℝ (Fin d))
    (hf : HolderNear (segment ℝ u v) p β L f) (n : ℕ) (hn : 1 ≤ n) (ζ : ℕ → ℝ) :
    ruleVal p (gradient f) u v n ζ = (f v - f u) +
      ∑ j ∈ Finset.range n, 1 / (n : ℝ) *
        (res p (gradient f) u v n j (ζ j) - ∫ s in (0 : ℝ)..1, res p (gradient f) u v n j s) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hpan : ∀ j ∈ Finset.range n, 1 / (n : ℝ) *
      (∑ i ∈ Finset.range p, (wt p i - lag p i (ζ j)) *
          gline (gradient f) u v ((j : ℝ) / n + 1 / (n : ℝ) * ((i : ℝ) / p))
        + gline (gradient f) u v ((j : ℝ) / n + 1 / (n : ℝ) * ζ j))
      = (f (u + (((j + 1 : ℕ) : ℝ) / n) • (v - u)) - f (u + ((j : ℝ) / n) • (v - u))) +
        1 / (n : ℝ) * (res p (gradient f) u v n j (ζ j) -
          ∫ s in (0 : ℝ)..1, res p (gradient f) u v n j s) := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := panel_param (Finset.mem_range.mp hj)
    have key := panel_identity_gen p hp β L f u v hf _ _ h1 h2 h3 (ζ j)
    have hcast : (((j + 1 : ℕ) : ℝ) / n) = (j : ℝ) / n + 1 / (n : ℝ) := by
      push_cast
      ring
    rw [hcast]
    unfold res
    simp only [gline_gradient]
    exact key
  unfold ruleVal
  rw [Finset.sum_congr rfl hpan, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun j : ℕ => f (u + ((j : ℝ) / n) • (v - u)))]
  congr 1
  simp [div_self hn0]

theorem res_zero {d : ℕ} (p : ℕ) (hp : 1 ≤ p)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) (n j : ℕ) : res p G u v n j 0 = 0 := by
  unfold res
  rw [Finset.sum_eq_single 0]
  · have h := lag_node_self p hp (i := 0) (by omega)
    simp only [Nat.cast_zero, zero_div] at h
    simp [h]
  · intro i _ hne
    have h := lag_node_ne p (i := i) (j := 0) hne (by omega)
    simp only [Nat.cast_zero, zero_div] at h
    simp [h]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- **Deterministic error**: with all offsets at the left endpoint the rule is the composite
interpolatory quadrature, with error at most `K M n^{-(ν-1)}`. -/
theorem det_error {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (β L ν : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hL : 0 ≤ L) (hν : ν = (p : ℝ) + β) (B : ℝ)
    (hB : ∀ i < p, ∀ s ∈ Icc (0 : ℝ) 1, |lag p i s| ≤ B)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (u v : EuclideanSpace ℝ (Fin d))
    (hf : HolderNear (segment ℝ u v) p β L f) (n : ℕ) (hn : 1 ≤ n) :
    |ruleVal p (gradient f) u v n (fun _ => 0) - (f v - f u)| ≤
      Kc p B * (L * ‖v - u‖ ^ ν) * (1 / (n : ℝ)) ^ (ν - 1) := by
  rw [global_identity p hp β L f u v hf n hn]
  set D := Kc p B * (L * ‖v - u‖ ^ ν) * (1 / (n : ℝ)) ^ (ν - 1) with hD
  have hn0 : (0 : ℝ) < n := by positivity
  have hterm : ∀ j ∈ Finset.range n, |1 / (n : ℝ) * (res p (gradient f) u v n j 0 -
      ∫ s in (0 : ℝ)..1, res p (gradient f) u v n j s)| ≤ 1 / (n : ℝ) * D := by
    intro j hj
    rw [res_zero p hp, zero_sub, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := D) (f := fun s => res p (gradient f) u v n j s) (fun x hx => by
        rw [uIoc_of_le zero_le_one] at hx
        rw [Real.norm_eq_abs]
        exact res_bound p hp β L ν hβ0 hβ1 hL hν B hB f u v hf (Finset.mem_range.mp hj) x
          ⟨hx.1.le, hx.2⟩)
    simpa using h1
  calc |f v - f u + ∑ j ∈ Finset.range n, 1 / (n : ℝ) * (res p (gradient f) u v n j 0 -
          ∫ s in (0 : ℝ)..1, res p (gradient f) u v n j s) - (f v - f u)|
      = |∑ j ∈ Finset.range n, 1 / (n : ℝ) * (res p (gradient f) u v n j 0 -
          ∫ s in (0 : ℝ)..1, res p (gradient f) u v n j s)| := by rw [add_sub_cancel_left]
    _ ≤ ∑ j ∈ Finset.range n, 1 / (n : ℝ) * D :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = D := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-! ### The rule -/

section Rule

variable (d p : ℕ) {Θ : Type}

open Classical in
/-- Number of queries: `p + 1` per panel, and none when the endpoints coincide. -/
noncomputable def coreCount
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Θ → ℕ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Θ → ℕ :=
  fun u v θ => if u = v then 0 else (p + 1) * n u v θ

/-- Query points: on panel `j` the `p` interpolation nodes and one extra node with offset
`ζ θ j`. -/
noncomputable def coreNode
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Θ → ℕ) (ζ : Θ → ℕ → ℝ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Θ → ℕ → EuclideanSpace ℝ (Fin d) :=
  fun u v θ k => u + (((k / (p + 1) : ℕ) : ℝ) / (n u v θ : ℝ) + 1 / (n u v θ : ℝ) *
      (if k % (p + 1) < p then ((k % (p + 1) : ℕ) : ℝ) / p else ζ θ (k / (p + 1)))) • (v - u)

/-- The estimate: quadrature of the interpolant plus the residual at the extra node. -/
noncomputable def coreEst
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Θ → ℕ) (ζ : Θ → ℕ → ℝ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Θ →
      (ℕ → EuclideanSpace ℝ (Fin d)) → ℝ :=
  fun u v θ a => ∑ j ∈ Finset.range (n u v θ), 1 / (n u v θ : ℝ) *
      (∑ i ∈ Finset.range p, (wt p i - lag p i (ζ θ j)) *
          inner ℝ (a ((p + 1) * j + i)) (v - u)
        + inner ℝ (a ((p + 1) * j + p)) (v - u))

/-- The composite rule with panel count `n` and offsets `ζ`. -/
noncomputable def coreRule
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Θ → ℕ) (ζ : Θ → ℕ → ℝ) :
    LineRule d Θ :=
  ⟨coreCount d p n, coreNode d p n ζ, coreEst d p n ζ⟩

variable {d p}

theorem core_ans (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Θ → ℕ)
    (ζ : Θ → ℕ → ℝ) (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) (θ : Θ) {j i : ℕ} (hj : j < n u v θ) (hi : i ≤ p) :
    inner ℝ (if (p + 1) * j + i < coreCount d p n u v θ then
        G (coreNode d p n ζ u v θ ((p + 1) * j + i)) else 0) (v - u)
      = gline G u v ((j : ℝ) / (n u v θ : ℝ) + 1 / (n u v θ : ℝ) *
          (if i < p then (i : ℝ) / p else ζ θ j)) := by
  have hdiv : ((p + 1) * j + i) / (p + 1) = j := by
    rw [Nat.mul_add_div (Nat.succ_pos p), Nat.div_eq_of_lt (by omega), add_zero]
  have hmod : ((p + 1) * j + i) % (p + 1) = i := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  by_cases huv : u = v
  · subst huv
    simp [gline]
  · have hlt : (p + 1) * j + i < (p + 1) * n u v θ := by
      calc (p + 1) * j + i < (p + 1) * j + (p + 1) := by omega
        _ = (p + 1) * (j + 1) := by ring
        _ ≤ (p + 1) * n u v θ := Nat.mul_le_mul_left _ hj
    unfold coreCount
    rw [if_neg huv, if_pos hlt]
    unfold coreNode gline
    rw [hdiv, hmod]

/-- The estimate of the rule on an oracle field is the closed form `ruleVal`. -/
theorem coreRule_estimate (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Θ → ℕ)
    (ζ : Θ → ℕ → ℝ) (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) (θ : Θ) :
    (coreRule d p n ζ).estimate G u v θ = ruleVal p G u v (n u v θ) (ζ θ) := by
  unfold LineRule.estimate ruleVal
  change ∑ j ∈ Finset.range (n u v θ), 1 / (n u v θ : ℝ) *
      (∑ i ∈ Finset.range p, (wt p i - lag p i (ζ θ j)) *
          inner ℝ (if (p + 1) * j + i < coreCount d p n u v θ then
            G (coreNode d p n ζ u v θ ((p + 1) * j + i)) else 0) (v - u)
        + inner ℝ (if (p + 1) * j + p < coreCount d p n u v θ then
            G (coreNode d p n ζ u v θ ((p + 1) * j + p)) else 0) (v - u)) = _
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn := Finset.mem_range.mp hj
  rw [core_ans n ζ G u v θ hjn le_rfl, if_neg (lt_irrefl p)]
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  have hip := Finset.mem_range.mp hi
  rw [core_ans n ζ G u v θ hjn hip.le, if_pos hip]

theorem coreRule_count_le (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Θ → ℕ)
    (ζ : Θ → ℕ → ℝ) (u v : EuclideanSpace ℝ (Fin d)) (θ : Θ) :
    ((coreRule d p n ζ).count u v θ : ℝ) ≤ ((p : ℝ) + 1) * (n u v θ : ℝ) := by
  change ((coreCount d p n u v θ : ℕ) : ℝ) ≤ _
  unfold coreCount
  split_ifs
  · simp only [Nat.cast_zero]
    positivity
  · push_cast
    exact le_rfl

theorem coreRule_count_self (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Θ → ℕ)
    (ζ : Θ → ℕ → ℝ) (u : EuclideanSpace ℝ (Fin d)) (θ : Θ) :
    (coreRule d p n ζ).count u u θ = 0 := by
  change coreCount d p n u u θ = 0
  unfold coreCount
  simp

theorem coreRule_est_self (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Θ → ℕ)
    (ζ : Θ → ℕ → ℝ) (u : EuclideanSpace ℝ (Fin d)) (θ : Θ)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) : (coreRule d p n ζ).est u u θ a = 0 := by
  change coreEst d p n ζ u u θ a = 0
  unfold coreEst
  simp

theorem coreRule_node_mem (hp : 1 ≤ p)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Θ → ℕ)
    (ζ : Θ → ℕ → ℝ) (u v : EuclideanSpace ℝ (Fin d)) (θ : Θ) (k : ℕ)
    (hζ : ∀ j, ζ θ j ∈ Icc (0 : ℝ) 1) (hk : k < (coreRule d p n ζ).count u v θ) :
    (coreRule d p n ζ).node u v θ k ∈ segment ℝ u v := by
  change k < coreCount d p n u v θ at hk
  change coreNode d p n ζ u v θ k ∈ _
  unfold coreCount at hk
  split_ifs at hk with huv
  · omega
  have hj : k / (p + 1) < n u v θ := Nat.div_lt_of_lt_mul hk
  obtain ⟨h1, h2, h3⟩ := panel_param hj
  unfold coreNode
  have hfrac : (if k % (p + 1) < p then ((k % (p + 1) : ℕ) : ℝ) / p
      else ζ θ (k / (p + 1))) ∈ Icc (0 : ℝ) 1 := by
    split_ifs with hlt
    · have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hp0]
      exact_mod_cast hlt.le
    · exact hζ _
  refine mem_segment_line u v ?_ ?_
  · have := mul_nonneg h2 hfrac.1
    linarith
  · have := mul_le_mul_of_nonneg_left hfrac.2 h2
    linarith

theorem measurable_sum_range {α : Type*} [MeasurableSpace α] {N : α → ℕ} {F : ℕ → α → ℝ}
    (hN : Measurable N) (hF : ∀ k, Measurable (F k)) :
    Measurable (fun q => ∑ k ∈ Finset.range (N q), F k q) := by
  have h1 : Measurable (fun x : α × ℕ => ∑ k ∈ Finset.range x.2, F k x.1) := by
    refine measurable_from_prod_countable_left fun m => ?_
    exact Finset.measurable_sum (Finset.range m) fun k _ => hF k
  exact h1.comp (measurable_id.prodMk hN)

/-- The rule is jointly measurable as soon as the panel count and the offsets are. -/
theorem coreRule_isMeasurable [MeasurableSpace Θ]
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Θ → ℕ) (ζ : Θ → ℕ → ℝ)
    (hn : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Θ =>
      n q.1 q.2.1 q.2.2))
    (hζ : ∀ j, Measurable (fun θ => ζ θ j)) : (coreRule d p n ζ).IsMeasurable := by
  have hnr : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Θ =>
      (n q.1 q.2.1 q.2.2 : ℝ)) := measurable_from_top.comp hn
  refine ⟨?_, fun k => ?_, ?_⟩
  · change Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Θ =>
      coreCount d p n q.1 q.2.1 q.2.2)
    unfold coreCount
    refine Measurable.ite ?_ measurable_const ?_
    · exact measurableSet_eq_fun measurable_fst (measurable_fst.comp measurable_snd)
    · exact (measurable_from_top (f := fun m : ℕ => (p + 1) * m)).comp hn
  · change Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Θ =>
      coreNode d p n ζ q.1 q.2.1 q.2.2 k)
    unfold coreNode
    have hz : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Θ =>
        (if k % (p + 1) < p then ((k % (p + 1) : ℕ) : ℝ) / p else ζ q.2.2 (k / (p + 1)))) := by
      split_ifs
      · exact measurable_const
      · exact (hζ _).comp (measurable_snd.comp measurable_snd)
    exact measurable_fst.add (((measurable_const.div hnr).add
      ((measurable_const.div hnr).mul hz)).smul
        ((measurable_fst.comp measurable_snd).sub measurable_fst))
  · change Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Θ) ×
        (ℕ → EuclideanSpace ℝ (Fin d)) => coreEst d p n ζ q.1.1 q.1.2.1 q.1.2.2 q.2)
    unfold coreEst
    have hw : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Θ) ×
        (ℕ → EuclideanSpace ℝ (Fin d)) => q.1.2.1 - q.1.1) :=
      ((measurable_fst.comp measurable_snd).comp measurable_fst).sub
        (measurable_fst.comp measurable_fst)
    have ha : ∀ k, Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Θ) ×
        (ℕ → EuclideanSpace ℝ (Fin d)) => q.2 k) :=
      fun k => (measurable_pi_apply k).comp measurable_snd
    refine measurable_sum_range (hn.comp measurable_fst) fun j => ?_
    refine ((measurable_const.div (hnr.comp measurable_fst))).mul ?_
    refine (Finset.measurable_sum _ fun i _ => ?_).add ((ha _).inner hw)
    refine (measurable_const.sub ?_).mul ((ha _).inner hw)
    exact (continuous_lag p i).measurable.comp
      ((hζ j).comp ((measurable_snd.comp measurable_snd).comp measurable_fst))

end Rule

end HOTrap.LineQuad

namespace HOTrap.LineQuad

open Set

/-! ### Panel counts -/

theorem ceil_spec (y e : ℝ) (hy : 0 ≤ y) (he : 0 < e) :
    y ≤ ((max 1 ⌈y ^ (1 / e)⌉₊ : ℕ) : ℝ) ^ e ∧
      ((max 1 ⌈y ^ (1 / e)⌉₊ : ℕ) : ℝ) ≤ 1 + y ^ (1 / e) ∧ 1 ≤ max 1 ⌈y ^ (1 / e)⌉₊ := by
  have hr0 : 0 ≤ y ^ (1 / e) := Real.rpow_nonneg hy _
  have h1 : y ^ (1 / e) ≤ ((max 1 ⌈y ^ (1 / e)⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈y ^ (1 / e)⌉₊)
  refine ⟨?_, ?_, le_max_left _ _⟩
  · have h2 : y = (y ^ (1 / e)) ^ e := by
      rw [← Real.rpow_mul hy, one_div_mul_cancel he.ne', Real.rpow_one]
    calc y = (y ^ (1 / e)) ^ e := h2
      _ ≤ ((max 1 ⌈y ^ (1 / e)⌉₊ : ℕ) : ℝ) ^ e := Real.rpow_le_rpow hr0 h1 he.le
  · rcases le_total ⌈y ^ (1 / e)⌉₊ 1 with h | h
    · rw [max_eq_left h]
      simpa using hr0
    · rw [max_eq_right h]
      exact (Nat.ceil_lt_add_one hr0).le.trans (by linarith)

/-- Number of panels of the deterministic rule. -/
noncomputable def nDet {d : ℕ} (K L ν : ℝ) (u v : EuclideanSpace ℝ (Fin d)) (ε₀ : ℝ) : ℕ :=
  max 1 ⌈(K * (L * ‖v - u‖ ^ ν / ε₀)) ^ (1 / (ν - 1))⌉₊

/-- Number of panels of the randomized rule. -/
noncomputable def nRand0 {d : ℕ} (K L ν : ℝ) (u v : EuclideanSpace ℝ (Fin d)) (ε₀ ϑ : ℝ) : ℕ :=
  max 1 ⌈(2 * K ^ 2 * (L * ‖v - u‖ ^ ν / ε₀) ^ 2 * Real.log (2 / ϑ)) ^ (1 / (2 * ν - 1))⌉₊

/-- Number of panels of the randomized rule, as a function of the parameter triple. -/
noncomputable def nRand {d : ℕ} (K L ν : ℝ) (u v : EuclideanSpace ℝ (Fin d))
    (θ : ℝ × ℝ × (ℕ → unitInterval)) : ℕ :=
  nRand0 K L ν u v θ.1 θ.2.1

theorem nDet_pos {d : ℕ} (K L ν : ℝ) (u v : EuclideanSpace ℝ (Fin d)) (ε₀ : ℝ) :
    1 ≤ nDet K L ν u v ε₀ := le_max_left _ _

theorem nRand0_pos {d : ℕ} (K L ν : ℝ) (u v : EuclideanSpace ℝ (Fin d)) (ε₀ ϑ : ℝ) :
    1 ≤ nRand0 K L ν u v ε₀ ϑ := le_max_left _ _

theorem nDet_suff {d : ℕ} (K L ν : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hν : 1 < ν)
    (u v : EuclideanSpace ℝ (Fin d)) (ε₀ : ℝ) (hε : 0 < ε₀) :
    K * (L * ‖v - u‖ ^ ν) * (1 / (nDet K L ν u v ε₀ : ℝ)) ^ (ν - 1) ≤ ε₀ := by
  have hx : 0 ≤ L * ‖v - u‖ ^ ν / ε₀ := by positivity
  have h1 : K * (L * ‖v - u‖ ^ ν / ε₀) ≤ (nDet K L ν u v ε₀ : ℝ) ^ (ν - 1) :=
    (ceil_spec (K * (L * ‖v - u‖ ^ ν / ε₀)) (ν - 1) (mul_nonneg hK hx) (by linarith)).1
  have hn : (0 : ℝ) < (nDet K L ν u v ε₀ : ℝ) := by exact_mod_cast nDet_pos K L ν u v ε₀
  have hpow : 0 < (nDet K L ν u v ε₀ : ℝ) ^ (ν - 1) := Real.rpow_pos_of_pos hn _
  rw [one_div, Real.inv_rpow hn.le, ← div_eq_mul_inv, div_le_iff₀ hpow]
  calc K * (L * ‖v - u‖ ^ ν) = K * (L * ‖v - u‖ ^ ν / ε₀) * ε₀ := by field_simp
    _ ≤ (nDet K L ν u v ε₀ : ℝ) ^ (ν - 1) * ε₀ := mul_le_mul_of_nonneg_right h1 hε.le
    _ = ε₀ * (nDet K L ν u v ε₀ : ℝ) ^ (ν - 1) := mul_comm _ _

theorem nDet_le {d : ℕ} (K L ν : ℝ) (hK1 : 1 ≤ K) (hKr : K ^ (1 / (ν - 1)) ≤ K) (hL : 0 ≤ L)
    (hν : 1 < ν) (u v : EuclideanSpace ℝ (Fin d)) (ε₀ : ℝ) (hε : 0 < ε₀) :
    (nDet K L ν u v ε₀ : ℝ) ≤ K * (1 + (L * ‖v - u‖ ^ ν / ε₀) ^ (1 / (ν - 1))) := by
  have hx : 0 ≤ L * ‖v - u‖ ^ ν / ε₀ := by positivity
  have hK0 : 0 ≤ K := by linarith
  have h2 : (nDet K L ν u v ε₀ : ℝ) ≤ 1 + (K * (L * ‖v - u‖ ^ ν / ε₀)) ^ (1 / (ν - 1)) :=
    (ceil_spec (K * (L * ‖v - u‖ ^ ν / ε₀)) (ν - 1) (mul_nonneg hK0 hx) (by linarith)).2.1
  have hxr : 0 ≤ (L * ‖v - u‖ ^ ν / ε₀) ^ (1 / (ν - 1)) := Real.rpow_nonneg hx _
  calc (nDet K L ν u v ε₀ : ℝ) ≤ 1 + (K * (L * ‖v - u‖ ^ ν / ε₀)) ^ (1 / (ν - 1)) := h2
    _ = 1 + K ^ (1 / (ν - 1)) * (L * ‖v - u‖ ^ ν / ε₀) ^ (1 / (ν - 1)) := by
        rw [Real.mul_rpow hK0 hx]
    _ ≤ 1 + K * (L * ‖v - u‖ ^ ν / ε₀) ^ (1 / (ν - 1)) := by gcongr
    _ ≤ K * (1 + (L * ‖v - u‖ ^ ν / ε₀) ^ (1 / (ν - 1))) := by nlinarith

theorem measurable_nDet {d : ℕ} (K L ν : ℝ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ =>
      nDet K L ν q.1 q.2.1 q.2.2) := by
  unfold nDet
  refine (measurable_from_top (f := fun m : ℕ => max 1 m)).comp (Nat.measurable_ceil.comp ?_)
  have hnorm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ =>
      ‖q.2.1 - q.1‖) := ((measurable_fst.comp measurable_snd).sub measurable_fst).norm
  exact (measurable_const.mul ((measurable_const.mul (hnorm.pow_const ν)).div
    (measurable_snd.comp measurable_snd))).pow_const _

theorem log_two_div_pos {ϑ : ℝ} (h0 : 0 < ϑ) (h1 : ϑ < 1) : 0 < Real.log (2 / ϑ) := by
  apply Real.log_pos
  rw [lt_div_iff₀ h0]
  linarith

theorem nRand0_suff {d : ℕ} (K L ν : ℝ) (hν : 1 < ν)
    (u v : EuclideanSpace ℝ (Fin d)) (ε₀ ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    2 * K ^ 2 * (L * ‖v - u‖ ^ ν / ε₀) ^ 2 * Real.log (2 / ϑ) ≤
      (nRand0 K L ν u v ε₀ ϑ : ℝ) ^ (2 * ν - 1) := by
  have hΛ := log_two_div_pos hϑ0 hϑ1
  exact (ceil_spec _ _ (by positivity) (by linarith)).1

theorem nRand0_le {d : ℕ} (K L ν : ℝ) (hK1 : 1 ≤ K) (hL : 0 ≤ L) (hν : 1 < ν)
    (u v : EuclideanSpace ℝ (Fin d)) (ε₀ ϑ : ℝ) (hε : 0 < ε₀) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    (nRand0 K L ν u v ε₀ ϑ : ℝ) ≤ 2 * K ^ 2 * (1 + (L * ‖v - u‖ ^ ν / ε₀) ^ (2 / (2 * ν - 1)) *
      Real.log (2 / ϑ) ^ (1 / (2 * ν - 1))) := by
  have hx : 0 ≤ L * ‖v - u‖ ^ ν / ε₀ := by positivity
  have hΛ := log_two_div_pos hϑ0 hϑ1
  have he : 0 < 2 * ν - 1 := by linarith
  have h2K : 1 ≤ 2 * K ^ 2 := by nlinarith
  have h2 : (nRand0 K L ν u v ε₀ ϑ : ℝ) ≤
      1 + (2 * K ^ 2 * (L * ‖v - u‖ ^ ν / ε₀) ^ 2 * Real.log (2 / ϑ)) ^ (1 / (2 * ν - 1)) :=
    (ceil_spec (2 * K ^ 2 * (L * ‖v - u‖ ^ ν / ε₀) ^ 2 * Real.log (2 / ϑ)) (2 * ν - 1)
      (by positivity) he).2.1
  have hexp : 1 / (2 * ν - 1) ≤ 1 := by
    rw [div_le_one he]
    linarith
  have hKr : (2 * K ^ 2) ^ (1 / (2 * ν - 1)) ≤ 2 * K ^ 2 := by
    calc (2 * K ^ 2) ^ (1 / (2 * ν - 1)) ≤ (2 * K ^ 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h2K hexp
      _ = 2 * K ^ 2 := Real.rpow_one _
  have hsq : ((L * ‖v - u‖ ^ ν / ε₀) ^ 2) ^ (1 / (2 * ν - 1)) =
      (L * ‖v - u‖ ^ ν / ε₀) ^ (2 / (2 * ν - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    push_cast
    ring
  have hA : 0 ≤ (L * ‖v - u‖ ^ ν / ε₀) ^ (2 / (2 * ν - 1)) *
      Real.log (2 / ϑ) ^ (1 / (2 * ν - 1)) :=
    mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hΛ.le _)
  calc (nRand0 K L ν u v ε₀ ϑ : ℝ)
      ≤ 1 + (2 * K ^ 2 * (L * ‖v - u‖ ^ ν / ε₀) ^ 2 * Real.log (2 / ϑ)) ^ (1 / (2 * ν - 1)) := h2
    _ = 1 + (2 * K ^ 2) ^ (1 / (2 * ν - 1)) * ((L * ‖v - u‖ ^ ν / ε₀) ^ (2 / (2 * ν - 1)) *
          Real.log (2 / ϑ) ^ (1 / (2 * ν - 1))) := by
        rw [Real.mul_rpow (by positivity) hΛ.le, Real.mul_rpow (by positivity) (by positivity),
          hsq, mul_assoc]
    _ ≤ 1 + 2 * K ^ 2 * ((L * ‖v - u‖ ^ ν / ε₀) ^ (2 / (2 * ν - 1)) *
          Real.log (2 / ϑ) ^ (1 / (2 * ν - 1))) := by gcongr
    _ ≤ 2 * K ^ 2 * (1 + (L * ‖v - u‖ ^ ν / ε₀) ^ (2 / (2 * ν - 1)) *
          Real.log (2 / ϑ) ^ (1 / (2 * ν - 1))) := by nlinarith

theorem measurable_nRand {d : ℕ} (K L ν : ℝ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (ℝ × ℝ × (ℕ → unitInterval)) => nRand K L ν q.1 q.2.1 q.2.2) := by
  unfold nRand nRand0
  refine (measurable_from_top (f := fun m : ℕ => max 1 m)).comp (Nat.measurable_ceil.comp ?_)
  have hnorm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (ℝ × ℝ × (ℕ → unitInterval)) => ‖q.2.1 - q.1‖) :=
    ((measurable_fst.comp measurable_snd).sub measurable_fst).norm
  have hε : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (ℝ × ℝ × (ℕ → unitInterval)) => q.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hϑ : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (ℝ × ℝ × (ℕ → unitInterval)) => q.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  exact ((measurable_const.mul (((measurable_const.mul (hnorm.pow_const ν)).div hε).pow_const 2)).mul
    (Real.measurable_log.comp (measurable_const.div hϑ))).pow_const _

/-! ### Numerics of the tail bound -/

theorem tail_le (ε₀ ϑ t : ℝ) (hϑ0 : 0 < ϑ) (ht : 0 < t)
    (h : 2 * t * Real.log (2 / ϑ) ≤ ε₀ ^ 2) : 2 * Real.exp (-ε₀ ^ 2 / (2 * t)) ≤ ϑ := by
  have h1 : Real.log (2 / ϑ) ≤ ε₀ ^ 2 / (2 * t) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : Real.exp (-ε₀ ^ 2 / (2 * t)) ≤ Real.exp (-Real.log (2 / ϑ)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h2
  linarith

theorem var_proxy (n : ℕ) (hn : 1 ≤ n) (K M ν : ℝ) :
    (n : ℝ) * (1 / (n : ℝ) * (K * M * (1 / (n : ℝ)) ^ (ν - 1))) ^ 2 =
      K ^ 2 * M ^ 2 / (n : ℝ) ^ (2 * ν - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (n : ℝ) ^ (2 * ν - 1) = (n : ℝ) * ((n : ℝ) ^ (ν - 1)) ^ 2 := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (ν - 1)) 2, ← Real.rpow_mul hn0.le]
    have h3 : 2 * ν - 1 = 1 + (ν - 1) * ((2 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [h3, Real.rpow_add hn0, Real.rpow_one]
  have hp : (0 : ℝ) < (n : ℝ) ^ (ν - 1) := Real.rpow_pos_of_pos hn0 _
  rw [h2, one_div, Real.inv_rpow hn0.le]
  field_simp

/-! ### The seed law -/

instance : IsProbabilityMeasure seedLaw := by
  unfold seedLaw
  infer_instance

theorem integral_seed_coord (φ : ℝ → ℝ) (hφ : Measurable φ) (j : ℕ) :
    ∫ z, φ (z j : ℝ) ∂seedLaw = ∫ s in (0 : ℝ)..1, φ s := by
  have hmp : MeasurePreserving (fun z : ℕ → unitInterval => z j) seedLaw volume :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) j
  have h1 : ∫ z, φ (z j : ℝ) ∂seedLaw = ∫ x : unitInterval, φ (x : ℝ) := by
    have h2 := integral_map (μ := seedLaw) hmp.measurable.aemeasurable
      (f := fun x : unitInterval => φ (x : ℝ))
      (hφ.comp measurable_subtype_coe).aestronglyMeasurable
    rw [hmp.map_eq] at h2
    exact h2.symm
  rw [h1, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe φ

theorem seed_iIndep (φ : ℕ → ℝ → ℝ) (hφ : ∀ j, Measurable (φ j)) :
    ProbabilityTheory.iIndepFun (fun j (z : ℕ → unitInterval) => φ j (z j : ℝ)) seedLaw :=
  ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure unitInterval))
    (X := fun j (x : unitInterval) => φ j (x : ℝ))
    (fun j => (hφ j).comp measurable_subtype_coe)

theorem seed_hoeffding_aux (n : ℕ) (φ : ℕ → ℝ → ℝ) (hφ : ∀ j, Measurable (φ j)) (b : ℝ)
    (hb : 0 ≤ b) (hbd : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, |φ j s| ≤ b) (ε : ℝ) (hε : 0 ≤ ε) :
    seedLaw.real {z | ε ≤ |∑ j ∈ Finset.range n, (φ j (z j : ℝ) - ∫ s in (0 : ℝ)..1, φ j s)|}
      ≤ 2 * Real.exp (-ε ^ 2 / (2 * (n * b ^ 2))) := by
  have h := Concentration.hoeffding_two_sided (μ := seedLaw)
    (X := fun j (z : ℕ → unitInterval) => φ j (z j : ℝ))
    (seed_iIndep φ hφ) (s := Finset.range n) (lo := fun _ => -b) (hi := fun _ => b)
    (fun j => ((hφ j).comp (measurable_subtype_coe.comp (measurable_pi_apply j))).aemeasurable)
    (fun j => Filter.Eventually.of_forall fun z => abs_le.mp (hbd j _ (z j).2)) hε
  have hmean : ∀ j, ∫ z, φ j (z j : ℝ) ∂seedLaw = ∫ s in (0 : ℝ)..1, φ j s :=
    fun j => integral_seed_coord (φ j) (hφ j) j
  simp only [hmean] at h
  have hsum : ((∑ _j ∈ Finset.range n, (‖b - -b‖₊ / 2) ^ 2 : NNReal) : ℝ) = n * b ^ 2 := by
    push_cast
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h3 : ‖b - -b‖ = 2 * b := by
      rw [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
    rw [h3]
    ring
  rw [hsum] at h
  have hset : {z : ℕ → unitInterval |
      ε ≤ |∑ j ∈ Finset.range n, (φ j (z j : ℝ) - ∫ s in (0 : ℝ)..1, φ j s)|}
      = {z | ε ≤ |(∑ j ∈ Finset.range n, φ j (z j : ℝ)) -
          ∑ j ∈ Finset.range n, ∫ s in (0 : ℝ)..1, φ j s|} := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib]
  rw [hset]
  exact h

/-- **Hoeffding for functions of the first `n` seeds.** -/
theorem seed_hoeffding (n : ℕ) (φ : ℕ → ℝ → ℝ) (hφ : ∀ j, Measurable (φ j)) (b : ℝ)
    (hb : 0 ≤ b) (hbd : ∀ j < n, ∀ s ∈ Icc (0 : ℝ) 1, |φ j s| ≤ b) (ε : ℝ) (hε : 0 ≤ ε) :
    seedLaw.real {z | ε ≤ |∑ j ∈ Finset.range n, (φ j (z j : ℝ) - ∫ s in (0 : ℝ)..1, φ j s)|}
      ≤ 2 * Real.exp (-ε ^ 2 / (2 * (n * b ^ 2))) := by
  have hψm : ∀ j, Measurable (fun s => if j < n then φ j s else 0) := by
    intro j
    split_ifs
    · exact hφ j
    · exact measurable_const
  have hψb : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, |(fun s => if j < n then φ j s else 0) s| ≤ b := by
    intro j s hs
    by_cases h : j < n
    · simpa [h] using hbd j h s hs
    · simpa [h] using hb
  have key := seed_hoeffding_aux n (fun j s => if j < n then φ j s else 0) hψm b hb hψb ε hε
  have hset : {z : ℕ → unitInterval |
      ε ≤ |∑ j ∈ Finset.range n, (φ j (z j : ℝ) - ∫ s in (0 : ℝ)..1, φ j s)|}
      = {z | ε ≤ |∑ j ∈ Finset.range n, ((fun j s => if j < n then φ j s else 0) j (z j : ℝ) -
          ∫ s in (0 : ℝ)..1, (fun j s => if j < n then φ j s else 0) j s)|} := by
    ext z
    have hsum : ∑ j ∈ Finset.range n, (φ j (z j : ℝ) - ∫ s in (0 : ℝ)..1, φ j s) =
        ∑ j ∈ Finset.range n, ((fun j s => if j < n then φ j s else 0) j (z j : ℝ) -
          ∫ s in (0 : ℝ)..1, (fun j s => if j < n then φ j s else 0) j s) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      simp only [hj', if_true]
    simp only [Set.mem_ofPred_eq, hsum]
  rw [hset]
  exact key

/-! ### Freezing lemma -/

theorem indep_integral_prod {Ω 𝒳 𝒵 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} (hX : Measurable X) (hZ : Measurable Z)
    (hXZ : ProbabilityTheory.IndepFun X Z μ)
    {G : 𝒳 × 𝒵 → ℝ} (hG : Measurable G) (hint : Integrable (fun ω => G (X ω, Z ω)) μ) :
    Integrable (fun ω => ∫ z, G (X ω, z) ∂(μ.map Z)) μ ∧
      ∫ ω, G (X ω, Z ω) ∂μ = ∫ ω, ∫ z, G (X ω, z) ∂(μ.map Z) ∂μ := by
  have : IsProbabilityMeasure (μ.map Z) := Measure.isProbabilityMeasure_map hZ.aemeasurable
  have : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  have hmap : μ.map (fun ω => (X ω, Z ω)) = (μ.map X).prod (μ.map Z) :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable
      hZ.aemeasurable).mp hXZ
  have hXZm : Measurable (fun ω => (X ω, Z ω)) := hX.prodMk hZ
  have hGi : Integrable G ((μ.map X).prod (μ.map Z)) := by
    rw [← hmap]
    exact (integrable_map_measure hG.aestronglyMeasurable hXZm.aemeasurable).mpr hint
  have h1 : Integrable (fun x => ∫ z, G (x, z) ∂(μ.map Z)) (μ.map X) := hGi.integral_prod_left
  have hm1 : AEStronglyMeasurable (fun x => ∫ z, G (x, z) ∂(μ.map Z)) (μ.map X) :=
    h1.aestronglyMeasurable
  refine ⟨(integrable_map_measure hm1 hX.aemeasurable).mp h1, ?_⟩
  calc ∫ ω, G (X ω, Z ω) ∂μ = ∫ q, G q ∂(μ.map (fun ω => (X ω, Z ω))) :=
        (integral_map hXZm.aemeasurable hG.aestronglyMeasurable).symm
    _ = ∫ x, ∫ z, G (x, z) ∂(μ.map Z) ∂(μ.map X) := by rw [hmap, integral_prod _ hGi]
    _ = ∫ ω, ∫ z, G (X ω, z) ∂(μ.map Z) ∂μ := integral_map hX.aemeasurable hm1

/-- **Freezing lemma.** If `Y` is `𝓕`-measurable and `Z` is independent of `𝓕`, then the
conditional expectation of `Φ (Y, Z)` given `𝓕` is obtained by integrating out `Z`. -/
theorem condExp_freeze {Ω 𝒴 𝒵 : Type*} (𝓕 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h𝓕 : 𝓕 ≤ mΩ)
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    (Y : Ω → 𝒴) (hY : Measurable[𝓕] Y) (Z : Ω → 𝒵) (hZ : Measurable Z)
    (hind : ProbabilityTheory.Indep (MeasurableSpace.comap Z inferInstance) 𝓕 μ)
    (Φ : 𝒴 × 𝒵 → ℝ) (hΦ : Measurable Φ) (hint : Integrable (fun ω => Φ (Y ω, Z ω)) μ) :
    μ[fun ω => Φ (Y ω, Z ω) | 𝓕] =ᵐ[μ] fun ω => ∫ z, Φ (Y ω, z) ∂(μ.map Z) := by
  have : IsProbabilityMeasure (μ.map Z) := Measure.isProbabilityMeasure_map hZ.aemeasurable
  have hYm : Measurable Y := hY.mono h𝓕 le_rfl
  have hφm : Measurable (fun y => ∫ z, Φ (y, z) ∂(μ.map Z)) :=
    (hΦ.stronglyMeasurable.integral_prod_right' (ν := μ.map Z)).measurable
  have hindep : ∀ {𝒳 : Type _} [MeasurableSpace 𝒳] (X : Ω → 𝒳), Measurable[𝓕] X →
      ProbabilityTheory.IndepFun X Z μ := by
    intro 𝒳 _ X hX
    exact ProbabilityTheory.indep_of_indep_of_le_left hind.symm hX.comap_le
  have hI := (indep_integral_prod hYm hZ (hindep Y hY) hΦ hint).1
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq h𝓕 hint (fun A _ _ => hI.integrableOn)
    (fun A hA _ => ?_) ?_
  · have hA' : MeasurableSet A := h𝓕 A hA
    have hXm𝓕 : Measurable[𝓕] (fun ω => (Y ω, A.indicator (fun _ => (1 : ℝ)) ω)) :=
      hY.prodMk (measurable_const.indicator hA)
    have hXm : Measurable (fun ω => (Y ω, A.indicator (fun _ => (1 : ℝ)) ω)) :=
      hXm𝓕.mono h𝓕 le_rfl
    have hG : Measurable (fun q : (𝒴 × ℝ) × 𝒵 => q.1.2 * Φ (q.1.1, q.2)) :=
      (measurable_snd.comp measurable_fst).mul
        (hΦ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have hGX : ∀ ω, A.indicator (fun _ => (1 : ℝ)) ω * Φ (Y ω, Z ω) =
        A.indicator (fun ω => Φ (Y ω, Z ω)) ω := by
      intro ω
      by_cases h : ω ∈ A <;> simp [h]
    have hGφ : ∀ ω, ∫ z, A.indicator (fun _ => (1 : ℝ)) ω * Φ (Y ω, z) ∂(μ.map Z) =
        A.indicator (fun ω => ∫ z, Φ (Y ω, z) ∂(μ.map Z)) ω := by
      intro ω
      by_cases h : ω ∈ A <;> simp [h]
    have hGint : Integrable (fun ω => A.indicator (fun _ => (1 : ℝ)) ω * Φ (Y ω, Z ω)) μ := by
      simp_rw [hGX]
      exact hint.indicator hA'
    have key := (indep_integral_prod (X := fun ω => (Y ω, A.indicator (fun _ => (1 : ℝ)) ω))
      (G := fun q : (𝒴 × ℝ) × 𝒵 => q.1.2 * Φ (q.1.1, q.2)) hXm hZ (hindep _ hXm𝓕) hG hGint).2
    simp only [hGX, hGφ] at key
    rw [integral_indicator hA', integral_indicator hA'] at key
    exact key.symm
  · exact (hφm.comp hY).stronglyMeasurable.aestronglyMeasurable

end HOTrap.LineQuad

namespace HOTrap.LineQuad

open Set

/-! ### Measurability of the oracle and of the estimate -/

theorem measurable_gradient {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (gradient f) := by
  change Measurable (fun x =>
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f x))
  exact (LinearIsometryEquiv.continuous _).measurable.comp (measurable_fderiv ℝ f)

theorem measurable_gline {d : ℕ} (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hG : Measurable G) (u v : EuclideanSpace ℝ (Fin d)) : Measurable (gline G u v) := by
  unfold gline
  exact (hG.comp (by fun_prop)).inner measurable_const

theorem measurable_res {d : ℕ} (p : ℕ) (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hG : Measurable G) (u v : EuclideanSpace ℝ (Fin d)) (n j : ℕ) :
    Measurable (res p G u v n j) := by
  unfold res
  exact ((measurable_gline G hG u v).comp (by fun_prop)).sub
    (Finset.measurable_sum _ fun i _ => (continuous_lag p i).measurable.mul measurable_const)

/-- The estimate of a measurable rule on a measurable oracle is jointly measurable. -/
theorem measurable_estimate {d : ℕ} {Θ : Type} [MeasurableSpace Θ] (R : LineRule d Θ)
    (hR : R.IsMeasurable) (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hG : Measurable G) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Θ =>
      R.estimate G q.1 q.2.1 q.2.2) := by
  obtain ⟨hc, hnode, hest⟩ := hR
  unfold LineRule.estimate
  have hans : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Θ =>
      (fun i => if i < R.count q.1 q.2.1 q.2.2 then G (R.node q.1 q.2.1 q.2.2 i) else 0 :
        ℕ → EuclideanSpace ℝ (Fin d))) := by
    rw [measurable_pi_iff]
    intro i
    exact Measurable.ite (measurableSet_lt measurable_const hc) (hG.comp (hnode i))
      measurable_const
  exact hest.comp (measurable_id.prodMk hans)

/-! ### The randomized estimator under the seed law -/

theorem rand_core {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (β L ν : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hL : 0 ≤ L) (hν : ν = (p : ℝ) + β) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i < p, ∀ s ∈ Icc (0 : ℝ) 1, |lag p i s| ≤ B)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (u v : EuclideanSpace ℝ (Fin d))
    (hf : HolderNear (segment ℝ u v) p β L f) (n : ℕ) (hn : 1 ≤ n) :
    Measurable (fun z : ℕ → unitInterval =>
        ruleVal p (gradient f) u v n (fun j => (z j : ℝ))) ∧
    Integrable (fun z : ℕ → unitInterval =>
        ruleVal p (gradient f) u v n (fun j => (z j : ℝ))) seedLaw ∧
    ∫ z : ℕ → unitInterval, ruleVal p (gradient f) u v n (fun j => (z j : ℝ)) ∂seedLaw
        = f v - f u ∧
    (∀ z : ℕ → unitInterval, |ruleVal p (gradient f) u v n (fun j => (z j : ℝ)) - (f v - f u)|
        ≤ 2 * (Kc p B * (L * ‖v - u‖ ^ ν) * (1 / (n : ℝ)) ^ (ν - 1))) ∧
    (∀ ε : ℝ, 0 ≤ ε → seedLaw.real {z : ℕ → unitInterval |
        ε ≤ |ruleVal p (gradient f) u v n (fun j => (z j : ℝ)) - (f v - f u)|}
        ≤ 2 * Real.exp (-ε ^ 2 / (2 * ((n : ℝ) *
            (1 / (n : ℝ) * (Kc p B * (L * ‖v - u‖ ^ ν) * (1 / (n : ℝ)) ^ (ν - 1))) ^ 2)))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hK0 : 0 < Kc p B := lt_of_lt_of_le zero_lt_one (Kc_ge_one p B hB0)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Kc p B * (L * ‖v - u‖ ^ ν) * (1 / (n : ℝ)) ^ (ν - 1) := ⟨_, rfl⟩
  rw [← hD]
  have hD0 : 0 ≤ D := by
    rw [hD]
    positivity
  have hb : 0 ≤ 1 / (n : ℝ) * D := by positivity
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℝ → ℝ,
      φ = fun j s => 1 / (n : ℝ) * res p (gradient f) u v n j s := ⟨_, rfl⟩
  have hφm : ∀ j, Measurable (φ j) := by
    intro j
    rw [hφ]
    exact measurable_const.mul (measurable_res p _ (measurable_gradient f) u v n j)
  have hφb : ∀ j < n, ∀ s ∈ Icc (0 : ℝ) 1, |φ j s| ≤ 1 / (n : ℝ) * D := by
    intro j hj s hs
    rw [hφ, hD]
    simp only
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    exact mul_le_mul_of_nonneg_left
      (res_bound p hp β L ν hβ0 hβ1 hL hν B hB f u v hf hj s hs) (by positivity)
  have hid : ∀ z : ℕ → unitInterval, ruleVal p (gradient f) u v n (fun j => (z j : ℝ)) =
      (f v - f u) + ∑ j ∈ Finset.range n, (φ j (z j : ℝ) - ∫ s in (0 : ℝ)..1, φ j s) := by
    intro z
    rw [global_identity p hp β L f u v hf n hn]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hφ]
    simp only
    rw [intervalIntegral.integral_const_mul]
    ring
  have hint_bd : ∀ j < n, |∫ s in (0 : ℝ)..1, φ j s| ≤ 1 / (n : ℝ) * D := by
    intro j hj
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := 1 / (n : ℝ) * D) (f := φ j) (fun x hx => by
        rw [uIoc_of_le zero_le_one] at hx
        rw [Real.norm_eq_abs]
        exact hφb j hj x ⟨hx.1.le, hx.2⟩)
    simpa using h1
  have hcoord : ∀ j, Measurable (fun z : ℕ → unitInterval => φ j (z j : ℝ)) := fun j =>
    (hφm j).comp (measurable_subtype_coe.comp (measurable_pi_apply j))
  have hterm_bd : ∀ j < n, ∀ z : ℕ → unitInterval,
      |φ j (z j : ℝ) - ∫ s in (0 : ℝ)..1, φ j s| ≤ 1 / (n : ℝ) * D + 1 / (n : ℝ) * D :=
    fun j hj z => (abs_sub _ _).trans (add_le_add (hφb j hj _ (z j).2) (hint_bd j hj))
  have hdev : ∀ z : ℕ → unitInterval,
      |∑ j ∈ Finset.range n, (φ j (z j : ℝ) - ∫ s in (0 : ℝ)..1, φ j s)| ≤ 2 * D := by
    intro z
    calc |∑ j ∈ Finset.range n, (φ j (z j : ℝ) - ∫ s in (0 : ℝ)..1, φ j s)|
        ≤ ∑ j ∈ Finset.range n, |φ j (z j : ℝ) - ∫ s in (0 : ℝ)..1, φ j s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range n, (1 / (n : ℝ) * D + 1 / (n : ℝ) * D) :=
          Finset.sum_le_sum fun j hj => hterm_bd j (Finset.mem_range.mp hj) z
      _ = 2 * D := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
          ring
  have hfun : (fun z : ℕ → unitInterval => ruleVal p (gradient f) u v n (fun j => (z j : ℝ)))
      = fun z => (f v - f u) +
        ∑ j ∈ Finset.range n, (φ j (z j : ℝ) - ∫ s in (0 : ℝ)..1, φ j s) := funext hid
  have hmeas : Measurable (fun z : ℕ → unitInterval =>
      ruleVal p (gradient f) u v n (fun j => (z j : ℝ))) := by
    rw [hfun]
    exact measurable_const.add
      (Finset.measurable_sum _ fun j _ => (hcoord j).sub measurable_const)
  have hbound : ∀ z : ℕ → unitInterval,
      ‖ruleVal p (gradient f) u v n (fun j => (z j : ℝ))‖ ≤ |f v - f u| + 2 * D := by
    intro z
    rw [hid z, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (hdev z))
  have hint : Integrable (fun z : ℕ → unitInterval =>
      ruleVal p (gradient f) u v n (fun j => (z j : ℝ))) seedLaw :=
    Integrable.mono' (integrable_const _) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  refine ⟨hmeas, hint, ?_, ?_, ?_⟩
  · have hterm_int : ∀ j ∈ Finset.range n, Integrable
        (fun z : ℕ → unitInterval => φ j (z j : ℝ) - ∫ s in (0 : ℝ)..1, φ j s) seedLaw := by
      intro j hj
      refine Integrable.mono' (integrable_const (1 / (n : ℝ) * D + 1 / (n : ℝ) * D))
        ((hcoord j).sub measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs]
      exact hterm_bd j (Finset.mem_range.mp hj) z
    have hzero : ∀ j ∈ Finset.range n, ∫ z : ℕ → unitInterval,
        (φ j (z j : ℝ) - ∫ s in (0 : ℝ)..1, φ j s) ∂seedLaw = 0 := by
      intro j hj
      have hi1 : Integrable (fun z : ℕ → unitInterval => φ j (z j : ℝ)) seedLaw := by
        refine Integrable.mono' (integrable_const (1 / (n : ℝ) * D))
          (hcoord j).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs]
        exact hφb j (Finset.mem_range.mp hj) _ (z j).2
      rw [integral_sub hi1 (integrable_const _), integral_seed_coord (φ j) (hφm j) j]
      simp
    rw [hfun, integral_add (integrable_const _) (integrable_finsetSum _ hterm_int),
      integral_finsetSum _ hterm_int, Finset.sum_eq_zero hzero]
    simp
  · intro z
    rw [hid z, add_sub_cancel_left]
    exact hdev z
  · intro ε hε
    have key := seed_hoeffding n φ hφm (1 / (n : ℝ) * D) hb hφb ε hε
    have hset : {z : ℕ → unitInterval |
        ε ≤ |ruleVal p (gradient f) u v n (fun j => (z j : ℝ)) - (f v - f u)|} =
        {z | ε ≤ |∑ j ∈ Finset.range n, (φ j (z j : ℝ) - ∫ s in (0 : ℝ)..1, φ j s)|} := by
      ext z
      simp only [Set.mem_ofPred_eq]
      rw [hid z, add_sub_cancel_left]
    rw [hset]
    exact key

/-- From the deviation and tail bounds to the success probability. -/
theorem prob_from_tail (est : (ℕ → unitInterval) → ℝ) (hest : Measurable est) (c : ℝ) (n : ℕ)
    (hn : 1 ≤ n) (K M ν ε₀ ϑ : ℝ) (hK : 1 ≤ K) (hM : 0 ≤ M) (hε : 0 < ε₀)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hdev : ∀ z, |est z - c| ≤ 2 * (K * M * (1 / (n : ℝ)) ^ (ν - 1)))
    (htail : ∀ ε : ℝ, 0 ≤ ε → seedLaw.real {z | ε ≤ |est z - c|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ((n : ℝ) * (1 / (n : ℝ) * (K * M * (1 / (n : ℝ)) ^ (ν - 1))) ^ 2))))
    (hsuff : 2 * K ^ 2 * (M / ε₀) ^ 2 * Real.log (2 / ϑ) ≤ (n : ℝ) ^ (2 * ν - 1)) :
    1 - ϑ ≤ seedLaw.real {z | |est z - c| ≤ ε₀} := by
  have hmset : MeasurableSet {z : ℕ → unitInterval | |est z - c| ≤ ε₀} :=
    measurableSet_le (hest.sub measurable_const).abs measurable_const
  rcases hM.eq_or_lt with hM' | hM'
  · have hall : ∀ z : ℕ → unitInterval, |est z - c| ≤ ε₀ := by
      intro z
      have h1 := hdev z
      rw [← hM'] at h1
      have h0 : 2 * (K * 0 * (1 / (n : ℝ)) ^ (ν - 1)) = 0 := by ring
      rw [h0] at h1
      linarith
    have huniv : {z : ℕ → unitInterval | |est z - c| ≤ ε₀} = Set.univ :=
      Set.eq_univ_of_forall hall
    rw [huniv, probReal_univ]
    linarith
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hK0 : 0 < K := by linarith
    have hpow : 0 < (n : ℝ) ^ (2 * ν - 1) := Real.rpow_pos_of_pos hn0 _
    have htv := var_proxy n hn K M ν
    have ht0 : 0 < (n : ℝ) * (1 / (n : ℝ) * (K * M * (1 / (n : ℝ)) ^ (ν - 1))) ^ 2 := by
      rw [htv]
      positivity
    have h2t : 2 * ((n : ℝ) * (1 / (n : ℝ) * (K * M * (1 / (n : ℝ)) ^ (ν - 1))) ^ 2) *
        Real.log (2 / ϑ) ≤ ε₀ ^ 2 := by
      rw [htv]
      have e1 : 2 * (K ^ 2 * M ^ 2 / (n : ℝ) ^ (2 * ν - 1)) * Real.log (2 / ϑ) =
          (2 * K ^ 2 * (M / ε₀) ^ 2 * Real.log (2 / ϑ)) * ε₀ ^ 2 / (n : ℝ) ^ (2 * ν - 1) := by
        field_simp
      rw [e1, div_le_iff₀ hpow]
      calc 2 * K ^ 2 * (M / ε₀) ^ 2 * Real.log (2 / ϑ) * ε₀ ^ 2
          ≤ (n : ℝ) ^ (2 * ν - 1) * ε₀ ^ 2 := mul_le_mul_of_nonneg_right hsuff (by positivity)
        _ = ε₀ ^ 2 * (n : ℝ) ^ (2 * ν - 1) := mul_comm _ _
    have htail' := (htail ε₀ hε.le).trans (tail_le ε₀ ϑ _ hϑ0 ht0 h2t)
    have hcompl : {z : ℕ → unitInterval | |est z - c| ≤ ε₀}ᶜ ⊆ {z | ε₀ ≤ |est z - c|} := by
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
      exact hz.le
    have h1 : seedLaw.real {z : ℕ → unitInterval | |est z - c| ≤ ε₀}ᶜ ≤ ϑ :=
      (measureReal_mono hcompl).trans htail'
    rw [probReal_compl_eq_one_sub hmset] at h1
    linarith

/-! ### The two rules -/

/-- The deterministic rule: composite interpolatory quadrature. -/
noncomputable def detRule (d p : ℕ) (K L ν : ℝ) : LineRule d ℝ :=
  coreRule d p (nDet K L ν) (fun _ _ => 0)

/-- The randomized rule: one uniformly placed extra node per panel. -/
noncomputable def randRule (d p : ℕ) (K L ν : ℝ) : LineRule d (ℝ × ℝ × (ℕ → unitInterval)) :=
  coreRule d p (nRand K L ν) (fun θ j => (θ.2.2 j : ℝ))

theorem detRule_isMeasurable (d p : ℕ) (K L ν : ℝ) : (detRule d p K L ν).IsMeasurable :=
  coreRule_isMeasurable _ _ (measurable_nDet K L ν) (fun _ => measurable_const)

theorem randRule_isMeasurable (d p : ℕ) (K L ν : ℝ) : (randRule d p K L ν).IsMeasurable :=
  coreRule_isMeasurable _ _ (measurable_nRand K L ν) (fun j =>
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))

theorem det_spec {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (β L ν : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hL : 0 ≤ L) (hν : ν = (p : ℝ) + β) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i < p, ∀ s ∈ Icc (0 : ℝ) 1, |lag p i s| ≤ B)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (u v : EuclideanSpace ℝ (Fin d)) (ε₀ : ℝ) (hε : 0 < ε₀)
    (hf : HolderNear (segment ℝ u v) p β L f) :
    |(detRule d p (Kc p B) L ν).estimate (gradient f) u v ε₀ - (f v - f u)| ≤ ε₀ ∧
      (L = 0 → (detRule d p (Kc p B) L ν).estimate (gradient f) u v ε₀ = f v - f u) := by
  have hest : (detRule d p (Kc p B) L ν).estimate (gradient f) u v ε₀ =
      ruleVal p (gradient f) u v (nDet (Kc p B) L ν u v ε₀) (fun _ => 0) :=
    coreRule_estimate _ _ _ u v ε₀
  have hν1 : 1 < ν := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [hν]
    linarith
  have hK := Kc_ge_one p B hB0
  have herr := det_error p hp β L ν hβ0 hβ1 hL hν B hB f u v hf _
    (nDet_pos (Kc p B) L ν u v ε₀)
  rw [hest]
  refine ⟨herr.trans (nDet_suff _ L ν (by linarith) hL hν1 u v ε₀ hε), fun hL0 => ?_⟩
  rw [hL0] at herr ⊢
  have h0 : Kc p B * (0 * ‖v - u‖ ^ ν) *
      (1 / (nDet (Kc p B) 0 ν u v ε₀ : ℝ)) ^ (ν - 1) = 0 := by ring
  rw [h0] at herr
  exact sub_eq_zero.mp (abs_nonpos_iff.mp herr)

theorem det_count {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (β L ν : ℝ) (hβ0 : 0 < β)
    (hL : 0 ≤ L) (hν : ν = (p : ℝ) + β) (B : ℝ) (hB0 : 0 ≤ B)
    (u v : EuclideanSpace ℝ (Fin d)) (ε₀ : ℝ) (hε : 0 < ε₀) :
    ((detRule d p (Kc p B) L ν).count u v ε₀ : ℝ) ≤
      2 * ((p : ℝ) + 1) * Kc p B ^ 2 * (1 + (L * ‖v - u‖ ^ ν / ε₀) ^ (1 / (ν - 1))) := by
  have hν1 : 1 < ν := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [hν]
    linarith
  have hK := Kc_ge_one p B hB0
  have h1 : ((detRule d p (Kc p B) L ν).count u v ε₀ : ℝ) ≤
      ((p : ℝ) + 1) * (nDet (Kc p B) L ν u v ε₀ : ℝ) := coreRule_count_le _ _ u v ε₀
  have h2 := nDet_le (Kc p B) L ν hK (Kc_rpow_le p hp B hB0 β ν hβ0 hν) hL hν1 u v ε₀ hε
  have hx : 0 ≤ (L * ‖v - u‖ ^ ν / ε₀) ^ (1 / (ν - 1)) := by positivity
  have hp0 : (0 : ℝ) ≤ (p : ℝ) + 1 := by positivity
  calc ((detRule d p (Kc p B) L ν).count u v ε₀ : ℝ)
      ≤ ((p : ℝ) + 1) * (nDet (Kc p B) L ν u v ε₀ : ℝ) := h1
    _ ≤ ((p : ℝ) + 1) * (Kc p B * (1 + (L * ‖v - u‖ ^ ν / ε₀) ^ (1 / (ν - 1)))) :=
        mul_le_mul_of_nonneg_left h2 hp0
    _ ≤ 2 * ((p : ℝ) + 1) * Kc p B ^ 2 * (1 + (L * ‖v - u‖ ^ ν / ε₀) ^ (1 / (ν - 1))) := by
        have h3 : Kc p B ≤ 2 * Kc p B ^ 2 := by nlinarith
        have h4 : 0 ≤ ((p : ℝ) + 1) * (1 + (L * ‖v - u‖ ^ ν / ε₀) ^ (1 / (ν - 1))) := by
          positivity
        nlinarith [mul_le_mul_of_nonneg_left h3 h4]

theorem rand_count {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (β L ν : ℝ) (hβ0 : 0 < β)
    (hL : 0 ≤ L) (hν : ν = (p : ℝ) + β) (B : ℝ) (hB0 : 0 ≤ B)
    (u v : EuclideanSpace ℝ (Fin d)) (ε₀ ϑ : ℝ) (z : ℕ → unitInterval) (hε : 0 < ε₀)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ((randRule d p (Kc p B) L ν).count u v (ε₀, ϑ, z) : ℝ) ≤
      2 * ((p : ℝ) + 1) * Kc p B ^ 2 * (1 + (L * ‖v - u‖ ^ ν / ε₀) ^ (2 / (2 * ν - 1)) *
        Real.log (2 / ϑ) ^ (1 / (2 * ν - 1))) := by
  have hν1 : 1 < ν := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [hν]
    linarith
  have hK := Kc_ge_one p B hB0
  have h1 : ((randRule d p (Kc p B) L ν).count u v (ε₀, ϑ, z) : ℝ) ≤
      ((p : ℝ) + 1) * (nRand0 (Kc p B) L ν u v ε₀ ϑ : ℝ) := coreRule_count_le _ _ u v (ε₀, ϑ, z)
  have h2 := nRand0_le (Kc p B) L ν hK hL hν1 u v ε₀ ϑ hε hϑ0 hϑ1
  have hp0 : (0 : ℝ) ≤ (p : ℝ) + 1 := by positivity
  calc ((randRule d p (Kc p B) L ν).count u v (ε₀, ϑ, z) : ℝ)
      ≤ ((p : ℝ) + 1) * (nRand0 (Kc p B) L ν u v ε₀ ϑ : ℝ) := h1
    _ ≤ ((p : ℝ) + 1) * (2 * Kc p B ^ 2 * (1 + (L * ‖v - u‖ ^ ν / ε₀) ^ (2 / (2 * ν - 1)) *
          Real.log (2 / ϑ) ^ (1 / (2 * ν - 1)))) := mul_le_mul_of_nonneg_left h2 hp0
    _ = 2 * ((p : ℝ) + 1) * Kc p B ^ 2 * (1 + (L * ‖v - u‖ ^ ν / ε₀) ^ (2 / (2 * ν - 1)) *
          Real.log (2 / ϑ) ^ (1 / (2 * ν - 1))) := by ring

theorem rand_spec {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (β L ν : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hL : 0 ≤ L) (hν : ν = (p : ℝ) + β) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i < p, ∀ s ∈ Icc (0 : ℝ) 1, |lag p i s| ≤ B)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (u v : EuclideanSpace ℝ (Fin d)) (ε₀ ϑ : ℝ)
    (hε : 0 < ε₀) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hf : HolderNear (segment ℝ u v) p β L f) :
    Integrable (fun z => (randRule d p (Kc p B) L ν).estimate (gradient f) u v (ε₀, ϑ, z))
        seedLaw ∧
      ∫ z, (randRule d p (Kc p B) L ν).estimate (gradient f) u v (ε₀, ϑ, z) ∂seedLaw
        = f v - f u ∧
      1 - ϑ ≤ seedLaw.real {z |
        |(randRule d p (Kc p B) L ν).estimate (gradient f) u v (ε₀, ϑ, z) - (f v - f u)| ≤ ε₀} ∧
      (L = 0 → ∀ z, (randRule d p (Kc p B) L ν).estimate (gradient f) u v (ε₀, ϑ, z)
        = f v - f u) := by
  have hest : ∀ z : ℕ → unitInterval,
      (randRule d p (Kc p B) L ν).estimate (gradient f) u v (ε₀, ϑ, z) =
        ruleVal p (gradient f) u v (nRand0 (Kc p B) L ν u v ε₀ ϑ) (fun j => (z j : ℝ)) :=
    fun z => coreRule_estimate _ _ _ u v (ε₀, ϑ, z)
  simp only [hest]
  have hν1 : 1 < ν := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [hν]
    linarith
  have hK := Kc_ge_one p B hB0
  have hn1 := nRand0_pos (Kc p B) L ν u v ε₀ ϑ
  obtain ⟨hmeas, hint, hmean, hdev, htail⟩ :=
    rand_core p hp β L ν hβ0 hβ1 hL hν B hB0 hB f u v hf _ hn1
  refine ⟨hint, hmean, ?_, ?_⟩
  · exact prob_from_tail _ hmeas (f v - f u) _ hn1 (Kc p B) (L * ‖v - u‖ ^ ν) ν ε₀ ϑ hK
      (by positivity) hε hϑ0 hϑ1 hdev htail
      (nRand0_suff (Kc p B) L ν hν1 u v ε₀ ϑ hϑ0 hϑ1)
  · intro hL0 z
    have h1 := hdev z
    rw [hL0] at h1 ⊢
    have h0 : 2 * (Kc p B * (0 * ‖v - u‖ ^ ν) *
        (1 / (nRand0 (Kc p B) 0 ν u v ε₀ ϑ : ℝ)) ^ (ν - 1)) = 0 := by ring
    rw [h0] at h1
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)

/-- **The conditional clause** of the randomized rule, by the freezing lemma. -/
theorem rand_cond {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (β L ν : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hL : 0 ≤ L) (hν : ν = (p : ℝ) + β) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i < p, ∀ s ∈ Icc (0 : ℝ) 1, |lag p i s| ≤ B)
    {Ω : Type u} (𝓕 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (h𝓕 : 𝓕 ≤ mΩ)
    (u v : Ω → EuclideanSpace ℝ (Fin d)) (ε₀ ϑ : Ω → ℝ) (Z : Ω → ℕ → unitInterval)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : Measurable[𝓕] u) (hv : Measurable[𝓕] v) (hε₀ : Measurable[𝓕] ε₀)
    (hϑ : Measurable[𝓕] ϑ) (hεpos : ∀ ω, 0 < ε₀ ω) (hϑr : ∀ ω, 0 < ϑ ω ∧ ϑ ω < 1)
    (hZ : Measurable[mΩ] Z) (hZlaw : μ.map Z = seedLaw)
    (hind : ProbabilityTheory.Indep (MeasurableSpace.comap Z inferInstance) 𝓕 μ)
    (hH : ∀ ω, HolderNear (segment ℝ (u ω) (v ω)) p β L f) :
    Measurable[mΩ] (fun ω => (randRule d p (Kc p B) L ν).estimate (gradient f) (u ω) (v ω)
        (ε₀ ω, ϑ ω, Z ω)) ∧
      MeasurableSet[mΩ] {ω | |(randRule d p (Kc p B) L ν).estimate (gradient f) (u ω) (v ω)
        (ε₀ ω, ϑ ω, Z ω) - (f (v ω) - f (u ω))| ≤ ε₀ ω} ∧
      (MeasureTheory.Integrable
          (fun ω => (randRule d p (Kc p B) L ν).estimate (gradient f) (u ω) (v ω)
            (ε₀ ω, ϑ ω, Z ω)) μ →
        MeasureTheory.condExp 𝓕 μ
            (fun ω => (randRule d p (Kc p B) L ν).estimate (gradient f) (u ω) (v ω)
              (ε₀ ω, ϑ ω, Z ω))
          =ᵐ[μ] fun ω => f (v ω) - f (u ω)) ∧
      (fun ω => 1 - ϑ ω) ≤ᵐ[μ] MeasureTheory.condExp 𝓕 μ
        (Set.indicator {ω | |(randRule d p (Kc p B) L ν).estimate (gradient f) (u ω) (v ω)
          (ε₀ ω, ϑ ω, Z ω) - (f (v ω) - f (u ω))| ≤ ε₀ ω} (fun _ => (1 : ℝ))) := by
  obtain ⟨R, hR⟩ : ∃ R : LineRule d (ℝ × ℝ × (ℕ → unitInterval)),
      R = randRule d p (Kc p B) L ν := ⟨_, rfl⟩
  rw [← hR]
  have hRm : R.IsMeasurable := by
    rw [hR]
    exact randRule_isMeasurable d p (Kc p B) L ν
  have hspec : ∀ ω, Integrable (fun z => R.estimate (gradient f) (u ω) (v ω) (ε₀ ω, ϑ ω, z))
        seedLaw ∧
      ∫ z, R.estimate (gradient f) (u ω) (v ω) (ε₀ ω, ϑ ω, z) ∂seedLaw = f (v ω) - f (u ω) ∧
      1 - ϑ ω ≤ seedLaw.real {z |
        |R.estimate (gradient f) (u ω) (v ω) (ε₀ ω, ϑ ω, z) - (f (v ω) - f (u ω))| ≤ ε₀ ω} ∧
      (L = 0 → ∀ z, R.estimate (gradient f) (u ω) (v ω) (ε₀ ω, ϑ ω, z) = f (v ω) - f (u ω)) := by
    intro ω
    rw [hR]
    exact rand_spec p hp β L ν hβ0 hβ1 hL hν B hB0 hB f (u ω) (v ω) (ε₀ ω) (ϑ ω) (hεpos ω)
      (hϑr ω).1 (hϑr ω).2 (hH ω)
  -- joint measurability of the estimate
  have hΦ : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ × ℝ) ×
      (ℕ → unitInterval) => R.estimate (gradient f) q.1.1 q.1.2.1 (q.1.2.2.1, q.1.2.2.2, q.2)) := by
    have h0 := measurable_estimate R hRm (gradient f) (measurable_gradient f)
    exact h0.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
          ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
            measurable_snd))))
  have hY : Measurable[𝓕] (fun ω => (u ω, v ω, ε₀ ω, ϑ ω)) := hu.prodMk (hv.prodMk (hε₀.prodMk hϑ))
  have hYm : Measurable (fun ω => (u ω, v ω, ε₀ ω, ϑ ω)) := hY.mono h𝓕 le_rfl
  have hest_meas : Measurable (fun ω => R.estimate (gradient f) (u ω) (v ω) (ε₀ ω, ϑ ω, Z ω)) :=
    hΦ.comp (hYm.prodMk hZ)
  -- a measurable modification of `f` that agrees with `f` near all the segments
  have hH' : ∀ ω, ∃ U, segment ℝ (u ω) (v ω) ⊆ U ∧ IsOpen U ∧ ContinuousOn f U := by
    intro ω
    obtain ⟨U, hSU, hUo, hC, -⟩ := hH ω
    exact ⟨U, hSU, hUo, hC.continuousOn⟩
  choose U hSU hUo hUc using hH'
  have hWo : IsOpen (⋃ ω, U ω) := isOpen_iUnion hUo
  have hfW : ContinuousOn f (⋃ ω, U ω) := by
    intro x hx
    obtain ⟨ω, hω⟩ := Set.mem_iUnion.mp hx
    exact ((hUc ω).continuousAt ((hUo ω).mem_nhds hω)).continuousWithinAt
  classical
  obtain ⟨ft, hft⟩ : ∃ ft : EuclideanSpace ℝ (Fin d) → ℝ,
      ft = (⋃ ω, U ω).piecewise f (fun _ => 0) := ⟨_, rfl⟩
  have hftm : Measurable ft := by
    rw [hft]
    exact hfW.measurable_piecewise continuousOn_const hWo.measurableSet
  have hfu : ∀ ω, ft (u ω) = f (u ω) := by
    intro ω
    rw [hft]
    exact Set.piecewise_eq_of_mem _ _ _ (Set.mem_iUnion.mpr ⟨ω, hSU ω (left_mem_segment ℝ _ _)⟩)
  have hfv : ∀ ω, ft (v ω) = f (v ω) := by
    intro ω
    rw [hft]
    exact Set.piecewise_eq_of_mem _ _ _ (Set.mem_iUnion.mpr ⟨ω, hSU ω (right_mem_segment ℝ _ _)⟩)
  have hdiff_meas : Measurable (fun ω => f (v ω) - f (u ω)) := by
    have h1 : (fun ω => f (v ω) - f (u ω)) = fun ω => ft (v ω) - ft (u ω) := by
      funext ω
      rw [hfu, hfv]
    rw [h1]
    exact (hftm.comp (hv.mono h𝓕 le_rfl)).sub (hftm.comp (hu.mono h𝓕 le_rfl))
  have hevent : MeasurableSet {ω | |R.estimate (gradient f) (u ω) (v ω) (ε₀ ω, ϑ ω, Z ω) -
      (f (v ω) - f (u ω))| ≤ ε₀ ω} :=
    measurableSet_le (hest_meas.sub hdiff_meas).abs (hε₀.mono h𝓕 le_rfl)
  refine ⟨hest_meas, hevent, fun hint => ?_, ?_⟩
  · have key := condExp_freeze 𝓕 μ h𝓕 (fun ω => (u ω, v ω, ε₀ ω, ϑ ω)) hY Z hZ hind
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ × ℝ) ×
        (ℕ → unitInterval) => R.estimate (gradient f) q.1.1 q.1.2.1 (q.1.2.2.1, q.1.2.2.2, q.2))
      hΦ hint
    rw [hZlaw] at key
    filter_upwards [key] with ω hω
    exact hω.trans (hspec ω).2.1
  · obtain ⟨S, hS⟩ : ∃ S : Set ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ × ℝ) ×
        (ℕ → unitInterval)), S = {q | |R.estimate (gradient f) q.1.1 q.1.2.1
          (q.1.2.2.1, q.1.2.2.2, q.2) - (ft q.1.2.1 - ft q.1.1)| ≤ q.1.2.2.1} := ⟨_, rfl⟩
    have hSm : MeasurableSet S := by
      rw [hS]
      exact measurableSet_le
        (hΦ.sub ((hftm.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).sub
          (hftm.comp (measurable_fst.comp measurable_fst)))).abs
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
    have hΨ : Measurable (S.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hSm
    have hiff : ∀ ω (z : ℕ → unitInterval), ((u ω, v ω, ε₀ ω, ϑ ω), z) ∈ S ↔
        |R.estimate (gradient f) (u ω) (v ω) (ε₀ ω, ϑ ω, z) - (f (v ω) - f (u ω))| ≤ ε₀ ω := by
      intro ω z
      rw [hS]
      change |R.estimate (gradient f) (u ω) (v ω) (ε₀ ω, ϑ ω, z) - (ft (v ω) - ft (u ω))| ≤ ε₀ ω
        ↔ _
      rw [hfu, hfv]
    have hfun : (fun ω => S.indicator (fun _ => (1 : ℝ)) ((u ω, v ω, ε₀ ω, ϑ ω), Z ω)) =
        Set.indicator {ω | |R.estimate (gradient f) (u ω) (v ω) (ε₀ ω, ϑ ω, Z ω) -
          (f (v ω) - f (u ω))| ≤ ε₀ ω} (fun _ => (1 : ℝ)) := by
      funext ω
      rw [Set.indicator_apply, Set.indicator_apply]
      exact if_congr (hiff ω (Z ω)) rfl rfl
    have hintΨ : Integrable
        (fun ω => S.indicator (fun _ => (1 : ℝ)) ((u ω, v ω, ε₀ ω, ϑ ω), Z ω)) μ := by
      rw [hfun]
      exact (integrable_const (1 : ℝ)).indicator hevent
    have key := condExp_freeze 𝓕 μ h𝓕 (fun ω => (u ω, v ω, ε₀ ω, ϑ ω)) hY Z hZ hind
      (S.indicator (fun _ => (1 : ℝ))) hΨ hintΨ
    rw [hZlaw, hfun] at key
    filter_upwards [key] with ω hω
    rw [hω]
    have hsec : (fun z => S.indicator (fun _ => (1 : ℝ)) ((u ω, v ω, ε₀ ω, ϑ ω), z)) =
        Set.indicator {z | |R.estimate (gradient f) (u ω) (v ω) (ε₀ ω, ϑ ω, z) -
          (f (v ω) - f (u ω))| ≤ ε₀ ω} (fun _ => (1 : ℝ)) := by
      funext z
      rw [Set.indicator_apply, Set.indicator_apply]
      exact if_congr (hiff ω z) rfl rfl
    have hsec_meas : Measurable (fun z : ℕ → unitInterval =>
        R.estimate (gradient f) (u ω) (v ω) (ε₀ ω, ϑ ω, z)) :=
      hΦ.comp (measurable_const.prodMk measurable_id :
        Measurable (fun z : ℕ → unitInterval => ((u ω, v ω, ε₀ ω, ϑ ω), z)))
    have hsecm : MeasurableSet {z | |R.estimate (gradient f) (u ω) (v ω) (ε₀ ω, ϑ ω, z) -
        (f (v ω) - f (u ω))| ≤ ε₀ ω} :=
      measurableSet_le (hsec_meas.sub measurable_const).abs measurable_const
    rw [hsec, integral_indicator_const _ hsecm, smul_eq_mul, mul_one]
    exact (hspec ω).2.2.1

end HOTrap.LineQuad

open HOTrap HOTrap.LineQuad

/-- **Lemma 4.2 (high-order line integration).** -/
theorem solution (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (β L ν : ℝ), 0 < β → β ≤ 1 → 0 ≤ L → ν = (p : ℝ) + β →
      (∃ R : LineRule d ℝ, R.IsMeasurable ∧
        (∀ (u v : EuclideanSpace ℝ (Fin d)) (ε₀ : ℝ) (i : ℕ), 0 < ε₀ → i < R.count u v ε₀ →
          R.node u v ε₀ i ∈ segment ℝ u v) ∧
        (∀ (u v : EuclideanSpace ℝ (Fin d)) (ε₀ : ℝ), 0 < ε₀ →
          (R.count u v ε₀ : ℝ) ≤ C * (1 + (L * ‖v - u‖ ^ ν / ε₀) ^ (1 / (ν - 1)))) ∧
        (∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (u v : EuclideanSpace ℝ (Fin d)) (ε₀ : ℝ), 0 < ε₀ →
          HolderNear (segment ℝ u v) p β L f →
          |R.estimate (gradient f) u v ε₀ - (f v - f u)| ≤ ε₀ ∧
          (L = 0 → R.estimate (gradient f) u v ε₀ = f v - f u)) ∧
        (∀ (u : EuclideanSpace ℝ (Fin d)) (ε₀ : ℝ) (a : ℕ → EuclideanSpace ℝ (Fin d)), 0 < ε₀ →
          R.count u u ε₀ = 0 ∧ R.est u u ε₀ a = 0)) ∧
      (∃ R : LineRule d (ℝ × ℝ × (ℕ → unitInterval)), R.IsMeasurable ∧
        (∀ (u v : EuclideanSpace ℝ (Fin d)) (ε₀ ϑ : ℝ) (z : ℕ → unitInterval) (i : ℕ), 0 < ε₀ → 0 < ϑ → ϑ < 1 →
          i < R.count u v (ε₀, ϑ, z) → R.node u v (ε₀, ϑ, z) i ∈ segment ℝ u v) ∧
        (∀ (u v : EuclideanSpace ℝ (Fin d)) (ε₀ ϑ : ℝ) (z : ℕ → unitInterval), 0 < ε₀ → 0 < ϑ → ϑ < 1 →
          (R.count u v (ε₀, ϑ, z) : ℝ) ≤
            C * (1 + (L * ‖v - u‖ ^ ν / ε₀) ^ (2 / (2 * ν - 1)) *
              Real.log (2 / ϑ) ^ (1 / (2 * ν - 1)))) ∧
        (∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (u v : EuclideanSpace ℝ (Fin d)) (ε₀ ϑ : ℝ), 0 < ε₀ → 0 < ϑ → ϑ < 1 →
          HolderNear (segment ℝ u v) p β L f →
          MeasureTheory.Integrable (fun z => R.estimate (gradient f) u v (ε₀, ϑ, z)) seedLaw ∧
          ∫ z, R.estimate (gradient f) u v (ε₀, ϑ, z) ∂seedLaw = f v - f u ∧
          1 - ϑ ≤ seedLaw.real {z | |R.estimate (gradient f) u v (ε₀, ϑ, z) - (f v - f u)| ≤ ε₀} ∧
          (L = 0 → ∀ z, R.estimate (gradient f) u v (ε₀, ϑ, z) = f v - f u)) ∧
        (∀ (u : EuclideanSpace ℝ (Fin d)) (ε₀ ϑ : ℝ) (z : ℕ → unitInterval) (a : ℕ → EuclideanSpace ℝ (Fin d)), 0 < ε₀ → 0 < ϑ → ϑ < 1 →
          R.count u u (ε₀, ϑ, z) = 0 ∧ R.est u u (ε₀, ϑ, z) a = 0) ∧
        (∀ {Ω : Type u} (𝓕 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
          (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (h𝓕 : 𝓕 ≤ mΩ)
          (u v : Ω → EuclideanSpace ℝ (Fin d)) (ε₀ ϑ : Ω → ℝ) (Z : Ω → ℕ → unitInterval) (f : EuclideanSpace ℝ (Fin d) → ℝ),
          Measurable[𝓕] u → Measurable[𝓕] v → Measurable[𝓕] ε₀ → Measurable[𝓕] ϑ →
          (∀ ω, 0 < ε₀ ω) → (∀ ω, 0 < ϑ ω ∧ ϑ ω < 1) →
          Measurable[mΩ] Z → μ.map Z = seedLaw →
          ProbabilityTheory.Indep (MeasurableSpace.comap Z inferInstance) 𝓕 μ →
          (∀ ω, HolderNear (segment ℝ (u ω) (v ω)) p β L f) →
          Measurable[mΩ] (fun ω => R.estimate (gradient f) (u ω) (v ω) (ε₀ ω, ϑ ω, Z ω)) ∧
          MeasurableSet[mΩ] {ω | |R.estimate (gradient f) (u ω) (v ω) (ε₀ ω, ϑ ω, Z ω) -
            (f (v ω) - f (u ω))| ≤ ε₀ ω} ∧
          (MeasureTheory.Integrable
              (fun ω => R.estimate (gradient f) (u ω) (v ω) (ε₀ ω, ϑ ω, Z ω)) μ →
            MeasureTheory.condExp 𝓕 μ
                (fun ω => R.estimate (gradient f) (u ω) (v ω) (ε₀ ω, ϑ ω, Z ω))
              =ᵐ[μ] fun ω => f (v ω) - f (u ω)) ∧
          (fun ω => 1 - ϑ ω) ≤ᵐ[μ] MeasureTheory.condExp 𝓕 μ
            (Set.indicator {ω | |R.estimate (gradient f) (u ω) (v ω) (ε₀ ω, ϑ ω, Z ω) -
              (f (v ω) - f (u ω))| ≤ ε₀ ω} (fun _ => (1 : ℝ))))) := by
  obtain ⟨B, hB0, hB⟩ := exists_lag_bound p
  have hK0 : 0 < Kc p B := lt_of_lt_of_le zero_lt_one (Kc_ge_one p B hB0)
  refine ⟨2 * ((p : ℝ) + 1) * Kc p B ^ 2, by positivity, ?_⟩
  intro d β L ν hβ0 hβ1 hL hν
  refine ⟨⟨detRule d p (Kc p B) L ν, detRule_isMeasurable d p (Kc p B) L ν, ?_, ?_, ?_, ?_⟩,
    ⟨randRule d p (Kc p B) L ν, randRule_isMeasurable d p (Kc p B) L ν, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u v ε₀ i _ hi
    exact coreRule_node_mem hp _ _ u v ε₀ i (fun _ => ⟨le_rfl, zero_le_one⟩) hi
  · intro u v ε₀ hε
    exact det_count p hp β L ν hβ0 hL hν B hB0 u v ε₀ hε
  · intro f u v ε₀ hε hf
    exact det_spec p hp β L ν hβ0 hβ1 hL hν B hB0 hB f u v ε₀ hε hf
  · intro u ε₀ a _
    exact ⟨coreRule_count_self _ _ u ε₀, coreRule_est_self _ _ u ε₀ a⟩
  · intro u v ε₀ ϑ z i _ _ _ hi
    exact coreRule_node_mem hp _ _ u v (ε₀, ϑ, z) i (fun j => (z j).2) hi
  · intro u v ε₀ ϑ z hε hϑ0 hϑ1
    exact rand_count p hp β L ν hβ0 hL hν B hB0 u v ε₀ ϑ z hε hϑ0 hϑ1
  · intro f u v ε₀ ϑ hε hϑ0 hϑ1 hf
    exact rand_spec p hp β L ν hβ0 hβ1 hL hν B hB0 hB f u v ε₀ ϑ hε hϑ0 hϑ1 hf
  · intro u ε₀ ϑ z a _ _ _
    exact ⟨coreRule_count_self _ _ u (ε₀, ϑ, z), coreRule_est_self _ _ u (ε₀, ϑ, z) a⟩
  · intro Ω 𝓕 mΩ μ _ h𝓕 u v ε₀ ϑ Z f hu hv hε₀ hϑ hεpos hϑr hZ hZlaw hind hH
    exact rand_cond p hp β L ν hβ0 hβ1 hL hν B hB0 hB 𝓕 μ h𝓕 u v ε₀ ϑ Z f hu hv hε₀ hϑ hεpos
      hϑr hZ hZlaw hind hH
