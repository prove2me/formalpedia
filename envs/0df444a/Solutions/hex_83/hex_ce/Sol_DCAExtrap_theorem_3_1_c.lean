-- Prove2me | solution 1 for DCAExtrap.theorem_3_1_c
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T23:27:37.027303+00:00
-- url     : https://prove2.me/submissions/5bbcea28-9d9a-42b1-a307-63d326b140f4

import Mathlib
import Definitions.hex_ff.hex_8b.Def_DCAExtrap_Assumption1
import Definitions.hex_3c.hex_73.Def_DCAExtrap_IsDCAeRun
import Definitions.hex_83.hex_0f.Def_DCAExtrap_IsCriticalPoint
import Theorems.hex_d9.hex_11.Thm_DCAExtrap_theorem_3_1_b

open scoped InnerProductSpace
open Filter Topology DCAExtrap

namespace DCAExtrapC

lemma slope_ge {γ : ℝ → ℝ} {D c : ℝ} (hγ : HasDerivAt γ D 0)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t * c ≤ γ t - γ 0) : c ≤ D := by
  have ht := hγ.tendsto_slope_zero_right
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t htm
  simp only [zero_add, smul_eq_mul]
  rw [le_inv_mul_iff₀ htm.1]
  exact h t htm

lemma slope_le {γ : ℝ → ℝ} {D c : ℝ} (hγ : HasDerivAt γ D 0)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t - γ 0 ≤ t * c) : D ≤ c := by
  have ht := hγ.tendsto_slope_zero_right
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t htm
  simp only [zero_add, smul_eq_mul]
  rw [inv_mul_le_iff₀ htm.1]
  exact h t htm

lemma line_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E → ℝ} {ψ' : E →L[ℝ] ℝ} {y : E} (hψ : HasFDerivAt ψ ψ' y) (d : E) :
    HasDerivAt (fun t : ℝ => ψ (y + t • d)) (ψ' d) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => y + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add y
  have h2 : HasFDerivAt ψ ψ' (y + (0 : ℝ) • d) := by simpa using hψ
  exact h2.comp_hasDerivAt (0 : ℝ) h1

lemma convex_first_order {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E → ℝ} {ψ' : E →L[ℝ] ℝ} {y : E} (hc : ConvexOn ℝ Set.univ ψ)
    (hψ : HasFDerivAt ψ ψ' y) (z : E) : ψ y + ψ' (z - y) ≤ ψ z := by
  have := slope_le (c := ψ z - ψ y) (line_deriv hψ (z - y)) (by
    intro t ht
    have hconv := hc.2 (Set.mem_univ y) (Set.mem_univ z) (show 0 ≤ 1 - t by linarith [ht.2])
      ht.1.le (by ring)
    have heq : (1 - t) • y + t • z = y + t • (z - y) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [heq] at hconv
    simp only [smul_eq_mul, zero_smul, add_zero] at hconv ⊢
    linarith)
  linarith

lemma inner_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (φ : E → ℝ) (y d : E) : ⟪gradient φ y, d⟫_ℝ = fderiv ℝ φ y d := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

lemma gradient_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (gradient φ) := by
  have : gradient φ = fun y => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ y) := rfl
  rw [this]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)

lemma bregman_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} {ρ : ℝ} (hd : Differentiable ℝ φ)
    (hs : StrongConvexOn Set.univ ρ φ) (a b : E) : ρ / 2 * ‖a - b‖ ^ 2 ≤ bregman φ a b := by
  have hc := strongConvexOn_iff_convex.mp hs
  have hder : HasFDerivAt (fun x => φ x - ρ / (2 : ℝ) * ‖x‖ ^ 2)
      (fderiv ℝ φ b - (ρ / (2 : ℝ)) • (2 • (innerSL ℝ) b)) b :=
    (hd b).hasFDerivAt.sub ((hasStrictFDerivAt_norm_sq b).hasFDerivAt.const_mul (ρ / 2))
  have key := convex_first_order hc hder a
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply, Pi.smul_apply, smul_eq_mul,
    nsmul_eq_mul] at key
  rw [bregman, inner_grad]
  have hn : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪b, a⟫_ℝ + ‖b‖ ^ 2 := by
    rw [@norm_sub_sq_real, real_inner_comm]
  have hi : ⟪b, a - b⟫_ℝ = ⟪b, a⟫_ℝ - ‖b‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  rw [hi] at key
  rw [hn]
  nlinarith [key]

lemma bregman_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : E × E => bregman φ p.1 p.2) := by
  unfold bregman
  have hc := hφ.continuous
  have hg := gradient_continuous hφ
  fun_prop

/-- The subgradient inequality (26) of the subproblem, with a general `ξ^k`. -/
lemma subgrad_g {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {g : E → EReal} {h : E → ℝ} {φ : E → ℝ} {L l δ : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {ξ : ℕ → E}
    (hA1 : Assumption1 f g h φ L l) (hrun : IsDCAeRun f g h φ L l δ x β ξ) (k : ℕ) :
    ∃ a : ℝ, g (x (k + 1)) = a ∧ ∀ z (b : ℝ), g z = b →
      a + ⟪L • gradient φ (extrap x β k) - gradient f (extrap x β k) + ξ k -
        L • gradient φ (x (k + 1)), z - x (k + 1)⟫_ℝ ≤ b := by
  set y := extrap x β k with hy
  set xp := x (k + 1) with hxp
  set v := L • gradient φ y - gradient f y + ξ k with hv
  have hmin := hrun.isMin k
  rw [← hy] at hmin
  have hφd : Differentiable ℝ φ := hA1.φ_contDiff.differentiable one_ne_zero
  obtain ⟨hgbot, ⟨u0, hu0⟩, -, hgconv⟩ := hA1.g_properClosedConvex
  obtain ⟨b0, hb0⟩ : ∃ b : ℝ, g u0 = b := ⟨(g u0).toReal, (EReal.coe_toReal hu0 (hgbot _)).symm⟩
  have hgxp : g xp ≠ ⊤ := by
    have hm0 := isMinOn_iff.mp hmin u0 (Set.mem_univ _)
    simp only [objG] at hm0
    rw [← hxp] at hm0
    intro htop
    rw [htop, hb0] at hm0
    rw [EReal.coe_add_top, EReal.top_sub_coe] at hm0
    rw [← EReal.coe_add, ← EReal.coe_sub] at hm0
    exact EReal.coe_ne_top _ (top_le_iff.mp hm0)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, g xp = a := ⟨(g xp).toReal, (EReal.coe_toReal hgxp (hgbot _)).symm⟩
  refine ⟨a, ha, fun z b hb => ?_⟩
  have hA : a - b + ⟪v, z - xp⟫_ℝ ≤ L * fderiv ℝ φ xp (z - xp) := by
    have hd := line_deriv ((hφd xp).hasFDerivAt.const_mul L) (z - xp)
    refine slope_ge (γ := fun t : ℝ => L * φ (xp + t • (z - xp))) (by simpa using hd) ?_
    intro t ht
    have hut := isMinOn_iff.mp hmin (xp + t • (z - xp)) (Set.mem_univ _)
    simp only [objG] at hut
    rw [← hxp] at hut
    have hepi : (1 - t) • (xp, a) + t • (z, b) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} :=
      hgconv (by simp [ha]) (by simp [hb]) (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le
        (by ring)
    have heq : (1 - t) • xp + t • z = xp + t • (z - xp) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, heq] at hepi
    rw [ha] at hut
    have h2 : ((L * φ (xp + t • (z - xp)) : ℝ) : EReal) + g (xp + t • (z - xp)) -
        ((⟪v, xp + t • (z - xp)⟫_ℝ : ℝ) : EReal) ≤
        (((L * φ (xp + t • (z - xp))) + ((1 - t) * a + t * b) -
          ⟪v, xp + t • (z - xp)⟫_ℝ : ℝ) : EReal) := by
      rw [EReal.coe_sub, EReal.coe_add]
      exact EReal.sub_le_sub (add_le_add_right hepi _) le_rfl
    have h3 := hut.trans h2
    rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h3
    simp only [zero_smul, add_zero, inner_add_right, inner_smul_right] at h3 ⊢
    nlinarith
  rw [← inner_grad] at hA
  simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real] at hA ⊢
  linarith

lemma lsc_limit {E : Type*} [TopologicalSpace E] {g : E → EReal} (hg : LowerSemicontinuous g)
    {u : ℕ → E} {p : E} (hu : Tendsto u atTop (𝓝 p)) {r : ℕ → ℝ} {R : ℝ}
    (hr : Tendsto r atTop (𝓝 R)) (hle : ∀ j, g (u j) ≤ (r j : EReal)) : g p ≤ (R : EReal) := by
  by_contra H
  push Not at H
  obtain ⟨c, hRc, hcg⟩ := EReal.lt_iff_exists_real_btwn.mp H
  have e1 := hu.eventually (hg p c hcg)
  have e2 := hr.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.mp hRc))
  obtain ⟨j, hj1, hj2⟩ := (e1.and e2).exists
  have := hj1.trans_le (hle j)
  exact absurd (EReal.coe_lt_coe_iff.mp this) (not_lt.mpr hj2.le)

/-- Passing to the limit along a subsequence on which everything converges. -/
lemma crit_of_seq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {g : E → EReal} {h : E → ℝ} {φ : E → ℝ} {L l δ : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {ξ : ℕ → E}
    (hA1 : Assumption1 f g h φ L l) (hrun : IsDCAeRun f g h φ L l δ x β ξ)
    (k : ℕ → ℕ) (xs ξs : E)
    (h1 : Tendsto (fun j => x (k j + 1)) atTop (𝓝 xs))
    (h2 : Tendsto (fun j => x (k j)) atTop (𝓝 xs))
    (h3 : Tendsto (fun j => extrap x β (k j)) atTop (𝓝 xs))
    (h4 : Tendsto (fun j => ξ (k j)) atTop (𝓝 ξs)) :
    IsCriticalPoint f g h xs := by
  have hhc : Continuous h := hA1.h_convex.locallyLipschitz.continuous
  have hgf := gradient_continuous hA1.f_contDiff
  have hgφ := gradient_continuous hA1.φ_contDiff
  obtain ⟨hgbot, ⟨u0, hu0⟩, hlsc, -⟩ := hA1.g_properClosedConvex
  refine ⟨ξs, ⟨EReal.coe_ne_top _, fun z => ?_⟩, ?_⟩
  · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have ht : Tendsto (fun j => h (x (k j)) + ⟪ξ (k j), z - x (k j)⟫_ℝ) atTop
        (𝓝 (h xs + ⟪ξs, z - xs⟫_ℝ)) :=
      ((hhc.tendsto xs).comp h2).add (h4.inner (tendsto_const_nhds.sub h2))
    refine le_of_tendsto' ht (fun j => ?_)
    have := (hrun.ξ_mem (k j)).2 z
    rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at this
  · set w : ℕ → E := fun j => L • gradient φ (extrap x β (k j)) -
      gradient f (extrap x β (k j)) + ξ (k j) - L • gradient φ (x (k j + 1)) with hw
    have hwt : Tendsto w atTop (𝓝 (ξs - gradient f xs)) := by
      have := ((((hgφ.tendsto xs).comp h3).const_smul L).sub ((hgf.tendsto xs).comp h3)).add
        h4 |>.sub (((hgφ.tendsto xs).comp h1).const_smul L)
      rw [show ξs - gradient f xs = L • gradient φ xs - gradient f xs + ξs -
        L • gradient φ xs by abel]
      exact this
    have hsub := fun j => subgrad_g hA1 hrun (k j)
    -- the key bound: g xs ≤ b - ⟪w*, z - xs⟫ whenever g z = b
    have hbound : ∀ z (b : ℝ), g z = b → g xs ≤ ((b - ⟪ξs - gradient f xs, z - xs⟫_ℝ : ℝ) : EReal) := by
      intro z b hb
      refine lsc_limit hlsc h1
        (r := fun j => b - ⟪w j, z - x (k j + 1)⟫_ℝ)
        (tendsto_const_nhds.sub (hwt.inner (tendsto_const_nhds.sub h1))) (fun j => ?_)
      obtain ⟨a, ha, hle⟩ := hsub j
      rw [ha, EReal.coe_le_coe_iff]
      have := hle z b hb
      simp only [hw]
      linarith
    obtain ⟨b0, hb0⟩ : ∃ b : ℝ, g u0 = b :=
      ⟨(g u0).toReal, (EReal.coe_toReal hu0 (hgbot _)).symm⟩
    have hxs : g xs ≠ ⊤ := fun ht => by
      have := hbound u0 b0 hb0
      rw [ht] at this
      exact EReal.coe_ne_top _ (top_le_iff.mp this)
    obtain ⟨a, ha⟩ : ∃ a : ℝ, g xs = a := ⟨(g xs).toReal, (EReal.coe_toReal hxs (hgbot _)).symm⟩
    refine ⟨hxs, fun z => ?_⟩
    by_cases hgz : g z = ⊤
    · rw [hgz]; exact le_top
    obtain ⟨b, hb⟩ : ∃ b : ℝ, g z = b := ⟨(g z).toReal, (EReal.coe_toReal hgz (hgbot _)).symm⟩
    have := hbound z b hb
    rw [ha, EReal.coe_le_coe_iff] at this
    rw [ha, hb, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- Subgradients of a continuous function at points of `closedBall p 1` are bounded. -/
lemma subgrad_bounded {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h : E → ℝ} (hc : Continuous h) (p : E) :
    ∃ M : ℝ, ∀ y ∈ Metric.closedBall p 1, ∀ v ∈ convexSubdiff (fun y => ((h y : ℝ) : EReal)) y,
      ‖v‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall p 2).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨2 * C, fun y hy v hv => ?_⟩
  have hy2 : y ∈ Metric.closedBall p 2 := Metric.closedBall_subset_closedBall (by norm_num) hy
  by_cases hv0 : v = 0
  · rw [hv0, norm_zero]
    have := hC y hy2
    linarith [norm_nonneg (h y)]
  set d := ‖v‖⁻¹ • v with hd
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hdn : ‖d‖ = 1 := by rw [hd, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
  have hyd : y + d ∈ Metric.closedBall p 2 := by
    rw [Metric.mem_closedBall] at hy ⊢
    calc dist (y + d) p ≤ dist (y + d) y + dist y p := dist_triangle _ _ _
      _ ≤ 2 := by rw [dist_self_add_left, hdn]; linarith
  have key := hv.2 (y + d)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, add_sub_cancel_left, hd, inner_smul_right,
    real_inner_self_eq_norm_sq] at key
  have hvv : ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ := by field_simp
  rw [hvv] at key
  have h1 := hC y hy2
  have h2 := hC (y + d) hyd
  rw [Real.norm_eq_abs, abs_le] at h1 h2
  linarith

end DCAExtrapC

open DCAExtrapC in
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {g : E → EReal} {h : E → ℝ} {φ : E → ℝ} {L l δ : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {ξ : ℕ → E}
    (hA1 : DCAExtrap.Assumption1 f g h φ L l) (hrun : DCAExtrap.IsDCAeRun f g h φ L l δ x β ξ)
    (xstar : E) (hx : MapClusterPt xstar atTop x) :
    DCAExtrap.IsCriticalPoint f g h xstar := by
  obtain ⟨ψ, hψ, hψt⟩ := hx.tendsto_subseq
  have hd := (DCAExtrap.theorem_3_1_b hA1 hrun).2
  set k : ℕ → ℕ := fun j => ψ (j + 1) - 1 with hk
  have hk1 : ∀ j, k j + 1 = ψ (j + 1) := fun j => by
    have := hψ.id_le (j + 1); show ψ (j + 1) - 1 + 1 = ψ (j + 1); simp only [id] at this; omega
  have hkt : Tendsto k atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) tendsto_id
    have := hψ.id_le (j + 1); show j ≤ ψ (j + 1) - 1; simp only [id] at this; omega
  have hk1t : Tendsto (fun j => k j + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hkt
  -- convergence of x^{k+1}, x^k, x^{k-1}
  have h1 : Tendsto (fun j => x (k j + 1)) atTop (𝓝 xstar) := by
    simp only [hk1]
    exact hψt.comp (tendsto_add_atTop_nat 1)
  have hprev : ∀ (m : ℕ → ℕ), Tendsto m atTop atTop →
      Tendsto (fun j => x (m j)) atTop (𝓝 xstar) →
      Tendsto (fun j => prev x (m j)) atTop (𝓝 xstar) := by
    intro m hm hxm
    rw [tendsto_iff_norm_sub_tendsto_zero] at hxm ⊢
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (by simpa using hxm.add (hd.comp hm))
    calc ‖prev x (m j) - xstar‖ = ‖(x (m j) - xstar) - (x (m j) - prev x (m j))‖ := by
          congr 1; abel
      _ ≤ ‖x (m j) - xstar‖ + ‖x (m j) - prev x (m j)‖ := norm_sub_le _ _
  have h2 : Tendsto (fun j => x (k j)) atTop (𝓝 xstar) := by
    have := hprev _ hk1t h1
    simpa [prev] using this
  have h0 : Tendsto (fun j => prev x (k j)) atTop (𝓝 xstar) := hprev _ hkt h2
  -- the extrapolated points converge
  obtain ⟨ρ, hρ, hs⟩ := hA1.φ_strongConvex
  have hφd : Differentiable ℝ φ := hA1.φ_contDiff.differentiable one_ne_zero
  have hL := hA1.L_pos
  have hl := hA1.l_nonneg
  have hδ := hrun.δ_lt_one
  have hδ0 := hrun.δ_pos
  have hB : Tendsto (fun j => bregman φ (prev x (k j)) (x (k j))) atTop (𝓝 0) := by
    have := ((bregman_continuous hA1.φ_contDiff).tendsto (xstar, xstar)).comp (h0.prodMk_nhds h2)
    have hz : bregman φ xstar xstar = 0 := by simp [bregman]
    rw [hz] at this
    exact this
  have h3 : Tendsto (fun j => extrap x β (k j)) atTop (𝓝 xstar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at h2 ⊢
    set C := 2 * δ * L / (ρ * (L + l)) with hC
    have hsq : Tendsto (fun j => ‖x (k j) - extrap x β (k j)‖) atTop (𝓝 0) := by
      have hlim : Tendsto (fun j => Real.sqrt (C * bregman φ (prev x (k j)) (x (k j)))) atTop
          (𝓝 0) := by
        have hB' := hB.const_mul C
        rw [mul_zero] at hB'
        have := (Real.continuous_sqrt.tendsto 0).comp hB'
        rw [Real.sqrt_zero] at this
        exact this
      refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hlim
      have hlo := bregman_lower hφd hs (x (k j)) (extrap x β (k j))
      have hex := hrun.extrap_cond (k j)
      have hpos : 0 < ρ * (L + l) := by positivity
      have : ‖x (k j) - extrap x β (k j)‖ ^ 2 ≤ C * bregman φ (prev x (k j)) (x (k j)) := by
        rw [hC, div_mul_eq_mul_div, le_div_iff₀ hpos]
        nlinarith
      simpa using Real.abs_le_sqrt this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) (by simpa using h2.add hsq)
    calc ‖extrap x β (k j) - xstar‖ = ‖(x (k j) - xstar) - (x (k j) - extrap x β (k j))‖ := by
          congr 1; abel
      _ ≤ ‖x (k j) - xstar‖ + ‖x (k j) - extrap x β (k j)‖ := norm_sub_le _ _
  -- bounded subgradients, extract a convergent subsequence
  obtain ⟨M, hM⟩ := subgrad_bounded hA1.h_convex.locallyLipschitz.continuous xstar
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (h2.eventually (Metric.closedBall_mem_nhds xstar one_pos))
  obtain ⟨ξs, -, θ, hθ, hθt⟩ := tendsto_subseq_of_bounded (x := fun j => ξ (k (j + J)))
    (Metric.isBounded_closedBall (x := (0 : E)) (r := M)) (fun j => by
      rw [mem_closedBall_zero_iff]
      exact hM _ (hJ _ (Nat.le_add_left J j)) _ (hrun.ξ_mem _))
  have hθJ : Tendsto (fun i => θ i + J) atTop atTop :=
    (tendsto_add_atTop_nat J).comp hθ.tendsto_atTop
  exact crit_of_seq hA1 hrun (fun i => k (θ i + J)) xstar ξs (h1.comp hθJ) (h2.comp hθJ)
    (h3.comp hθJ) hθt
