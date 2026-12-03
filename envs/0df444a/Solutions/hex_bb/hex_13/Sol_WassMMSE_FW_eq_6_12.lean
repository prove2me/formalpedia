-- Prove2me | solution 1 for WassMMSE.FW.eq_6_12
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T22:42:28.78996+00:00
-- url     : https://prove2.me/submissions/9584b9a1-76a8-4cb2-b477-6423306c18c7

import Definitions.hex_02.hex_2f.Def_WassMMSE_FW_Setting
open scoped RealInnerProductSpace
open WassMMSE.FW

private theorem fw_smooth_generic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ} {F : E → E} {δ β : ℝ}
    (hf : IsConvexDiffObjective S f) (hF : IsInexactOracle S f F δ)
    (hβ : IsSmoothOn S f β) {s : E} (hs : s ∈ S) :
    0 ≤ fwGap f F s ∧
      ∀ η ∈ Set.Icc (0 : ℝ) 1,
        f (s + η • fwDirection F s)
          ≤ f s - η * fwGap f F s + η ^ 2 * β / 2 * ‖fwDirection F s‖ ^ 2 := by
  have ho := hF.2.2 s hs
  constructor
  · have hh := ho.2 s hs
    simp only [sub_self, inner_zero_left, mul_zero] at hh
    exact neg_nonneg.mpr hh
  intro η hη
  let v := fwDirection F s
  let x : ℝ → E := fun t => s + t • v
  have hx (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : x t ∈ S := by
    have hb := hf.1.1 hs ho.1 (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel (1 : ℝ) t)
    convert hb using 1
    dsimp [x, v, fwDirection]
    rw [sub_smul, one_smul, smul_sub]
    abel
  let c := ⟪v, gradient f s⟫
  let C := β * ‖v‖ ^ 2
  let R : ℝ → ℝ := fun t => f (x t) - t * c - C / 2 * t ^ 2
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun a => f (x a)) ⟪v, gradient f (x t)⟫ t := by
    have hline : HasDerivAt x v t := by
      simpa [x] using ((hasDerivAt_id t).smul_const v).const_add s
    have hfg := (hf.2 (x t) (hx t ht)).hasGradientAt
    have hcomp := hfg.hasFDerivAt.comp_hasDerivAt t hline
    change HasDerivAt (fun a => f (x a)) ⟪gradient f (x t), v⟫ t at hcomp
    rwa [real_inner_comm] at hcomp
  have hR (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt R (⟪v, gradient f (x t)⟫ - c - C * t) t := by
    have hh := ((hd t ht).sub ((hasDerivAt_id t).mul_const c)).sub
      (((hasDerivAt_id t).fun_pow 2).const_mul (C / 2))
    change HasDerivAt R _ t at hh
    convert hh using 1 <;> norm_num [id] <;> ring
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ⟪v, gradient f (x t)⟫ - c - C * t ≤ 0 := by
    have hb := hβ.2 (x t) (hx t ht) s hs
    have hdist : ‖x t - s‖ = t * ‖v‖ := by
      dsimp [x]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    rw [hdist] at hb
    have hinner := real_inner_le_norm v (gradient f (x t) - gradient f s)
    rw [inner_sub_right] at hinner
    have hm := mul_le_mul_of_nonneg_left hb (norm_nonneg v)
    dsimp [c, C]
    nlinarith only [hinner, hm]
  have hanti : AntitoneOn R (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro t ht
      exact (hR t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hR t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hR t (interior_subset ht)).deriv]
      exact hbound t (interior_subset ht)
  have hr := hanti (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩) hη hη.1
  change f (s + η • v) - η * c - C / 2 * η ^ 2 ≤
    f (s + (0 : ℝ) • v) - 0 * c - C / 2 * (0 : ℝ)^2 at hr
  simp only [zero_smul, add_zero, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, sub_zero] at hr
  dsimp only [c, C] at hr
  change f (s + η • v) ≤ f s - η * (-⟪v, gradient f s⟫) + η ^ 2 * β / 2 * ‖v‖ ^ 2
  nlinarith only [hr]

private theorem fw_accept_of_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ} {F : E → E} {δ β b : ℝ}
    (hf : IsConvexDiffObjective S f) (hF : IsInexactOracle S f F δ)
    (hβ : IsSmoothOn S f β) {s : E} (hs : s ∈ S) (hb : β ≤ b) :
    LineSearchAccepts f F s b := by
  obtain ⟨hg, hstep⟩ := fw_smooth_generic hf hF hβ hs
  let a := fwStep f F s b
  have ha : a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg hg
      (mul_nonneg (hβ.1.le.trans hb) (sq_nonneg _))), min_le_left ..⟩
  have hh := hstep a ha
  have hcoeff := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
  have hcoef := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hcoeff (by norm_num : (0 : ℝ) ≤ 2))
    (sq_nonneg ‖fwDirection F s‖)
  exact hh.trans (add_le_add_right hcoef _)

private theorem fw_gap_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ} {F : E → E} {δ : ℝ}
    (hF : IsInexactOracle S f F δ) {s : E} (hs : s ∈ S) : 0 ≤ fwGap f F s := by
  have h := (hF.2.2 s hs).2 s hs
  simp only [sub_self, inner_zero_left, mul_zero] at h
  exact neg_nonneg.mpr h

private theorem fw_mem_segment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    x + a • (y - x) ∈ S := by
  have h := hS hx hy (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel (1 : ℝ) a)
  convert h using 1
  rw [sub_smul, one_smul, smul_sub]
  abel

private theorem fw_run_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ} {F : E → E} {b τ ζ : ℝ}
    {s : ℕ → E} {β η : ℕ → ℝ} (h : IsFAFWRun S f F b τ ζ s β η) :
    ∀ t, 0 < β t := by
  have hz : 0 < ζ := lt_trans zero_lt_one h.2.2.1
  have hτ : 0 < τ := lt_trans zero_lt_one h.2.1
  intro t
  induction t with
  | zero =>
    obtain ⟨j, hj, _, _⟩ := (h.2.2.2.2 0).1
    rw [hj]
    exact mul_pos (div_pos h.1 hz) (pow_pos hτ _)
  | succ t ih =>
    obtain ⟨j, hj, _, _⟩ := (h.2.2.2.2 (t+1)).1
    rw [hj]
    exact mul_pos (div_pos ih hz) (pow_pos hτ _)

private theorem fw_run_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ} {F : E → E} {b τ ζ δ : ℝ}
    {s : ℕ → E} {β η : ℕ → ℝ} (h : IsFAFWRun S f F b τ ζ s β η)
    (hS : Convex ℝ S) (hF : IsInexactOracle S f F δ) :
    ∀ t, s t ∈ S := by
  intro t
  induction t with
  | zero => exact h.2.2.2.1
  | succ t ih =>
    obtain ⟨_, hs, hn⟩ := h.2.2.2.2 t
    have hstep : η t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hs]
      exact ⟨le_min zero_le_one (div_nonneg (fw_gap_nonneg hF ih)
        (mul_nonneg (fw_run_pos h t).le (sq_nonneg _))), min_le_left ..⟩
    rw [hn]
    exact fw_mem_segment hS ih (hF.2.2 (s t) ih).1 hstep


private theorem fw_tangent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ} (hf : IsConvexDiffObjective S f)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ⟪y - x, gradient f x⟫ ≤ f y - f x := by
  let z : ℝ → E := fun a => x + a • (y - x)
  let g : ℝ → ℝ := fun a => f (z a)
  have hz (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) : z a ∈ S :=
    fw_mem_segment hf.1.1 hx hy ha
  have hgc : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro a ha b hb u v hu hv huv
    have he : z (u • a + v • b) = u • z a + v • z b := by
      dsimp [z]
      rw [smul_add, smul_add]
      change x + (u*a + v*b) • (y-x) = _
      rw [add_smul, mul_smul, mul_smul]
      have hxx : x = u • x + v • x := by rw [← add_smul, huv, one_smul]
      calc
        x + (u • a • (y-x) + v • b • (y-x)) =
            (u • x + v • x) + (u • a • (y-x) + v • b • (y-x)) :=
          congrArg (fun w => w + (u • a • (y-x) + v • b • (y-x))) hxx
        _ = _ := by abel
    change f (z (u • a + v • b)) ≤ u • f (z a) + v • f (z b)
    rw [he]
    exact hf.1.2 (hz a ha) (hz b hb) hu hv huv
  have hz0 : z 0 = x := by simp [z]
  have hz1 : z 1 = y := by simp [z]
  have hline : HasDerivAt z (y-x) 0 := by
    simpa [z] using ((hasDerivAt_id (0 : ℝ)).smul_const (y-x)).const_add x
  have hfd := (hf.2 x hx).hasGradientAt.hasFDerivAt
  rw [← hz0] at hfd
  have hgd : HasDerivAt g ⟪y-x,gradient f x⟫ 0 := by
    have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
    rw [hz0] at hcomp
    change HasDerivAt g ⟪gradient f x, y-x⟫ 0 at hcomp
    rwa [real_inner_comm] at hcomp
  have h := hgc.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by simp) zero_lt_one hgd
  simpa [slope, g, hz0, hz1] using h

private theorem fw_dual_gap
    {K : ℕ} {d : Fin K → ℕ} {S : Set (BlockSpace K d)}
    {Sk : (k : Fin K) → Set (EuclideanSpace ℝ (Fin (d k)))}
    {f : BlockSpace K d → ℝ} {F : BlockSpace K d → BlockSpace K d} {δ : ℝ}
    (hS : IsBlockFeasibleSet S Sk) (hf : IsConvexDiffObjective S f)
    (hF : IsInexactOracle S f F δ)
    {fstar : ℝ} (hfstar : IsLeast (f '' S) fstar) {s : BlockSpace K d} (hs : s ∈ S) :
    δ * (f s - fstar) ≤ fwGap f F s := by
  obtain ⟨y, hy, hyval⟩ := hfstar.1
  have htan := fw_tangent hf hs hy
  rw [hyval] at htan
  have hor := (hF.2.2 s hs).2 y hy
  have hscaled := mul_le_mul_of_nonneg_left htan hF.1
  unfold fwGap fwDirection
  linarith only [hscaled, hor]


private theorem fw_beta_bound
    {K : ℕ} {d : Fin K → ℕ} {S : Set (BlockSpace K d)}
    {Sk : (k : Fin K) → Set (EuclideanSpace ℝ (Fin (d k)))}
    {f : BlockSpace K d → ℝ} {F : BlockSpace K d → BlockSpace K d} {δ : ℝ}
    (hS : IsBlockFeasibleSet S Sk) (hf : IsConvexDiffObjective S f)
    (hF : IsInexactOracle S f F δ)
    {β : ℝ} (hβ : IsSmoothOn S f β)
    {βm1 τ ζ : ℝ} {s : ℕ → BlockSpace K d} {βt ηt : ℕ → ℝ}
    (hrun : IsFAFWRun S f F βm1 τ ζ s βt ηt) :
    ∀ t : ℕ, βt t ≤ max (τ * β) βm1 := by
  have hmem := fw_run_mem hrun hf.1.1 hF
  have hpos := fw_run_pos hrun
  let B := max (τ * β) βm1
  intro t
  have hsingle (i : ℕ) (hi : prevBeta βm1 βt i ≤ B)
      (hp : 0 < prevBeta βm1 βt i) : βt i ≤ B := by
    obtain ⟨j, hj, _, hmin⟩ := (hrun.2.2.2.2 i).1
    cases j with
    | zero =>
      rw [hj, pow_zero, mul_one]
      exact ((div_le_iff₀ (lt_trans zero_lt_one hrun.2.2.1)).2
        (by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hrun.2.2.1.le)])).trans hi
    | succ k =>
      have hk := hmin k (Nat.lt_succ_self k)
      have hlt : prevBeta βm1 βt i / ζ * τ ^ k < β :=
        lt_of_not_ge (fun hge => hk (fw_accept_of_ge hf hF hβ (hmem i) hge))
      rw [hj, pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hlt.le (lt_trans zero_lt_one hrun.2.1).le).trans
        (by dsimp [B]; rw [mul_comm β τ]; exact le_max_left ..)
  induction t with
  | zero => exact hsingle 0 (le_max_right ..) hrun.1
  | succ t ih => exact hsingle (t+1) ih (hpos t)


private theorem fw_block_gap
    {K : ℕ} {d : Fin K → ℕ} {S : Set (BlockSpace K d)}
    {Sk : (k : Fin K) → Set (EuclideanSpace ℝ (Fin (d k)))}
    {f : BlockSpace K d → ℝ} {F : BlockSpace K d → BlockSpace K d} {δ : ℝ}
    (hS : IsBlockFeasibleSet S Sk) (_hf : IsConvexDiffObjective S f)
    (hF : IsInexactOracle S f F δ)
    {α : ℝ} (hα : IsStronglyConvexWrt S Sk f α) {s : BlockSpace K d} (hs : s ∈ S)
    (hgrad : ∀ k : Fin K, gradient f s k ≠ 0) :
    ∀ θ ∈ Set.Icc (0 : ℝ) 1, δ * θ < 1 → ∀ m : ℝ, (∀ k : Fin K, m ≤ ‖gradient f s k‖) →
      α / 2 * ‖F s - s‖ ^ 2 * m * (δ * θ * (1 - θ) / (1 - δ * θ)) ≤ fwGap f F s := by
  intro θ hθ hden m hm
  let g := gradient f s
  let D := F s-s
  let c := θ*(1-θ)*(α/2)
  let z : BlockSpace K d := WithLp.toLp 2 fun k =>
    (1-θ) • s k + (1-(1-θ)) • F s k
      - ((1-θ)*(1-(1-θ))*(α/2)*‖s k-F s k‖^2) • (‖g k‖⁻¹ • g k)
  have hz : z ∈ S := by
    rw [hS.1]
    change ∀ k, z k ∈ Sk k
    intro k
    exact hα.2 s hs (F s) (hF.2.2 s hs).1 (1-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ k
  have hscalar (k : Fin K) : ⟪(z-s) k, g k⟫ =
      θ * ⟪D k,g k⟫ - c*(‖D k‖^2*‖g k‖) := by
    have hd : D k = F s k-s k := rfl
    have hsq : ‖s k-F s k‖ = ‖D k‖ := by rw [hd, norm_sub_rev]
    have hn : ‖g k‖ ≠ 0 := norm_ne_zero_iff.mpr (hgrad k)
    have hreo : (z-s) k = θ • D k - (c*‖D k‖^2) • (‖g k‖⁻¹ • g k) := by
      change (1-θ) • s k + (1-(1-θ)) • F s k
        - ((1-θ)*(1-(1-θ))*(α/2)*‖s k-F s k‖^2) • (‖g k‖⁻¹ • g k) - s k = _
      rw [hsq, hd, show 1-(1-θ)=θ by ring,
        show (1-θ)*θ*(α/2)=c by dsimp [c]; ring]
      module
    rw [hreo, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have he : ⟪z-s,g⟫ =
      θ*⟪D,g⟫-c*(∑ k : Fin K, ‖D k‖^2*‖g k‖) := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp_rw [hscalar]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hprod : m*‖D‖^2 ≤ ∑ k : Fin K, ‖D k‖^2*‖g k‖ := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hm k) (sq_nonneg ‖D k‖)
  have hor := (hF.2.2 s hs).2 z hz
  change ⟪D,g⟫ ≤ δ*⟪z-s,g⟫ at hor
  rw [he] at hor
  have hc : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)) (by linarith [hα.1])
  have hscale := mul_le_mul_of_nonneg_left hprod (mul_nonneg hF.1 hc)
  have hb : δ*c*(m*‖D‖^2) ≤ (-⟪D,g⟫)*(1-δ*θ) := by nlinarith only [hor,hscale]
  have heq : α/2*‖D‖^2*m*(δ*θ*(1-θ)/(1-δ*θ)) =
      (δ*c*(m*‖D‖^2))/(1-δ*θ) := by dsimp [c]; ring
  change α/2*‖D‖^2*m*(δ*θ*(1-θ)/(1-δ*θ)) ≤ -⟪D,g⟫
  rw [heq, div_le_iff₀ (sub_pos.mpr hden)]
  exact hb




private theorem fw_corrected_gap
    {K : ℕ} {d : Fin K → ℕ} {S : Set (BlockSpace K d)}
    {Sk : (k : Fin K) → Set (EuclideanSpace ℝ (Fin (d k)))}
    {f : BlockSpace K d → ℝ} {F : BlockSpace K d → BlockSpace K d} {δ : ℝ}
    (hS : IsBlockFeasibleSet S Sk) (hf : IsConvexDiffObjective S f)
    (hF : IsInexactOracle S f F δ)
    {α : ℝ} (hα : IsStronglyConvexWrt S Sk f α) (hδ : 0 < δ) {s : BlockSpace K d} (hs : s ∈ S)
    (hgrad : ∀ k : Fin K, gradient f s k ≠ 0) :
    ∀ m : ℝ, (∀ k : Fin K, m ≤ ‖gradient f s k‖) →
      (1 - Real.sqrt (1 - δ)) ^ 2 * α / (2 * δ) * ‖fwDirection F s‖ ^ 2 * m ≤ fwGap f F s := by
  intro m hm
  let D := fwDirection F s
  let P := α / 2 * ‖D‖ ^ 2 * m
  let G := fwGap f F s
  have hG : 0 ≤ G := by
    have h := (hF.2.2 s hs).2 s hs
    simp only [sub_self, inner_zero_left, mul_zero] at h
    exact neg_nonneg.mpr h
  have hp (θ : ℝ) (ht : θ ∈ Set.Icc (0 : ℝ) 1) (hd : δ * θ < 1) :
      P * (δ * θ * (1 - θ) / (1 - δ * θ)) ≤ G := by
    have h := fw_block_gap hS hf hF hα hs hgrad θ ht hd m hm
    simpa only [P, D, G, fwDirection] using h
  have hδ1 := hF.2.1
  by_cases he : δ = 1
  · have hPg : P ≤ G := by
      by_contra! hh
      have hP : 0 < P := hG.trans_lt hh
      let t := (G/P + 1) / 2
      have hgp : 0 ≤ G / P := div_nonneg hG hP.le
      have hgl : G / P < 1 := (div_lt_one hP).2 hh
      have ht0 : 0 ≤ t := by dsimp [t]; linarith
      have ht1 : t < 1 := by dsimp [t]; linarith
      have hgt : G / P < t := by dsimp [t]; linarith
      have h := hp t ⟨ht0, ht1.le⟩ (by rw [he, one_mul]; exact ht1)
      rw [he, one_mul, mul_div_cancel_right₀ _ (sub_ne_zero.mpr ht1.ne')] at h
      exact (not_lt_of_ge h) (by
        simpa [mul_comm] using ((div_lt_iff₀ hP).mp hgt))
    simpa [he, P, D, G] using hPg
  · let r := Real.sqrt (1 - δ)
    have hr0 : 0 < r := Real.sqrt_pos.2 (sub_pos.mpr (lt_of_le_of_ne hδ1 he))
    have hr2 : r ^ 2 = 1 - δ := Real.sq_sqrt (sub_nonneg.mpr hδ1)
    let t : ℝ := 1 / (1 + r)
    have h1r : 0 < 1 + r := by linarith
    have ht0 : 0 ≤ t := div_nonneg zero_le_one h1r.le
    have ht1 : t ≤ 1 := (div_le_one h1r).2 (by linarith)
    have hdt : δ*t < 1 := calc
      δ*t ≤ δ*1 := mul_le_mul_of_nonneg_left ht1 hδ.le
      _ < 1 := by simpa using lt_of_le_of_ne hδ1 he
    have hrt : δ * t = 1-r := by
      dsimp [t]
      field_simp
      nlinarith only [hr2]
    have htr : (1-t) * (1+r) = r := by
      dsimp [t]
      field_simp
      <;> ring
    have heval : δ * t * (1 - t) / (1 - δ * t) = (1 - r)^2 / δ := by
      apply (div_eq_div_iff (sub_ne_zero.mpr hdt.ne') hδ.ne').2
      rw [hrt]
      have hfactor : δ = (1 - r) * (1 + r) := by nlinarith only [hr2]
      calc
        (1-r)*(1-t)*δ = (1-r)^2*((1-t)*(1+r)) := by rw [hfactor]; ring
        _ = (1-r)^2*(1-(1-r)) := by rw [htr]; ring
    have h := hp t ⟨ht0, ht1⟩ hdt
    rw [heval] at h
    change (1-r)^2 * α / (2*δ) * ‖D‖^2 * m ≤ G
    convert h using 1 <;> dsimp [P] <;> field_simp <;> ring


theorem solution
    {K : ℕ} {d : Fin K → ℕ} {S : Set (BlockSpace K d)}
    {Sk : (k : Fin K) → Set (EuclideanSpace ℝ (Fin (d k)))}
    {f : BlockSpace K d → ℝ} {F : BlockSpace K d → BlockSpace K d} {δ : ℝ}
    (hS : IsBlockFeasibleSet S Sk) (hf : IsConvexDiffObjective S f)
    (hF : IsInexactOracle S f F δ)
    {β α ε : ℝ} (hβ : IsSmoothOn S f β) (hα : IsStronglyConvexWrt S Sk f α) (hε : IsSteep S f ε)
    {βm1 τ ζ : ℝ} {s : ℕ → BlockSpace K d} {βt ηt : ℕ → ℝ}
    (hrun : IsFAFWRun S f F βm1 τ ζ s βt ηt) {fstar : ℝ} (hfstar : IsLeast (f '' S) fstar)
    (t : ℕ) (hcase : fwGap f F (s t) / (βt t * ‖fwDirection F (s t)‖ ^ 2) < 1) :
    f (s (t + 1)) - fstar
      ≤ (1 - (1 - Real.sqrt (1 - δ)) ^ 2 * α * ε / (4 * max (τ * β) βm1)) * (f (s t) - fstar) := by
  have hs := fw_run_mem hrun hf.1.1 hF t
  have hbt := fw_run_pos hrun t
  let L := max (τ * β) βm1
  have hL : 0 < L := hrun.1.trans_le (le_max_right ..)
  have hbL : βt t ≤ L := fw_beta_bound hS hf hF hβ hrun t
  let D := fwDirection F (s t)
  let G := fwGap f F (s t)
  let H := f (s t) - fstar
  let H' := f (s (t+1)) - fstar
  let N := ‖D‖ ^ 2
  let B := βt t * N
  let C := (1 - Real.sqrt (1-δ))^2 * α * ε
  have hN : 0 ≤ N := sq_nonneg _
  have hB : 0 ≤ B := mul_nonneg hbt.le hN
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (sq_nonneg _) hα.1.le) hε.1.le
  have hG : 0 ≤ G := fw_gap_nonneg hF hs
  have hH : 0 ≤ H := sub_nonneg.mpr (hfstar.2 ⟨s t, hs, rfl⟩)
  have hdG : δ * H ≤ G := fw_dual_gap hS hf hF hfstar hs
  obtain ⟨⟨j, hj, ha, hmin⟩, hη, hnext⟩ := hrun.2.2.2.2 t
  have hstep : ηt t = G / B := by
    rw [hη]
    exact min_eq_right hcase.le
  unfold LineSearchAccepts at ha
  rw [← hη, ← hnext, hstep] at ha
  have hdesc : H' ≤ H - (G/B)*G + (G/B)^2 * B / 2 := by
    dsimp [H', H, G, B, N, D] at ha ⊢
    nlinarith only [ha]
  change H' ≤ (1-C/(4*L))*H
  by_cases hd : δ = 0
  · have hc : C = 0 := by simp [C, hd]
    rw [hc, zero_div, sub_zero, one_mul]
    by_cases hzero : B = 0
    · simpa [hzero] using hdesc
    · have hmul : (G/B)^2 * B = (G/B)*G := by field_simp <;> ring
      rw [hmul] at hdesc
      have hn := mul_nonneg (div_nonneg hG hB) hG
      linarith only [hdesc, hn]
  · have hdpos : 0 < δ := lt_of_le_of_ne hF.1 (Ne.symm hd)
    by_cases hzero : B = 0
    · have hN0 : N = 0 := (mul_eq_zero.mp hzero).resolve_left hbt.ne'
      have hD0 : D = 0 := (norm_eq_zero.mp (by
        have hh : ‖D‖ ^ 2 = 0 := hN0
        nlinarith only [hh, norm_nonneg D]))
      have hG0 : G = 0 := by change -⟪D, gradient f (s t)⟫ = 0; simp [hD0]
      have hH0 : H = 0 := le_antisymm (by
        rw [hG0] at hdG
        by_contra! hh
        exact (not_lt_of_ge hdG) (mul_pos hdpos hh)) hH
      simpa [hzero, hH0] using hdesc
    · have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hzero)
      have hNp : 0 < N := by
        exact lt_of_le_of_ne hN (by intro hn; apply hzero; change βt t * N = 0; rw [← hn, mul_zero])
      have hgrad (k : Fin K) : gradient f (s t) k ≠ 0 := by
        intro he
        have hh := hε.2 (s t) hs k
        simp [he] at hh
        exact (not_le_of_gt hε.1) hh
      have hh := fw_corrected_gap hS hf hF hα hdpos hs hgrad ε (hε.2 (s t) hs)
      have hgap2 : C/(2*δ)*N ≤ G := by
        convert hh using 1 <;> simp [C,N,D,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
      have hr : C/(2*δ*L) ≤ G/B := by
        refine (le_div_iff₀ hBp).2 ?_
        have hratio : (βt t)/L ≤ 1 := (div_le_one hL).2 hbL
        have hp : (C/(2*δ)*N)*(βt t/L) ≤ C/(2*δ)*N :=
          (mul_le_mul_of_nonneg_left hratio (mul_nonneg
            (div_nonneg hC (by positivity)) hN)).trans_eq (mul_one _)
        have hfactor : C/(2*δ*L)*B = C/(2*δ)*N*(βt t/L) := by
          dsimp [B]
          field_simp <;> ring
        rw [hfactor]
        exact hp.trans hgap2
      have hp1 := mul_le_mul_of_nonneg_right hr hG
      have hp2 := mul_le_mul_of_nonneg_left hdG
        (div_nonneg hC (by positivity : 0 ≤ 2*δ*L))
      have heq : C/(2*δ*L)*(δ*H) = 2*(C/(4*L)*H) := by field_simp <;> ring
      rw [heq] at hp2
      have hmul : (G/B)^2 * B = (G/B)*G := by field_simp <;> ring
      rw [hmul] at hdesc
      nlinarith only [hdesc, hp1, hp2]

#print axioms solution
