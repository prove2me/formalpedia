-- Prove2me | solution 1 for WassMMSE.FW.eq_6_11
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T22:39:54.193153+00:00
-- url     : https://prove2.me/submissions/bf86eb27-4ab0-41a2-b443-711bd142214b

import Definitions.hex_02.hex_2f.Def_WassMMSE_FW_Setting
open scoped RealInnerProductSpace
open WassMMSE.FW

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
theorem solution
    {K : ℕ} {d : Fin K → ℕ} {S : Set (BlockSpace K d)}
    {Sk : (k : Fin K) → Set (EuclideanSpace ℝ (Fin (d k)))}
    {f : BlockSpace K d → ℝ} {F : BlockSpace K d → BlockSpace K d} {δ : ℝ}
    (hS : IsBlockFeasibleSet S Sk) (hf : IsConvexDiffObjective S f)
    (hF : IsInexactOracle S f F δ)
    {βm1 τ ζ : ℝ} {s : ℕ → BlockSpace K d} {βt ηt : ℕ → ℝ}
    (hrun : IsFAFWRun S f F βm1 τ ζ s βt ηt) {fstar : ℝ} (hfstar : IsLeast (f '' S) fstar)
    (t : ℕ) (hcase : 1 ≤ fwGap f F (s t) / (βt t * ‖fwDirection F (s t)‖ ^ 2)) :
    f (s (t + 1)) - fstar ≤ -(fwGap f F (s t) / 2) + (f (s t) - fstar) ∧
      f (s (t + 1)) - fstar ≤ (1 - δ / 2) * (f (s t) - fstar) := by
  have hs := fw_run_mem hrun hf.1.1 hF t
  have hpos := fw_run_pos hrun t
  obtain ⟨⟨j, hj, ha, hn⟩, hη, hnext⟩ := hrun.2.2.2.2 t
  let G := fwGap f F (s t)
  let B := βt t * ‖fwDirection F (s t)‖ ^ 2
  have hB₀ : 0 ≤ B := mul_nonneg hpos.le (sq_nonneg _)
  have hB : 0 < B := lt_of_le_of_ne hB₀ (by
    intro hc
    change 1 ≤ G / B at hcase
    rw [← hc, div_zero] at hcase
    norm_num at hcase)
  have hBG : B ≤ G := by
    have h := (le_div_iff₀ hB).mp hcase
    simpa only [one_mul] using h
  have hstep : ηt t = 1 := by
    rw [hη]
    exact min_eq_left hcase
  unfold LineSearchAccepts at ha
  rw [← hη, ← hnext, hstep] at ha
  have hfirst : f (s (t+1)) - fstar ≤ -(G/2) + (f (s t) - fstar) := by
    dsimp [B, G] at hBG ⊢
    nlinarith only [ha, hBG]
  refine ⟨hfirst, ?_⟩
  obtain ⟨y, hy, hyval⟩ := hfstar.1
  have htan := fw_tangent hf hs hy
  rw [hyval] at htan
  have hor := (hF.2.2 (s t) hs).2 y hy
  have hscaled := mul_le_mul_of_nonneg_left htan hF.1
  have hG : δ * (f (s t) - fstar) ≤ G := by
    unfold G fwGap fwDirection
    linarith only [hscaled, hor]
  nlinarith only [hG, hfirst]

#print axioms solution
