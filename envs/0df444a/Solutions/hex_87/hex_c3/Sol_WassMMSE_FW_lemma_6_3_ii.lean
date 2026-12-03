-- Prove2me | solution 1 for WassMMSE.FW.lemma_6_3_ii
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T22:41:14.815976+00:00
-- url     : https://prove2.me/submissions/c43b3c1b-ba0d-439d-99af-0651f22c304b

import Definitions.hex_02.hex_2f.Def_WassMMSE_FW_Setting
open scoped RealInnerProductSpace
open WassMMSE.FW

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



theorem solution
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

#print axioms solution
