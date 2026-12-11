-- Prove2me | solution 1 for Lee2026.thm51b
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:17:19.851533+00:00
-- url     : https://prove2.me/submissions/40aa63bd-8b68-4ec3-b8a5-488d8c842331

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib

open Lee2026 RealInnerProductSpace

private lemma weak_duality {d n : ℕ} (X0 : Finset (EuclideanSpace ℝ (Fin n))) (hX0 : X0.Nonempty)
    (c : EuclideanSpace ℝ (Fin n)) (E : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ orthant d)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ convexHull ℝ (X0 : Set (EuclideanSpace ℝ (Fin n))))
    (hfeas : Feasible E h x) :
    dualFun X0 hX0 c E h v ≤ ⟪c, x⟫ := by
  let m := X0.inf' hX0 (fun z => ⟪c, z⟫ - ⟪v, E z⟫)
  have hm_conv : ∀ z ∈ convexHull ℝ (X0 : Set (EuclideanSpace ℝ (Fin n))),
      m ≤ ⟪c, z⟫ - ⟪v, E z⟫ := by
    intro z hz
    refine (convexHull_min (t := {z : EuclideanSpace ℝ (Fin n) | m ≤ ⟪c, z⟫ - ⟪v, E z⟫}) ?_ ?_) hz
    · intro w hw
      exact Finset.inf'_le (fun w => ⟪c, w⟫ - ⟪v, E w⟫) hw
    · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      change m ≤ ⟪c, a • z₁ + b • z₂⟫ - ⟪v, E (a • z₁ + b • z₂)⟫
      rw [map_add, map_smul, map_smul, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
      have h1 : a * m ≤ a * (⟪c, z₁⟫ - ⟪v, E z₁⟫) := mul_le_mul_of_nonneg_left hz₁ ha
      have h2 : b * m ≤ b * (⟪c, z₂⟫ - ⟪v, E z₂⟫) := mul_le_mul_of_nonneg_left hz₂ hb
      calc m = (a + b) * m := by rw [hab, one_mul]
        _ = a * m + b * m := by ring
        _ ≤ a * (⟪c, z₁⟫ - ⟪v, E z₁⟫) + b * (⟪c, z₂⟫ - ⟪v, E z₂⟫) := add_le_add h1 h2
        _ = a * ⟪c, z₁⟫ + b * ⟪c, z₂⟫ - (a * ⟪v, E z₁⟫ + b * ⟪v, E z₂⟫) := by ring
  have hmx := hm_conv x hx
  have h_inner_le : ⟪v, h⟫ - ⟪v, E x⟫ ≤ 0 := by
    rw [← inner_sub_right, PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ => ?_
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hfeas i)) (hv i)
  unfold dualFun
  change ⟪v, h⟫ + m ≤ ⟪c, x⟫
  linarith

theorem solution {d n : ℕ} (X0 : Finset (EuclideanSpace ℝ (Fin n))) (hX0 : X0.Nonempty) (c : EuclideanSpace ℝ (Fin n))
    (E : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d))
    {xb : EuclideanSpace ℝ (Fin n)} (hxb : xb ∈ X0) (hfeas : Feasible E h xb) (hγ : h - E xb ≠ 0)
    {vs δ μ M : ℝ}
    (hvs : (∃ ys ∈ orthant d, dualFun X0 hX0 c E h ys = vs) ∧ ∀ u ∈ orthant d, dualFun X0 hX0 c E h u ≤ vs)
    (hδ : 0 < δ) (hμ : 0 < μ)
    (hμle : ∀ i, (h - E xb) i < 0 → μ ≤ |(h - E xb) i| / ‖h - E xb‖ ^ 2)
    {y : ℕ → EuclideanSpace ℝ (Fin d)} {xs : ℕ → EuclideanSpace ℝ (Fin n)} (hrun : IsRun X0 hX0 c E h (vs + δ) y xs) (k : ℕ)
    (harc : ∀ t : ℝ, 0 ≤ t → posPart (y k + t • (h - E xb)) ∈ regionR X0 c E xb)
    (hM : ∀ i, (h - E xb) i < 0 → y k i ≤ M) :
    ∃ t : ℕ, t ≤ ⌈M / (μ * δ)⌉₊ ∧ y (k + t) = slackZero (h - E xb) (y k) ∧
      ∀ j ≥ t, y (k + j) = y (k + t) ∧ dualFun X0 hX0 c E h (y (k + j)) = vs := by
  let γ := h - E xb
  have hγ_nonpos : ∀ i, γ i ≤ 0 := fun i => sub_nonpos.mpr (hfeas i)
  have hγ_sq_pos : 0 < ‖γ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hγ)
  have hy_orth : ∀ m, y m ∈ orthant d := by
    intro m
    induction m with
    | zero => exact hrun.start
    | succ m _ =>
      rw [hrun.step m]
      intro i
      simp only [Lee2026.posPart, PiLp.toLp_apply]
      exact le_max_right _ _
  have h_posPart_add : ∀ (t₁ t₂ : ℝ), 0 ≤ t₂ →
      posPart (posPart (y k + t₁ • γ) + t₂ • γ) = posPart (y k + (t₁ + t₂) • γ) := by
    intro t₁ t₂ ht₂
    ext i
    simp only [Lee2026.posPart, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hγi : γ i ≤ 0 := hγ_nonpos i
    have hprod : t₂ * γ i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht₂ hγi
    by_cases h1 : y k i + t₁ * γ i ≤ 0
    · rw [max_eq_right h1, zero_add, max_eq_right hprod, max_eq_right (by linarith)]
    · push_neg at h1
      rw [max_eq_left h1.le]
      congr 1
      ring
  have h_dual_arc : ∀ (t : ℝ), 0 ≤ t →
      dualFun X0 hX0 c E h (posPart (y k + t • γ)) = ⟪c, xb⟫ + ⟪posPart (y k + t • γ), γ⟫ := by
    intro t ht
    let u := posPart (y k + t • γ)
    have huR : u ∈ regionR X0 c E xb := harc t ht
    have hinf : X0.inf' hX0 (fun x => ⟪c, x⟫ - ⟪u, E x⟫) = ⟪c, xb⟫ - ⟪u, E xb⟫ := by
      refine le_antisymm (Finset.inf'_le (fun x => ⟪c, x⟫ - ⟪u, E x⟫) hxb) ?_
      refine Finset.le_inf' hX0 _ fun x hx => ?_
      by_cases hxeq : x = xb
      · subst hxeq; exact le_rfl
      · have hpos := huR.2 x hx hxeq
        rw [inner_sub_right, map_sub, inner_sub_right] at hpos
        linarith
    unfold dualFun
    rw [hinf, inner_sub_right]
    ring
  have h_argmin_arc : ∀ (m : ℕ) (t : ℝ), 0 ≤ t → y m = posPart (y k + t • γ) → xs m = xb := by
    intro m t ht hym
    have huR : y m ∈ regionR X0 c E xb := hym ▸ harc t ht
    by_contra hne
    have hpos := huR.2 (xs m) (hrun.mem m) hne
    rw [inner_sub_right, map_sub, inner_sub_right] at hpos
    have hle := hrun.argmin m xb hxb
    linarith
  let t_seq : ℕ → ℝ := Nat.rec 0 (fun j t => t + (vs + δ - dualFun X0 hX0 c E h (y (k + j))) / ‖γ‖ ^ 2)
  have ht_prop : ∀ j : ℕ, 0 ≤ t_seq j ∧ j * (δ / ‖γ‖ ^ 2) ≤ t_seq j ∧
      y (k + j) = posPart (y k + t_seq j • γ) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by dsimp [t_seq]; exact le_rfl, by dsimp [t_seq]; simp, ?_⟩
      ext i
      dsimp [t_seq]
      simp only [zero_smul, add_zero, Lee2026.posPart, PiLp.toLp_apply]
      exact (max_eq_left (hy_orth k i)).symm
    | succ j ih =>
      rcases ih with ⟨htj_nonneg, htj_lb, hyj⟩
      have hdv_le : dualFun X0 hX0 c E h (y (k + j)) ≤ vs := hvs.2 _ (hy_orth (k + j))
      have hstep_pos : 0 < (vs + δ - dualFun X0 hX0 c E h (y (k + j))) / ‖γ‖ ^ 2 :=
        div_pos (by linarith) hγ_sq_pos
      have hstep_lb : δ / ‖γ‖ ^ 2 ≤ (vs + δ - dualFun X0 hX0 c E h (y (k + j))) / ‖γ‖ ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) hγ_sq_pos.le
      have ht_succ_def : t_seq (j + 1) = t_seq j + (vs + δ - dualFun X0 hX0 c E h (y (k + j))) / ‖γ‖ ^ 2 := rfl
      refine ⟨by linarith, ?_, ?_⟩
      · rw [ht_succ_def, Nat.cast_succ]
        linarith
      · rw [← add_assoc, hrun.step (k + j), h_argmin_arc (k + j) (t_seq j) htj_nonneg hyj]
        conv_lhs => arg 1; arg 1; rw [hyj]
        change Lee2026.posPart (Lee2026.posPart (y k + t_seq j • γ) +
          ((vs + δ - dualFun X0 hX0 c E h (y (k + j))) / ‖γ‖ ^ 2) • γ) = Lee2026.posPart (y k + t_seq (j + 1) • γ)
        rw [h_posPart_add (t_seq j) _ hstep_pos.le, ← ht_succ_def]
  let T : ℕ := ⌈M / (μ * δ)⌉₊
  have hT_eq : y (k + T) = slackZero γ (y k) := by
    rcases ht_prop T with ⟨_, hT_lb, hyT⟩
    rw [hyT]
    ext i
    simp only [Lee2026.posPart, slackZero, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hγi : γ i < 0
    · rw [if_pos hγi, max_eq_right]
      have hμi : μ * ‖γ‖ ^ 2 ≤ -γ i := by
        have h1 := hμle i hγi
        rw [abs_of_neg hγi] at h1
        exact (le_div_iff₀ hγ_sq_pos).mp h1
      have hT_ceil : M / (μ * δ) ≤ (T : ℝ) := Nat.le_ceil _
      have hT_mul : M ≤ (T : ℝ) * (μ * δ) := (div_le_iff₀ (mul_pos hμ hδ)).mp hT_ceil
      have hprod_lb : (T : ℝ) * (μ * δ) ≤ t_seq T * (-γ i) := by
        calc (T : ℝ) * (μ * δ)
            = ((T : ℝ) * (δ / ‖γ‖ ^ 2)) * (μ * ‖γ‖ ^ 2) := by have hγ_ne : ‖γ‖ ≠ 0 := norm_ne_zero_iff.mpr hγ; field_simp
          _ ≤ t_seq T * (-γ i) :=
              mul_le_mul hT_lb hμi (by positivity) (by linarith [ht_prop T |>.1])
      have hyki : y k i ≤ M := hM i hγi
      linarith
    · rw [if_neg hγi]
      have hγi0 : γ i = 0 := le_antisymm (hγ_nonpos i) (not_lt.mp hγi)
      rw [hγi0, mul_zero, add_zero, max_eq_left (hy_orth k i)]
  have h_vs_le_cxb : vs ≤ ⟪c, xb⟫ := by
    obtain ⟨ys, hys_orth, hys_val⟩ := hvs.1
    rw [← hys_val]
    exact weak_duality X0 hX0 c E h hys_orth (subset_convexHull ℝ (X0 : Set (EuclideanSpace ℝ (Fin n))) hxb) hfeas
  have hT_dual : dualFun X0 hX0 c E h (y (k + T)) = vs := by
    have h1 : dualFun X0 hX0 c E h (y (k + T)) ≤ vs := hvs.2 _ (hy_orth (k + T))
    have hinner0 : ⟪y (k + T), γ⟫ = 0 := by
      rw [hT_eq, PiLp.inner_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [slackZero, PiLp.toLp_apply]
      split_ifs with hγi
      · simp
      · have hγi0 : γ i = 0 := le_antisymm (hγ_nonpos i) (not_lt.mp hγi)
        simp [hγi0]
    have h2 : dualFun X0 hX0 c E h (y (k + T)) = ⟪c, xb⟫ := by
      rw [(ht_prop T).2.2, h_dual_arc (t_seq T) (ht_prop T).1, ← (ht_prop T).2.2, hinner0, add_zero]
    linarith
  refine ⟨T, le_rfl, hT_eq, ?_⟩
  intro j hj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction m with
  | zero => exact ⟨rfl, hT_dual⟩
  | succ m ihm =>
    have h_prev_eq : y (k + (T + m)) = slackZero γ (y k) := ihm.1.trans hT_eq
    have h_prev_dual : dualFun X0 hX0 c E h (y (k + (T + m))) = vs := ihm.2
    have h_xs : xs (k + (T + m)) = xb :=
      h_argmin_arc (k + (T + m)) (t_seq (T + m)) (ht_prop (T + m)).1 (ht_prop (T + m)).2.2
    have h_succ_eq : y (k + (T + (m + 1))) = y (k + T) := by
      rw [show k + (T + (m + 1)) = k + (T + m) + 1 by ring, hrun.step (k + (T + m)),
          h_xs, h_prev_dual, h_prev_eq, hT_eq]
      ext i
      simp only [Lee2026.posPart, slackZero, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hlam_pos : 0 < (vs + δ - vs) / ‖γ‖ ^ 2 := div_pos (by linarith) hγ_sq_pos
      by_cases hγi : γ i < 0
      · rw [if_pos hγi, zero_add, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hlam_pos.le (hγ_nonpos i))]
      · rw [if_neg hγi]
        have hγi0 : γ i = 0 := le_antisymm (hγ_nonpos i) (not_lt.mp hγi)
        rw [hγi0, mul_zero, add_zero, max_eq_left (hy_orth k i)]
    exact ⟨h_succ_eq, h_succ_eq ▸ hT_dual⟩
