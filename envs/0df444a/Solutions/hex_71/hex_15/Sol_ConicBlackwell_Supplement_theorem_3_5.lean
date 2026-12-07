-- Prove2me | solution 1 for ConicBlackwell.Supplement.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:56:37.06448+00:00
-- url     : https://prove2.me/submissions/984ba5c1-0a59-4db5-bc48-cca48bdcba96

import Mathlib
import Definitions.hex_76.hex_3a.Def_ApproachRegret_ToOLO_Cones
import Definitions.hex_ee.hex_84.Def_BubeckCO_PSGD_IsSubgradient
import Definitions.hex_07.hex_c9.Def_ConicBlackwell_weightedRegret
open scoped RealInnerProductSpace
open ApproachRegret.ToOLO

namespace ConicBlackwell.Supplement

/-- **Theorem 3.5**, Grand-Clément & Kroer, arXiv:2202.12277v1, p.11 (proof in Appendix C, p.24).
Consider weights `(θ_t)_{t≥1}`, `S_T = Σ_{t=1}^T θ_{t+1}`, and
`(x̄_T, ȳ_T) = Σ_{t=1}^T θ_{t+1} (x_{t+1}, y_t) / S_T`, where `f_t ∈ ∂_xF(x_t, y_t)` and
`g_t ∈ ∂_yF(x_{t+1}, y_t)` as in the repeated game framework with alternation.  Then
`max_{y∈Y} F(x̄_T, y) − min_{x∈X} F(x, ȳ_T)
   ≤ (1/S_T)(max_{y∈Y} Σ_t θ_{t+1}⟨g_t, y⟩ − Σ_t θ_{t+1}⟨g_t, y_t⟩)
   + (1/S_T)(Σ_t θ_{t+1}⟨f_t, x_t⟩ − min_{x∈X} Σ_t θ_{t+1}⟨f_t, x⟩)
   + (1/S_T)(Σ_t θ_{t+1}(F(x_{t+1}, y_t) − F(x_t, y_t)))`.

The page prints the first term as `max_{y∈Y} θ_{t+1} Σ_{t=1}^T ⟨g_t, y⟩`, with `θ_{t+1}` outside the
sum that binds `t`; the proof (p.24) derives it from `max_y Σ_t θ_{t+1}F(x_{t+1}, y)`, so the
weight belongs inside the sum, as stated here.

Formalization Note: stated for arbitrary decisions `x_1, …, x_{T+1} ∈ X`, `y_1, …, y_T ∈ Y` and
(super)gradients at the points the alternating framework uses (any algorithm, not only CBA/CBA+).
`F` is a function on `E n × E m` whose values off `X × Y` are never read; convex-concave as
`ConvexOn`/`ConcaveOn`; `f_t ∈ ∂_xF(x_t, y_t)` is `BubeckCO.PSGD.IsSubgradient` relative to `X`;
`g_t ∈ ∂_yF(x_{t+1}, y_t)` is `IsSubgradient Y (−F(x_{t+1}, ·)) y_t (−g_t)`.  Only the weights
`θ_2, …, θ_{T+1}` enter and they are assumed positive.  The max/min of `F` are `sSup`/`sInf` of
images (bounded under these hypotheses); the x-player's term is
`weightedRegret X (θ_{·+1}) f x T`. -/
theorem theorem_3_5_p2o_stage3 {n m : ℕ} (X : Set (E n)) (Y : Set (E m))
    (hXne : X.Nonempty) (hXc : IsCompact X) (hXcv : Convex ℝ X)
    (hYne : Y.Nonempty) (hYc : IsCompact Y) (hYcv : Convex ℝ Y)
    (F : E n → E m → ℝ)
    (hFx : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' => F x' y'))
    (hFy : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' => F x' y'))
    (θ : ℕ → ℝ) (x : ℕ → E n) (y : ℕ → E m) (f : ℕ → E n) (g : ℕ → E m) (T : ℕ) (hT : 1 ≤ T)
    (hθ : ∀ t ∈ Finset.Icc 1 T, 0 < θ (t + 1))
    (hx : ∀ t ∈ Finset.Icc 1 T, x (t + 1) ∈ X)
    (hf : ∀ t ∈ Finset.Icc 1 T,
      BubeckCO.PSGD.IsSubgradient X (fun x' => F x' (y t)) (x t) (f t))
    (hg : ∀ t ∈ Finset.Icc 1 T,
      BubeckCO.PSGD.IsSubgradient Y (fun y' => -F (x (t + 1)) y') (y t) (-g t)) :
    sSup ((fun y' => F ((∑ t ∈ Finset.Icc 1 T, θ (t + 1))⁻¹ •
              ∑ t ∈ Finset.Icc 1 T, θ (t + 1) • x (t + 1)) y') '' Y)
        - sInf ((fun x' => F x' ((∑ t ∈ Finset.Icc 1 T, θ (t + 1))⁻¹ •
              ∑ t ∈ Finset.Icc 1 T, θ (t + 1) • y t)) '' X) ≤
      (1 / ∑ t ∈ Finset.Icc 1 T, θ (t + 1)) *
          (sSup ((fun y' => ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪g t, y'⟫) '' Y)
            - ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪g t, y t⟫)
        + (1 / ∑ t ∈ Finset.Icc 1 T, θ (t + 1)) * weightedRegret X (fun t => θ (t + 1)) f x T
        + (1 / ∑ t ∈ Finset.Icc 1 T, θ (t + 1)) *
            ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * (F (x (t + 1)) (y t) - F (x t) (y t)) := by
              classical
              unfold weightedRegret ApproachRegret.Calibration.linRegret
              simp only [real_inner_smul_left]
              set S := ∑ t ∈ Finset.Icc 1 T, θ (t + 1) with hSdef
              have hne : (Finset.Icc 1 T).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
              have hS : 0 < S := Finset.sum_pos (fun t ht => hθ t ht) hne
              have hw0 : ∀ t ∈ Finset.Icc 1 T, 0 ≤ S⁻¹ * θ (t + 1) := fun t ht => by
                have := hθ t ht; positivity
              have hw1 : ∑ t ∈ Finset.Icc 1 T, S⁻¹ * θ (t + 1) = 1 := by
                rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hS.ne'
              have hxbar : S⁻¹ • ∑ t ∈ Finset.Icc 1 T, θ (t + 1) • x (t + 1)
                  = ∑ t ∈ Finset.Icc 1 T, (S⁻¹ * θ (t + 1)) • x (t + 1) := by
                rw [Finset.smul_sum]; simp_rw [smul_smul]
              have hybar : S⁻¹ • ∑ t ∈ Finset.Icc 1 T, θ (t + 1) • y t
                  = ∑ t ∈ Finset.Icc 1 T, (S⁻¹ * θ (t + 1)) • y t := by
                rw [Finset.smul_sum]; simp_rw [smul_smul]
              set Gs := sSup ((fun y' => ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪g t, y'⟫) '' Y) with hGs
              set Fi := sInf ((fun x' => ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪f t, x'⟫) '' X) with hFi
              have hGbdd : BddAbove ((fun y' => ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪g t, y'⟫) '' Y) :=
                hYc.bddAbove_image (by fun_prop)
              have hFbdd : BddBelow ((fun x' => ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪f t, x'⟫) '' X) :=
                hXc.bddBelow_image (by fun_prop)
              have hup : ∀ y' ∈ Y, F (S⁻¹ • ∑ t ∈ Finset.Icc 1 T, θ (t + 1) • x (t + 1)) y' ≤
                  S⁻¹ * (∑ t ∈ Finset.Icc 1 T, θ (t + 1) * F (x (t + 1)) (y t) + Gs
                    - ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪g t, y t⟫) := by
                intro y' hy'
                rw [hxbar]
                have h1 := (hFx y' hy').map_sum_le hw0 hw1 (fun t ht => hx t ht)
                have h2 : ∀ t ∈ Finset.Icc 1 T,
                    F (x (t + 1)) y' ≤ F (x (t + 1)) (y t) + ⟪g t, y'⟫ - ⟪g t, y t⟫ := by
                  intro t ht
                  have := (hg t ht).2 y' hy'
                  rw [inner_neg_left, inner_sub_right] at this
                  linarith
                have h3 : ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪g t, y'⟫ ≤ Gs :=
                  le_csSup hGbdd ⟨y', hy', rfl⟩
                calc F (∑ t ∈ Finset.Icc 1 T, (S⁻¹ * θ (t + 1)) • x (t + 1)) y'
                    ≤ ∑ t ∈ Finset.Icc 1 T, (S⁻¹ * θ (t + 1)) • F (x (t + 1)) y' := h1
                  _ ≤ ∑ t ∈ Finset.Icc 1 T, (S⁻¹ * θ (t + 1)) *
                        (F (x (t + 1)) (y t) + ⟪g t, y'⟫ - ⟪g t, y t⟫) :=
                      Finset.sum_le_sum fun t ht => by
                        rw [smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h2 t ht) (hw0 t ht)
                  _ = S⁻¹ * (∑ t ∈ Finset.Icc 1 T, θ (t + 1) * F (x (t + 1)) (y t)
                        + ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪g t, y'⟫
                        - ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪g t, y t⟫) := by
                      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
                      apply Finset.sum_congr rfl; intro t _; ring
                  _ ≤ _ := by gcongr
              have hlow : ∀ x' ∈ X, S⁻¹ * (∑ t ∈ Finset.Icc 1 T, θ (t + 1) * F (x t) (y t)
                    - ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪f t, x t⟫ + Fi) ≤
                  F x' (S⁻¹ • ∑ t ∈ Finset.Icc 1 T, θ (t + 1) • y t) := by
                intro x' hx'
                rw [hybar]
                have h1 := (hFy x' hx').le_map_sum hw0 hw1 (fun t ht => (hg t ht).1)
                have h2 : ∀ t ∈ Finset.Icc 1 T,
                    F (x t) (y t) - ⟪f t, x t⟫ + ⟪f t, x'⟫ ≤ F x' (y t) := by
                  intro t ht
                  have := (hf t ht).2 x' hx'
                  rw [inner_sub_right] at this
                  linarith
                have h3 : Fi ≤ ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪f t, x'⟫ :=
                  csInf_le hFbdd ⟨x', hx', rfl⟩
                calc _ ≤ S⁻¹ * (∑ t ∈ Finset.Icc 1 T, θ (t + 1) * F (x t) (y t)
                        - ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪f t, x t⟫
                        + ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪f t, x'⟫) := by gcongr
                  _ = ∑ t ∈ Finset.Icc 1 T, (S⁻¹ * θ (t + 1)) *
                        (F (x t) (y t) - ⟪f t, x t⟫ + ⟪f t, x'⟫) := by
                      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
                      apply Finset.sum_congr rfl; intro t _; ring
                  _ ≤ ∑ t ∈ Finset.Icc 1 T, (S⁻¹ * θ (t + 1)) • F x' (y t) :=
                      Finset.sum_le_sum fun t ht => by
                        rw [smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h2 t ht) (hw0 t ht)
                  _ ≤ _ := h1
              have hsup : sSup ((fun y' => F (S⁻¹ • ∑ t ∈ Finset.Icc 1 T, θ (t + 1) • x (t + 1)) y') '' Y)
                  ≤ S⁻¹ * (∑ t ∈ Finset.Icc 1 T, θ (t + 1) * F (x (t + 1)) (y t) + Gs
                    - ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪g t, y t⟫) := by
                apply csSup_le (hYne.image _)
                rintro _ ⟨y', hy', rfl⟩
                exact hup y' hy'
              have hinf : S⁻¹ * (∑ t ∈ Finset.Icc 1 T, θ (t + 1) * F (x t) (y t)
                    - ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪f t, x t⟫ + Fi) ≤
                  sInf ((fun x' => F x' (S⁻¹ • ∑ t ∈ Finset.Icc 1 T, θ (t + 1) • y t)) '' X) := by
                apply le_csInf (hXne.image _)
                rintro _ ⟨x', hx', rfl⟩
                exact hlow x' hx'
              have hsplit : ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * (F (x (t + 1)) (y t) - F (x t) (y t))
                  = ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * F (x (t + 1)) (y t)
                    - ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * F (x t) (y t) := by
                rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro t _; ring
              rw [hsplit, one_div]
              have key : S⁻¹ * (Gs - ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪g t, y t⟫)
                  + S⁻¹ * (∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪f t, x t⟫ - Fi)
                  + S⁻¹ * (∑ t ∈ Finset.Icc 1 T, θ (t + 1) * F (x (t + 1)) (y t)
                    - ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * F (x t) (y t))
                  = S⁻¹ * (∑ t ∈ Finset.Icc 1 T, θ (t + 1) * F (x (t + 1)) (y t) + Gs
                    - ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪g t, y t⟫)
                    - S⁻¹ * (∑ t ∈ Finset.Icc 1 T, θ (t + 1) * F (x t) (y t)
                    - ∑ t ∈ Finset.Icc 1 T, θ (t + 1) * ⟪f t, x t⟫ + Fi) := by ring
              rw [key]
              linarith

end ConicBlackwell.Supplement

theorem solution : type_of% @ConicBlackwell.Supplement.theorem_3_5_p2o_stage3 := @ConicBlackwell.Supplement.theorem_3_5_p2o_stage3
