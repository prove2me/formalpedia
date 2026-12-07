-- Prove2me | solution 1 for SurrogateOps.Supplement.theorem_25
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:42:40.616489+00:00
-- url     : https://prove2.me/submissions/5f056b05-a863-4611-813c-4c90470d3a5c

import Mathlib
import Definitions.hex_54.hex_6d.Def_SurrogateOps_GradAccAt
import Definitions.hex_ff.hex_51.Def_SurrogateOps_HessAccAt

namespace SurrogateOps.Supplement

/-- **Theorem 25 (Hessian accuracy at `x0`).** Chen, Hare, Jarry-Bolduc, Error Analysis of Surrogate
Models Constructed through Operations on Sub-models, arXiv:2112.08411v1, Theorem 25, p.16 (standing
assumptions of §4, p.12).
For `F = f₁/f₂`, `F̃_Δ = f̃_{1,Δ}/f̃_{2,Δ}`, models exact at `x0` and
`N^{gh}_F = min{N^g_1, N^g_2, N^h_1, N^h_2}`: `‖∇²F(x0) - ∇²F̃_Δ(x0)‖ ≤ K Δ^{N^{gh}_F}` with `K` the
constant of the page, and `{F̃_Δ}` provides order-`N^{gh}_F` Hessian accuracy of `F` at `x0`.

**Formalization Note.** Order-∞ function accuracy at `x0` with constant `0` is the equality
`fm Δ x0 = f x0` (p.6). `hne` is the standing assumption of §4. `∇²f̃_{i,Δ}(x0)` must exist; `hm₁`,
`hm₂` state that (`ContDiffAt`: every `C²` model qualifies). `Mg₁`, `Mg₂` are `M_{∇f_i}(x0)`, bounds of
`‖∇f_i‖` on `B_Δ̄(x0)` (p.4); `Mgt₁`, `Mgt₂` are `M_{∇f̃_i}(x0)`, uniform bounds of `‖∇f̃_{i,Δ}(x0)‖`
(Corollary 5). They are hypotheses rather than `sSup`s. -/
theorem theorem_25_p2o_stage3 {d : ℕ} (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (fm₁ fm₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (Δbar Ng₁ Ng₂ Nh₁ Nh₂ κg₁ κg₂ κh₁ κh₂ Mg₁ Mg₂ Mgt₁ Mgt₂ NF K : ℝ)
    (hΔbar : 0 < Δbar) (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hne : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, f₂ x ≠ 0 ∧ fm₂ Δ x ≠ 0)
    (hm₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, ContDiffAt ℝ 2 (fm₁ Δ) x0)
    (hm₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ContDiffAt ℝ 2 (fm₂ Δ) x0)
    (he₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, fm₁ Δ x0 = f₁ x0)
    (he₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, fm₂ Δ x0 = f₂ x0)
    (hg₁ : GradAccAt f₁ fm₁ x0 Δbar Ng₁ κg₁)
    (hg₂ : GradAccAt f₂ fm₂ x0 Δbar Ng₂ κg₂)
    (hh₁ : HessAccAt f₁ fm₁ x0 Δbar Nh₁ κh₁)
    (hh₂ : HessAccAt f₂ fm₂ x0 Δbar Nh₂ κh₂)
    (hMg₁ : ∀ x ∈ Metric.closedBall x0 Δbar, ‖fderiv ℝ f₁ x‖ ≤ Mg₁)
    (hMg₂ : ∀ x ∈ Metric.closedBall x0 Δbar, ‖fderiv ℝ f₂ x‖ ≤ Mg₂)
    (hMgt₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, ‖fderiv ℝ (fm₁ Δ) x0‖ ≤ Mgt₁)
    (hMgt₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ‖fderiv ℝ (fm₂ Δ) x0‖ ≤ Mgt₂)
    (hNF : NF = min (min Ng₁ Ng₂) (min Nh₁ Nh₂))
    (hK : K = |1 / f₂ x0 ^ 2| * (Mg₂ + Mgt₂) * κg₁ * Δbar ^ (Ng₁ - NF)
        + (|1 / f₂ x0 ^ 2| * (Mg₁ + Mgt₁) + |2 * f₁ x0 / f₂ x0 ^ 3| * (Mg₂ + Mgt₂))
            * κg₂ * Δbar ^ (Ng₂ - NF)
        + |1 / f₂ x0| * κh₁ * Δbar ^ (Nh₁ - NF)
        + |f₁ x0 / f₂ x0 ^ 2| * κh₂ * Δbar ^ (Nh₂ - NF)) :
    (∀ Δ ∈ Set.Ioc 0 Δbar,
      ‖fderiv ℝ (fderiv ℝ (fun x => f₁ x / f₂ x)) x0
          - fderiv ℝ (fderiv ℝ (fun x => fm₁ Δ x / fm₂ Δ x)) x0‖
        ≤ K * Δ ^ NF) ∧
    ∃ κ, HessAccAt (fun x => f₁ x / f₂ x) (fun Δ x => fm₁ Δ x / fm₂ Δ x) x0 Δbar NF κ := by
      have key : ∀ u v : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffAt ℝ 2 u x0 → ContDiffAt ℝ 2 v x0 → v x0 ≠ 0 →
            fderiv ℝ (fderiv ℝ (fun x => u x / v x)) x0 =
              (1 / v x0) • fderiv ℝ (fderiv ℝ u) x0
              - (1 / v x0 ^ 2) • ((fderiv ℝ v x0).smulRight (fderiv ℝ u x0))
              - (u x0 / v x0 ^ 2) • fderiv ℝ (fderiv ℝ v) x0
              - (1 / v x0 ^ 2) • ((fderiv ℝ u x0).smulRight (fderiv ℝ v x0))
              + (2 * u x0 / v x0 ^ 3) • ((fderiv ℝ v x0).smulRight (fderiv ℝ v x0)) := by
        intro u v hu hv hv0
        have h1 : ∀ y, DifferentiableAt ℝ u y → DifferentiableAt ℝ v y → v y ≠ 0 →
            HasFDerivAt (fun x => u x / v x)
              ((v y)⁻¹ • fderiv ℝ u y - (u y * (v y)⁻¹ * (v y)⁻¹) • fderiv ℝ v y) y := by
          intro y huy hvy hy
          have hinv : HasFDerivAt (fun x => (v x)⁻¹) ((-(v y ^ 2)⁻¹) • fderiv ℝ v y) y :=
            (hasDerivAt_inv hy).comp_hasFDerivAt y hvy.hasFDerivAt
          have := huy.hasFDerivAt.fun_mul hinv
          have heqf : (fun x => u x / v x) = fun i => u i * (v i)⁻¹ := by
            funext x; simp [div_eq_mul_inv]
          rw [heqf]
          refine this.congr_fderiv ?_
          ext h; simp; field_simp; ring
        have hev : ∀ᶠ y in nhds x0, DifferentiableAt ℝ u y ∧ DifferentiableAt ℝ v y ∧ v y ≠ 0 := by
          have a1 := (hu.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
          have a2 := (hv.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
          have a3 := hv.continuousAt.eventually_ne hv0
          filter_upwards [a1, a2, a3] with y h1 h2 h3 using ⟨h1, h2, h3⟩
        have heq : fderiv ℝ (fun x => u x / v x) =ᶠ[nhds x0]
            fun y => (v y)⁻¹ • fderiv ℝ u y - (u y * (v y)⁻¹ * (v y)⁻¹) • fderiv ℝ v y := by
          filter_upwards [hev] with y hy using (h1 y hy.1 hy.2.1 hy.2.2).fderiv
        rw [heq.fderiv_eq]
        have hDu : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x0) x0 :=
          ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
        have hDv : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x0) x0 :=
          ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
        have hu1 : HasFDerivAt u (fderiv ℝ u x0) x0 := (hu.differentiableAt (by norm_num)).hasFDerivAt
        have hv1 : HasFDerivAt v (fderiv ℝ v x0) x0 := (hv.differentiableAt (by norm_num)).hasFDerivAt
        have hinv : HasFDerivAt (fun x => (v x)⁻¹) ((-(v x0 ^ 2)⁻¹) • fderiv ℝ v x0) x0 :=
          (hasDerivAt_inv hv0).comp_hasFDerivAt x0 hv1
        have := (hinv.fun_smul hDu).fun_sub (((hu1.fun_mul hinv).fun_mul hinv).fun_smul hDv)
        rw [this.fderiv]
        ext h k
        simp
        field_simp
        ring
      have alg : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (a b : ℝ) (A A' B B' : F →L[ℝ] ℝ)
            (P P' Q Q' : F →L[ℝ] F →L[ℝ] ℝ),
            ‖((1 / b) • P - (1 / b ^ 2) • (B.smulRight A) - (a / b ^ 2) • Q
                - (1 / b ^ 2) • (A.smulRight B) + (2 * a / b ^ 3) • (B.smulRight B))
              - ((1 / b) • P' - (1 / b ^ 2) • (B'.smulRight A') - (a / b ^ 2) • Q'
                - (1 / b ^ 2) • (A'.smulRight B') + (2 * a / b ^ 3) • (B'.smulRight B'))‖
            ≤ |1 / b| * ‖P - P'‖ + |1 / b ^ 2| * (‖B - B'‖ * ‖A‖ + ‖B'‖ * ‖A - A'‖)
              + |a / b ^ 2| * ‖Q - Q'‖ + |1 / b ^ 2| * (‖A - A'‖ * ‖B‖ + ‖A'‖ * ‖B - B'‖)
              + |2 * a / b ^ 3| * (‖B - B'‖ * ‖B‖ + ‖B'‖ * ‖B - B'‖) := by
        intro F _ _ a b A A' B B' P P' Q Q'
        have hid : ((1 / b) • P - (1 / b ^ 2) • (B.smulRight A) - (a / b ^ 2) • Q
                - (1 / b ^ 2) • (A.smulRight B) + (2 * a / b ^ 3) • (B.smulRight B))
              - ((1 / b) • P' - (1 / b ^ 2) • (B'.smulRight A') - (a / b ^ 2) • Q'
                - (1 / b ^ 2) • (A'.smulRight B') + (2 * a / b ^ 3) • (B'.smulRight B'))
            = (1 / b) • (P - P') - (1 / b ^ 2) • ((B - B').smulRight A + B'.smulRight (A - A'))
              - (a / b ^ 2) • (Q - Q') - (1 / b ^ 2) • ((A - A').smulRight B + A'.smulRight (B - B'))
              + (2 * a / b ^ 3) • ((B - B').smulRight B + B'.smulRight (B - B')) := by
          ext h k
          simp
          ring
        rw [hid]
        have hs : ∀ (X Y Z W : F →L[ℝ] ℝ),
            ‖X.smulRight Y + Z.smulRight W‖ ≤ ‖X‖ * ‖Y‖ + ‖Z‖ * ‖W‖ := by
          intro X Y Z W
          refine (norm_add_le (X.smulRight Y) (Z.smulRight W)).trans ?_
          rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply]
        have i1 := norm_add_le ((1 / b) • (P - P') - (1 / b ^ 2) • ((B - B').smulRight A + B'.smulRight (A - A'))
              - (a / b ^ 2) • (Q - Q') - (1 / b ^ 2) • ((A - A').smulRight B + A'.smulRight (B - B')))
              ((2 * a / b ^ 3) • ((B - B').smulRight B + B'.smulRight (B - B')))
        have i2 := norm_sub_le ((1 / b) • (P - P') - (1 / b ^ 2) • ((B - B').smulRight A + B'.smulRight (A - A'))
              - (a / b ^ 2) • (Q - Q')) ((1 / b ^ 2) • ((A - A').smulRight B + A'.smulRight (B - B')))
        have i3 := norm_sub_le ((1 / b) • (P - P') - (1 / b ^ 2) • ((B - B').smulRight A + B'.smulRight (A - A')))
              ((a / b ^ 2) • (Q - Q'))
        have i4 := norm_sub_le ((1 / b) • (P - P')) ((1 / b ^ 2) • ((B - B').smulRight A + B'.smulRight (A - A')))
        have ns : ∀ (c : ℝ) (X : F →L[ℝ] F →L[ℝ] ℝ),
            ‖c • X‖ ≤ |c| * ‖X‖ := fun c X => by
          have := ContinuousLinearMap.opNorm_smul_le c X
          simpa using this
        have k1 := ns (1 / b) (P - P')
        have k2 := ns (1 / b ^ 2) ((B - B').smulRight A + B'.smulRight (A - A'))
        have k3 := ns (a / b ^ 2) (Q - Q')
        have k4 := ns (1 / b ^ 2) ((A - A').smulRight B + A'.smulRight (B - B'))
        have k5 := ns (2 * a / b ^ 3) ((B - B').smulRight B + B'.smulRight (B - B'))
        have j1 := mul_le_mul_of_nonneg_left (hs (B - B') A B' (A - A')) (abs_nonneg (1 / b ^ 2))
        have j2 := mul_le_mul_of_nonneg_left (hs (A - A') B A' (B - B')) (abs_nonneg (1 / b ^ 2))
        have j3 := mul_le_mul_of_nonneg_left (hs (B - B') B B' (B - B')) (abs_nonneg (2 * a / b ^ 3))
        linarith
      obtain ⟨hNg₁0, hκg₁0, hg₁'⟩ := hg₁
      obtain ⟨hNg₂0, hκg₂0, hg₂'⟩ := hg₂
      obtain ⟨hNh₁0, hκh₁0, hh₁'⟩ := hh₁
      obtain ⟨hNh₂0, hκh₂0, hh₂'⟩ := hh₂
      have hΔmem : Δbar ∈ Set.Ioc 0 Δbar := ⟨hΔbar, le_rfl⟩
      have hx0 : x0 ∈ Metric.closedBall x0 Δbar := Metric.mem_closedBall_self hΔbar.le
      have hb : f₂ x0 ≠ 0 := (hne Δbar hΔmem x0 hx0).1
      have hNF0 : 0 ≤ NF := by rw [hNF]; exact le_min (le_min hNg₁0 hNg₂0) (le_min hNh₁0 hNh₂0)
      have l1 : NF ≤ Ng₁ := by rw [hNF]; exact (min_le_left _ _).trans (min_le_left _ _)
      have l2 : NF ≤ Ng₂ := by rw [hNF]; exact (min_le_left _ _).trans (min_le_right _ _)
      have l3 : NF ≤ Nh₁ := by rw [hNF]; exact (min_le_right _ _).trans (min_le_left _ _)
      have l4 : NF ≤ Nh₂ := by rw [hNF]; exact (min_le_right _ _).trans (min_le_right _ _)
      have hpow : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ N : ℝ, NF ≤ N → Δ ^ N ≤ Δbar ^ (N - NF) * Δ ^ NF := by
        intro Δ hΔ N hN
        have : Δ ^ N = Δ ^ (N - NF) * Δ ^ NF := by rw [← Real.rpow_add hΔ.1]; ring_nf
        rw [this]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hΔ.1.le hΔ.2 (by linarith))
          (Real.rpow_nonneg hΔ.1.le _)
      have main : ∀ Δ ∈ Set.Ioc 0 Δbar,
          ‖fderiv ℝ (fderiv ℝ (fun x => f₁ x / f₂ x)) x0
              - fderiv ℝ (fderiv ℝ (fun x => fm₁ Δ x / fm₂ Δ x)) x0‖ ≤ K * Δ ^ NF := by
        intro Δ hΔ
        have hb' : fm₂ Δ x0 ≠ 0 := by rw [he₂ Δ hΔ]; exact hb
        rw [key f₁ f₂ hf₁.contDiffAt hf₂.contDiffAt hb,
          key (fm₁ Δ) (fm₂ Δ) (hm₁ Δ hΔ) (hm₂ Δ hΔ) hb', he₁ Δ hΔ, he₂ Δ hΔ]
        refine (alg _ _ _ _ _ _ _ _ _ _).trans ?_
        have eA := (hg₁' Δ hΔ).trans (mul_le_mul_of_nonneg_left (hpow Δ hΔ Ng₁ l1) hκg₁0)
        have eB := (hg₂' Δ hΔ).trans (mul_le_mul_of_nonneg_left (hpow Δ hΔ Ng₂ l2) hκg₂0)
        have eP := (hh₁' Δ hΔ).trans (mul_le_mul_of_nonneg_left (hpow Δ hΔ Nh₁ l3) hκh₁0)
        have eQ := (hh₂' Δ hΔ).trans (mul_le_mul_of_nonneg_left (hpow Δ hΔ Nh₂ l4) hκh₂0)
        have nA := hMg₁ x0 hx0
        have nB := hMg₂ x0 hx0
        have nA' := hMgt₁ Δ hΔ
        have nB' := hMgt₂ Δ hΔ
        have t0 : 0 ≤ Δ ^ NF := Real.rpow_nonneg hΔ.1.le _
        have c1 : 0 ≤ κg₁ * (Δbar ^ (Ng₁ - NF) * Δ ^ NF) :=
          mul_nonneg hκg₁0 (mul_nonneg (Real.rpow_nonneg hΔbar.le _) t0)
        have c2 : 0 ≤ κg₂ * (Δbar ^ (Ng₂ - NF) * Δ ^ NF) :=
          mul_nonneg hκg₂0 (mul_nonneg (Real.rpow_nonneg hΔbar.le _) t0)
        have m1 : 0 ≤ Mgt₁ := (norm_nonneg _).trans nA'
        have m2 : 0 ≤ Mgt₂ := (norm_nonneg _).trans nB'
        rw [hK]
        calc _ ≤ |1 / f₂ x0| * (κh₁ * (Δbar ^ (Nh₁ - NF) * Δ ^ NF))
              + |1 / f₂ x0 ^ 2| * ((κg₂ * (Δbar ^ (Ng₂ - NF) * Δ ^ NF)) * Mg₁
                  + Mgt₂ * (κg₁ * (Δbar ^ (Ng₁ - NF) * Δ ^ NF)))
              + |f₁ x0 / f₂ x0 ^ 2| * (κh₂ * (Δbar ^ (Nh₂ - NF) * Δ ^ NF))
              + |1 / f₂ x0 ^ 2| * ((κg₁ * (Δbar ^ (Ng₁ - NF) * Δ ^ NF)) * Mg₂
                  + Mgt₁ * (κg₂ * (Δbar ^ (Ng₂ - NF) * Δ ^ NF)))
              + |2 * f₁ x0 / f₂ x0 ^ 3| * ((κg₂ * (Δbar ^ (Ng₂ - NF) * Δ ^ NF)) * Mg₂
                  + Mgt₂ * (κg₂ * (Δbar ^ (Ng₂ - NF) * Δ ^ NF))) := by
              gcongr
          _ = _ := by ring
      refine ⟨main, max K 0, hNF0, le_max_right _ _, fun Δ hΔ => (main Δ hΔ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hΔ.1.le _))⟩

end SurrogateOps.Supplement

theorem solution : type_of% @SurrogateOps.Supplement.theorem_25_p2o_stage3 := @SurrogateOps.Supplement.theorem_25_p2o_stage3
