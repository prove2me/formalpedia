-- Prove2me | solution 1 for SurrogateOps.Supplement.theorem_26
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:43:21.588689+00:00
-- url     : https://prove2.me/submissions/1cbdb0af-b8ef-479a-b8be-09214740e35f

import Mathlib
import Definitions.hex_82.hex_a5.Def_SurrogateOps_FunAccNear
import Definitions.hex_6c.hex_93.Def_SurrogateOps_GradAccNear
import Definitions.hex_ae.hex_b0.Def_SurrogateOps_HessAccNear

namespace SurrogateOps.Supplement

/-- **Theorem 26 (Hessian accuracy near `x0`), for `Δ̄` chosen as in Lemma 21.** Chen, Hare,
Jarry-Bolduc, Error Analysis of Surrogate Models Constructed through Operations on Sub-models,
arXiv:2112.08411v1, Theorem 26, p.17 (with Lemma 21, p.13, and the standing assumptions of §4, p.12).
For `F = f₁/f₂`, `F̃_Δ = f̃_{1,Δ}/f̃_{2,Δ}` with function, gradient and Hessian accuracy of both
classes near `x0` and `N^f_2 > 0`: (a) some `Δ₀ ∈ (0, Δ̄]` satisfies `Δ₀^{N^f_2} M_{1/f₂} κ^f_2 < 1`,
and (b) for every such `Δ₀`, `{F̃_Δ}_{(0,Δ₀]}` provides order-`N^{fgh}_F` Hessian accuracy of `F` near
`x0`, `N^{fgh}_F = min{N^f_1, N^f_2, N^g_1, N^g_2, N^h_1, N^h_2}`.

**Formalization Note.** As in Theorem 24: the "sufficiently small `Δ̄`" of Lemma 21 is (a), with `Δ₀`
for the chosen `Δ̄`; on an arbitrary `(0, Δ̄]` the conclusion is false (`MODERATION_NOTES.md`). `M` is
`M_{1/f₂}(x0)`. `hne` is the standing assumption of §4; `hm₁`, `hm₂` state that `∇²f̃_{i,Δ}` exists on
`B_Δ(x0)` (`ContDiffAt`: every `C²` model qualifies). -/
theorem theorem_26_p2o_stage3 {d : ℕ} (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (fm₁ fm₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (Δbar Nf₁ Nf₂ Ng₁ Ng₂ Nh₁ Nh₂ κf₁ κf₂ κg₁ κg₂ κh₁ κh₂ M NF : ℝ)
    (hΔbar : 0 < Δbar) (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hne : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, f₂ x ≠ 0 ∧ fm₂ Δ x ≠ 0)
    (hM : ∀ x ∈ Metric.closedBall x0 Δbar, |1 / f₂ x| ≤ M)
    (hm₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, ContDiffAt ℝ 2 (fm₁ Δ) x)
    (hm₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, ContDiffAt ℝ 2 (fm₂ Δ) x)
    (hfa₁ : FunAccNear f₁ fm₁ x0 Δbar Nf₁ κf₁) (hfa₂ : FunAccNear f₂ fm₂ x0 Δbar Nf₂ κf₂)
    (hg₁ : GradAccNear f₁ fm₁ x0 Δbar Ng₁ κg₁) (hg₂ : GradAccNear f₂ fm₂ x0 Δbar Ng₂ κg₂)
    (hh₁ : HessAccNear f₁ fm₁ x0 Δbar Nh₁ κh₁) (hh₂ : HessAccNear f₂ fm₂ x0 Δbar Nh₂ κh₂)
    (hN₂ : 0 < Nf₂)
    (hNF : NF = min (min (min Nf₁ Nf₂) (min Ng₁ Ng₂)) (min Nh₁ Nh₂)) :
    (∃ Δ₀ ∈ Set.Ioc 0 Δbar, Δ₀ ^ Nf₂ * M * κf₂ < 1) ∧
    ∀ Δ₀ ∈ Set.Ioc 0 Δbar, Δ₀ ^ Nf₂ * M * κf₂ < 1 →
      ∃ κ, HessAccNear (fun x => f₁ x / f₂ x) (fun Δ x => fm₁ Δ x / fm₂ Δ x) x0 Δ₀ NF κ := by
        obtain ⟨hNf1, hκf1, hfa1⟩ := hfa₁
        obtain ⟨hNf2, hκf2, hfa2⟩ := hfa₂
        obtain ⟨hNg1, hκg1, hga1⟩ := hg₁
        obtain ⟨hNg2, hκg2, hga2⟩ := hg₂
        obtain ⟨hNh1, hκh1, hha1⟩ := hh₁
        obtain ⟨hNh2, hκh2, hha2⟩ := hh₂
        have hx0 : x0 ∈ Metric.closedBall x0 Δbar := Metric.mem_closedBall_self hΔbar.le
        have hM0 : 0 < M := by
          have h1 := hM x0 hx0
          have h2 := (hne Δbar ⟨hΔbar, le_rfl⟩ x0 hx0).1
          have : 0 < |1 / f₂ x0| := abs_pos.mpr (by simpa using h2)
          linarith
        constructor
        · set c := M * κf₂ + 1 with hc
          have hc0 : 0 < c := by positivity
          have hpos : 0 < (2 * c)⁻¹ ^ Nf₂⁻¹ := by positivity
          refine ⟨min Δbar ((2 * c)⁻¹ ^ Nf₂⁻¹), ⟨lt_min hΔbar hpos, min_le_left _ _⟩, ?_⟩
          have h1 : (min Δbar ((2 * c)⁻¹ ^ Nf₂⁻¹)) ^ Nf₂ ≤ (2 * c)⁻¹ := by
            calc (min Δbar ((2 * c)⁻¹ ^ Nf₂⁻¹)) ^ Nf₂ ≤ ((2 * c)⁻¹ ^ Nf₂⁻¹) ^ Nf₂ :=
                  Real.rpow_le_rpow (le_min hΔbar.le hpos.le) (min_le_right _ _) hN₂.le
              _ = (2 * c)⁻¹ := Real.rpow_inv_rpow (by positivity) hN₂.ne'
          have h3 : 0 ≤ M * κf₂ := by positivity
          calc _ = (min Δbar ((2 * c)⁻¹ ^ Nf₂⁻¹)) ^ Nf₂ * (M * κf₂) := by ring
            _ ≤ (2 * c)⁻¹ * (M * κf₂) := mul_le_mul_of_nonneg_right h1 h3
            _ < 1 := by
              rw [inv_mul_lt_iff₀ (by positivity), hc]; linarith
        intro Δ₀ hΔ₀ hlt
        have hform : ∀ (u v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
            ContDiffAt ℝ 2 u x → ContDiffAt ℝ 2 v x → v x ≠ 0 →
            fderiv ℝ (fderiv ℝ (fun y => u y / v y)) x =
              (v x)⁻¹ • fderiv ℝ (fderiv ℝ u) x
              + (-((v x)⁻¹ * (v x)⁻¹) • fderiv ℝ v x).smulRight (fderiv ℝ u x)
              - (u x * (v x)⁻¹ * (v x)⁻¹) • fderiv ℝ (fderiv ℝ v) x
              - (((v x)⁻¹ * (v x)⁻¹) • fderiv ℝ u x
                  - (2 * u x * (v x)⁻¹ * (v x)⁻¹ * (v x)⁻¹) • fderiv ℝ v x).smulRight (fderiv ℝ v x) := by
          intro u v x hu hv hvx
          have hu' := hu.eventually (by simp)
          have hv' := hv.eventually (by simp)
          have hvne : ∀ᶠ y in nhds x, v y ≠ 0 := hv.continuousAt.eventually_ne hvx
          have hG : fderiv ℝ (fun y => u y / v y) =ᶠ[nhds x]
              fun y => (v y)⁻¹ • fderiv ℝ u y - (u y * (v y)⁻¹ * (v y)⁻¹) • fderiv ℝ v y := by
            filter_upwards [hu', hv', hvne] with y huy hvy hy
            have h1 : HasFDerivAt u (fderiv ℝ u y) y :=
              (huy.differentiableAt (by simp)).hasFDerivAt
            have h2 : HasFDerivAt v (fderiv ℝ v y) y :=
              (hvy.differentiableAt (by simp)).hasFDerivAt
            have h3 := (hasDerivAt_inv hy).comp_hasFDerivAt y h2
            have h4 := h1.fun_mul h3
            simp only [div_eq_mul_inv]
            refine (h4.congr_fderiv ?_).fderiv
            ext a
            simp only [neg_smul, smul_neg, Function.comp_apply, add_apply, neg_apply, smul_apply, smul_eq_mul, sub_apply]
            ring
          rw [hG.fderiv_eq]
          have d1 : HasFDerivAt u (fderiv ℝ u x) x := (hu.differentiableAt (by simp)).hasFDerivAt
          have d2 : HasFDerivAt v (fderiv ℝ v x) x := (hv.differentiableAt (by simp)).hasFDerivAt
          have e1 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
            ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
          have e2 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) x :=
            ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
          have i1 : HasFDerivAt (fun y => (v y)⁻¹) _ x := (hasDerivAt_inv hvx).comp_hasFDerivAt x d2
          have big := (i1.fun_smul e1).fun_sub (((d1.fun_mul i1).fun_mul i1).fun_smul e2)
          refine (big.congr_fderiv ?_).fderiv
          ext a b
          simp only [neg_smul, smul_neg, smul_add, sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply, smul_eq_mul]
          ring
        have hNF0 : 0 ≤ NF := by
          rw [hNF]; exact le_min (le_min (le_min hNf1 hNf2) (le_min hNg1 hNg2)) (le_min hNh1 hNh2)
        have hNFle : NF ≤ Nf₁ ∧ NF ≤ Nf₂ ∧ NF ≤ Ng₁ ∧ NF ≤ Ng₂ ∧ NF ≤ Nh₁ ∧ NF ≤ Nh₂ := by
          rw [hNF]
          exact ⟨(min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
            (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
            (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
            (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
            (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
        have gbil : ∀ {V1 V2 V3 : Type} [NormedAddCommGroup V1] [NormedSpace ℝ V1]
            [NormedAddCommGroup V2] [NormedSpace ℝ V2] [NormedAddCommGroup V3] [NormedSpace ℝ V3]
            (L : V1 →L[ℝ] V2 →L[ℝ] V3) (X Y : ℝ × EuclideanSpace ℝ (Fin d) → V1) (Z W : ℝ × EuclideanSpace ℝ (Fin d) → V2),
            (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖X p‖ ≤ B ∧ ‖Y p‖ ≤ B ∧ ‖X p - Y p‖ ≤ B * p.1 ^ NF) → (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖Z p‖ ≤ B ∧ ‖W p‖ ≤ B ∧ ‖Z p - W p‖ ≤ B * p.1 ^ NF) → (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖L (X p) (Z p)‖ ≤ B ∧ ‖L (Y p) (W p)‖ ≤ B ∧ ‖L (X p) (Z p) - L (Y p) (W p)‖ ≤ B * p.1 ^ NF) := by
          intro V1 V2 V3 _ _ _ _ _ _ L X Y Z W ⟨B, hB, hXY⟩ ⟨B', hB', hZW⟩
          have hL := norm_nonneg L
          refine ⟨2 * ‖L‖ * B * B', by positivity, fun p hp1 hp2 => ?_⟩
          obtain ⟨h1, h2, h3⟩ := hXY p hp1 hp2
          obtain ⟨h4, h5, h6⟩ := hZW p hp1 hp2
          have ht : 0 ≤ p.1 ^ NF := Real.rpow_nonneg hp1.1.le _
          have hLBB : 0 ≤ ‖L‖ * B * B' := by positivity
          refine ⟨?_, ?_, ?_⟩
          · calc ‖L (X p) (Z p)‖ ≤ ‖L‖ * ‖X p‖ * ‖Z p‖ := L.le_opNorm₂ _ _
              _ ≤ ‖L‖ * B * B' := by gcongr
              _ ≤ 2 * ‖L‖ * B * B' := by linarith
          · calc ‖L (Y p) (W p)‖ ≤ ‖L‖ * ‖Y p‖ * ‖W p‖ := L.le_opNorm₂ _ _
              _ ≤ ‖L‖ * B * B' := by gcongr
              _ ≤ 2 * ‖L‖ * B * B' := by linarith
          · have e : L (X p) (Z p) - L (Y p) (W p) = L (X p - Y p) (Z p) + L (Y p) (Z p - W p) := by
              rw [map_sub, sub_apply, map_sub]; abel
            rw [e]
            calc _ ≤ ‖L (X p - Y p) (Z p)‖ + ‖L (Y p) (Z p - W p)‖ := norm_add_le _ _
              _ ≤ ‖L‖ * ‖X p - Y p‖ * ‖Z p‖ + ‖L‖ * ‖Y p‖ * ‖Z p - W p‖ :=
                  add_le_add (L.le_opNorm₂ _ _) (L.le_opNorm₂ _ _)
              _ ≤ ‖L‖ * (B * p.1 ^ NF) * B' + ‖L‖ * B * (B' * p.1 ^ NF) := by gcongr
              _ = 2 * ‖L‖ * B * B' * p.1 ^ NF := by ring
        have gadd : ∀ {V : Type} [NormedAddCommGroup V] (X Y Z W : ℝ × EuclideanSpace ℝ (Fin d) → V),
            (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖X p‖ ≤ B ∧ ‖Y p‖ ≤ B ∧ ‖X p - Y p‖ ≤ B * p.1 ^ NF) → (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖Z p‖ ≤ B ∧ ‖W p‖ ≤ B ∧ ‖Z p - W p‖ ≤ B * p.1 ^ NF) → (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖X p + Z p‖ ≤ B ∧ ‖Y p + W p‖ ≤ B ∧ ‖X p + Z p - (Y p + W p)‖ ≤ B * p.1 ^ NF) := by
          intro V _ X Y Z W ⟨B, hB, hXY⟩ ⟨B', hB', hZW⟩
          refine ⟨B + B', by positivity, fun p hp1 hp2 => ?_⟩
          obtain ⟨h1, h2, h3⟩ := hXY p hp1 hp2
          obtain ⟨h4, h5, h6⟩ := hZW p hp1 hp2
          refine ⟨(norm_add_le _ _).trans (add_le_add h1 h4), (norm_add_le _ _).trans (add_le_add h2 h5), ?_⟩
          rw [show X p + Z p - (Y p + W p) = (X p - Y p) + (Z p - W p) by abel]
          calc _ ≤ ‖X p - Y p‖ + ‖Z p - W p‖ := norm_add_le _ _
            _ ≤ B * p.1 ^ NF + B' * p.1 ^ NF := add_le_add h3 h6
            _ = (B + B') * p.1 ^ NF := by ring
        have gsub : ∀ {V : Type} [NormedAddCommGroup V] (X Y Z W : ℝ × EuclideanSpace ℝ (Fin d) → V),
            (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖X p‖ ≤ B ∧ ‖Y p‖ ≤ B ∧ ‖X p - Y p‖ ≤ B * p.1 ^ NF) → (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖Z p‖ ≤ B ∧ ‖W p‖ ≤ B ∧ ‖Z p - W p‖ ≤ B * p.1 ^ NF) → (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖X p - Z p‖ ≤ B ∧ ‖Y p - W p‖ ≤ B ∧ ‖X p - Z p - (Y p - W p)‖ ≤ B * p.1 ^ NF) := by
          intro V _ X Y Z W ⟨B, hB, hXY⟩ ⟨B', hB', hZW⟩
          refine ⟨B + B', by positivity, fun p hp1 hp2 => ?_⟩
          obtain ⟨h1, h2, h3⟩ := hXY p hp1 hp2
          obtain ⟨h4, h5, h6⟩ := hZW p hp1 hp2
          refine ⟨(norm_sub_le _ _).trans (add_le_add h1 h4), (norm_sub_le _ _).trans (add_le_add h2 h5), ?_⟩
          rw [show X p - Z p - (Y p - W p) = (X p - Y p) - (Z p - W p) by abel]
          calc _ ≤ ‖X p - Y p‖ + ‖Z p - W p‖ := norm_sub_le _ _
            _ ≤ B * p.1 ^ NF + B' * p.1 ^ NF := add_le_add h3 h6
            _ = (B + B') * p.1 ^ NF := by ring
        have gneg : ∀ {V : Type} [NormedAddCommGroup V] (X Y : ℝ × EuclideanSpace ℝ (Fin d) → V),
            (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖X p‖ ≤ B ∧ ‖Y p‖ ≤ B ∧ ‖X p - Y p‖ ≤ B * p.1 ^ NF) → (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖-X p‖ ≤ B ∧ ‖-Y p‖ ≤ B ∧ ‖-X p - -Y p‖ ≤ B * p.1 ^ NF) := by
          intro V _ X Y ⟨B, hB, hXY⟩
          refine ⟨B, hB, fun p hp1 hp2 => ?_⟩
          obtain ⟨h1, h2, h3⟩ := hXY p hp1 hp2
          refine ⟨by rwa [norm_neg], by rwa [norm_neg], ?_⟩
          rwa [show -X p - -Y p = -(X p - Y p) by abel, norm_neg]
        have gconst : ∀ c : ℝ, (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖c‖ ≤ B ∧ ‖c‖ ≤ B ∧ ‖c - c‖ ≤ B * p.1 ^ NF) := by
          intro c
          refine ⟨|c|, abs_nonneg _, fun p hp1 hp2 => ⟨by simp, by simp, ?_⟩⟩
          simp only [sub_self, norm_zero]
          exact mul_nonneg (abs_nonneg c) (Real.rpow_nonneg hp1.1.le _)
        have gsmul : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (X Y : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (Z W : ℝ × EuclideanSpace ℝ (Fin d) → V),
            (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖X p‖ ≤ B ∧ ‖Y p‖ ≤ B ∧ ‖X p - Y p‖ ≤ B * p.1 ^ NF) → (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖Z p‖ ≤ B ∧ ‖W p‖ ≤ B ∧ ‖Z p - W p‖ ≤ B * p.1 ^ NF) → (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖X p • Z p‖ ≤ B ∧ ‖Y p • W p‖ ≤ B ∧ ‖X p • Z p - Y p • W p‖ ≤ B * p.1 ^ NF) := by
          intro V _ _ X Y Z W h1 h2
          have := gbil (ContinuousLinearMap.lsmul ℝ ℝ) X Y Z W h1 h2
          simp only [ContinuousLinearMap.lsmul_apply] at this
          exact this
        have gmul : ∀ (X Y Z W : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖X p‖ ≤ B ∧ ‖Y p‖ ≤ B ∧ ‖X p - Y p‖ ≤ B * p.1 ^ NF) → (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖Z p‖ ≤ B ∧ ‖W p‖ ≤ B ∧ ‖Z p - W p‖ ≤ B * p.1 ^ NF) → (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖X p * Z p‖ ≤ B ∧ ‖Y p * W p‖ ≤ B ∧ ‖X p * Z p - Y p * W p‖ ≤ B * p.1 ^ NF) := by
          intro X Y Z W h1 h2
          have := gsmul X Y Z W h1 h2
          simp only [smul_eq_mul] at this
          exact this
        have gsr : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
            (X Y : ℝ × EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) (Z W : ℝ × EuclideanSpace ℝ (Fin d) → V),
            (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖X p‖ ≤ B ∧ ‖Y p‖ ≤ B ∧ ‖X p - Y p‖ ≤ B * p.1 ^ NF) → (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖Z p‖ ≤ B ∧ ‖W p‖ ≤ B ∧ ‖Z p - W p‖ ≤ B * p.1 ^ NF) → (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖(X p).smulRight (Z p)‖ ≤ B ∧ ‖(Y p).smulRight (W p)‖ ≤ B ∧ ‖(X p).smulRight (Z p) - (Y p).smulRight (W p)‖ ≤ B * p.1 ^ NF) := by
          intro V _ _ X Y Z W h1 h2
          have := gbil (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) V) X Y Z W h1 h2
          have e : ∀ (a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (b : V),
              ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) V a b = a.smulRight b := by
            intro a b; ext y; simp only [ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply]
          simp only [e] at this
          exact this
        have ginv : ∀ (X Y : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (C : ℝ), 0 ≤ C → (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖X p‖ ≤ B ∧ ‖Y p‖ ≤ B ∧ ‖X p - Y p‖ ≤ B * p.1 ^ NF) →
            (∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 →
              X p ≠ 0 ∧ Y p ≠ 0 ∧ |(X p)⁻¹| ≤ C ∧ |(Y p)⁻¹| ≤ C) → (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖(X p)⁻¹‖ ≤ B ∧ ‖(Y p)⁻¹‖ ≤ B ∧ ‖(X p)⁻¹ - (Y p)⁻¹‖ ≤ B * p.1 ^ NF) := by
          intro X Y C hC ⟨B, hB, hXY⟩ hinv
          refine ⟨C + C * C * B, by positivity, fun p hp1 hp2 => ?_⟩
          obtain ⟨h1, h2, h3⟩ := hXY p hp1 hp2
          obtain ⟨k1, k2, k3, k4⟩ := hinv p hp1 hp2
          have ht : 0 ≤ p.1 ^ NF := Real.rpow_nonneg hp1.1.le _
          have hCCB : 0 ≤ C * C * B := by positivity
          simp only [Real.norm_eq_abs] at h3 ⊢
          refine ⟨by linarith, by linarith, ?_⟩
          rw [show (X p)⁻¹ - (Y p)⁻¹ = (Y p - X p) * (X p)⁻¹ * (Y p)⁻¹ by field_simp]
          rw [abs_mul, abs_mul, abs_sub_comm]
          calc |X p - Y p| * |(X p)⁻¹| * |(Y p)⁻¹| ≤ (B * p.1 ^ NF) * C * C := by gcongr
            _ ≤ (C + C * C * B) * p.1 ^ NF := by
              have := mul_nonneg hC ht
              rw [add_mul]; linarith [le_of_eq (show B * p.1 ^ NF * C * C = C * C * B * p.1 ^ NF by ring)]
        have hbase : ∀ {V : Type} [NormedAddCommGroup V] (g : EuclideanSpace ℝ (Fin d) → V)
            (gm : ℝ → EuclideanSpace ℝ (Fin d) → V) (N κ : ℝ), Continuous g → 0 ≤ κ → NF ≤ N →
            (∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, ‖g x - gm Δ x‖ ≤ κ * Δ ^ N) →
            (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∈ Set.Ioc 0 Δ₀ → p.2 ∈ Metric.closedBall x0 p.1 → ‖g p.2‖ ≤ B ∧ ‖gm p.1 p.2‖ ≤ B ∧ ‖g p.2 - gm p.1 p.2‖ ≤ B * p.1 ^ NF) := by
          intro V _ g gm N κ hg hκ hN hacc
          obtain ⟨C, hC⟩ := (isCompact_closedBall x0 Δbar).exists_bound_of_continuousOn hg.continuousOn
          have hN0 : 0 ≤ N := hNF0.trans hN
          have t1 : 0 ≤ κ * Δbar ^ N := mul_nonneg hκ (Real.rpow_nonneg hΔbar.le _)
          have t2 : 0 ≤ κ * Δbar ^ (N - NF) := mul_nonneg hκ (Real.rpow_nonneg hΔbar.le _)
          refine ⟨|C| + κ * Δbar ^ N + κ * Δbar ^ (N - NF), by positivity, fun p hp1 hp2 => ?_⟩
          have hΔ : p.1 ∈ Set.Ioc 0 Δbar := ⟨hp1.1, hp1.2.trans hΔ₀.2⟩
          have hxb : p.2 ∈ Metric.closedBall x0 Δbar := Metric.closedBall_subset_closedBall hΔ.2 hp2
          have hg1 : ‖g p.2‖ ≤ |C| := (hC _ hxb).trans (le_abs_self C)
          have ha := hacc p.1 hΔ p.2 hp2
          have hpow : κ * p.1 ^ N ≤ κ * Δbar ^ N :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp1.1.le hΔ.2 hN0) hκ
          have hsplit : p.1 ^ N = p.1 ^ (N - NF) * p.1 ^ NF := by
            rw [← Real.rpow_add hp1.1]; ring_nf
          have hpow2 : κ * p.1 ^ N ≤ κ * Δbar ^ (N - NF) * p.1 ^ NF := by
            rw [hsplit, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp1.1.le hΔ.2 (by linarith)) hκ)
              (Real.rpow_nonneg hp1.1.le _)
          have ht : 0 ≤ p.1 ^ NF := Real.rpow_nonneg hp1.1.le _
          have hn := norm_sub_norm_le (gm p.1 p.2) (g p.2)
          rw [norm_sub_rev] at hn
          refine ⟨by linarith, by linarith, ?_⟩
          calc _ ≤ κ * Δbar ^ (N - NF) * p.1 ^ NF := ha.trans hpow2
            _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C]) ht
        -- base families
        have hA0 := hbase f₁ fm₁ Nf₁ κf₁ hf₁.continuous hκf1 hNFle.1
          (fun Δ hΔ x hx => by rw [Real.norm_eq_abs]; exact hfa1 Δ hΔ x hx)
        have hV0 := hbase f₂ fm₂ Nf₂ κf₂ hf₂.continuous hκf2 hNFle.2.1
          (fun Δ hΔ x hx => by rw [Real.norm_eq_abs]; exact hfa2 Δ hΔ x hx)
        have hA1 := hbase (fderiv ℝ f₁) (fun Δ => fderiv ℝ (fm₁ Δ)) Ng₁ κg₁
          (hf₁.continuous_fderiv (by norm_num)) hκg1 hNFle.2.2.1 hga1
        have hB1 := hbase (fderiv ℝ f₂) (fun Δ => fderiv ℝ (fm₂ Δ)) Ng₂ κg₂
          (hf₂.continuous_fderiv (by norm_num)) hκg2 hNFle.2.2.2.1 hga2
        have hA2 := hbase (fderiv ℝ (fderiv ℝ f₁)) (fun Δ => fderiv ℝ (fderiv ℝ (fm₁ Δ))) Nh₁ κh₁
          ((hf₁.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)) hκh1
          hNFle.2.2.2.2.1 hha1
        have hB2 := hbase (fderiv ℝ (fderiv ℝ f₂)) (fun Δ => fderiv ℝ (fderiv ℝ (fm₂ Δ))) Nh₂ κh₂
          ((hf₂.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)) hκh2
          hNFle.2.2.2.2.2 hha2
        have hm : 0 < M⁻¹ - κf₂ * Δ₀ ^ Nf₂ := by
          have : M⁻¹ - κf₂ * Δ₀ ^ Nf₂ = M⁻¹ * (1 - Δ₀ ^ Nf₂ * M * κf₂) := by field_simp
          rw [this]; exact mul_pos (inv_pos.mpr hM0) (by linarith)
        have hI := ginv (fun p => f₂ p.2) (fun p => fm₂ p.1 p.2) (max M (M⁻¹ - κf₂ * Δ₀ ^ Nf₂)⁻¹)
          (le_max_of_le_left hM0.le) hV0 (fun p hp1 hp2 => by
            have hΔ : p.1 ∈ Set.Ioc 0 Δbar := ⟨hp1.1, hp1.2.trans hΔ₀.2⟩
            have hxb : p.2 ∈ Metric.closedBall x0 Δbar := Metric.closedBall_subset_closedBall hΔ.2 hp2
            obtain ⟨n1, n2⟩ := hne p.1 hΔ p.2 hp2
            have k1 := hM p.2 hxb
            rw [one_div] at k1
            have k2 : M⁻¹ ≤ |f₂ p.2| := by
              rw [abs_inv] at k1
              exact (inv_le_comm₀ (abs_pos.mpr n1) hM0).mp k1
            have k3 := hfa2 p.1 hΔ p.2 hp2
            have k4 : κf₂ * p.1 ^ Nf₂ ≤ κf₂ * Δ₀ ^ Nf₂ :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp1.1.le hp1.2 hNf2) hκf2
            have k5 := abs_sub_abs_le_abs_sub (f₂ p.2) (fm₂ p.1 p.2)
            have k6 : M⁻¹ - κf₂ * Δ₀ ^ Nf₂ ≤ |fm₂ p.1 p.2| := by linarith
            refine ⟨n1, n2, k1.trans (le_max_left _ _), ?_⟩
            rw [abs_inv]
            exact (inv_anti₀ hm k6).trans (le_max_right _ _))
        have k1 := gsmul _ _ _ _ hI hA2
        beta_reduce at k1
        have k2 := gmul _ _ _ _ hI hI
        beta_reduce at k2
        have k3 := gneg _ _ k2
        beta_reduce at k3
        have k4 := gsmul _ _ _ _ k3 hB1
        beta_reduce at k4
        have k5 := gsr _ _ _ _ k4 hA1
        beta_reduce at k5
        have k6 := gadd _ _ _ _ k1 k5
        beta_reduce at k6
        have k7 := gmul _ _ _ _ hA0 hI
        beta_reduce at k7
        have k8 := gmul _ _ _ _ k7 hI
        beta_reduce at k8
        have k9 := gsmul _ _ _ _ k8 hB2
        beta_reduce at k9
        have k10 := gsub _ _ _ _ k6 k9
        beta_reduce at k10
        have k11 := gsmul _ _ _ _ k2 hA1
        beta_reduce at k11
        have k12 := gmul _ _ _ _ (gconst 2) hA0
        beta_reduce at k12
        have k13 := gmul _ _ _ _ k12 hI
        beta_reduce at k13
        have k14 := gmul _ _ _ _ k13 hI
        beta_reduce at k14
        have k15 := gmul _ _ _ _ k14 hI
        beta_reduce at k15
        have k16 := gsmul _ _ _ _ k15 hB1
        beta_reduce at k16
        have k17 := gsub _ _ _ _ k11 k16
        beta_reduce at k17
        have k18 := gsr _ _ _ _ k17 hB1
        beta_reduce at k18
        have key := gsub _ _ _ _ k10 k18
        beta_reduce at key
        obtain ⟨B, hB, hkey⟩ := key
        refine ⟨B, ?_⟩
        unfold SurrogateOps.HessAccNear
        refine ⟨hNF0, hB, fun Δ hΔ x hx => ?_⟩
        have hΔ' : Δ ∈ Set.Ioc 0 Δbar := ⟨hΔ.1, hΔ.2.trans hΔ₀.2⟩
        beta_reduce
        rw [hform f₁ f₂ x hf₁.contDiffAt hf₂.contDiffAt (hne Δ hΔ' x hx).1,
          hform (fm₁ Δ) (fm₂ Δ) x (hm₁ Δ hΔ' x hx) (hm₂ Δ hΔ' x hx) (hne Δ hΔ' x hx).2]
        exact (hkey (Δ, x) hΔ hx).2.2

end SurrogateOps.Supplement

theorem solution : type_of% @SurrogateOps.Supplement.theorem_26_p2o_stage3 := @SurrogateOps.Supplement.theorem_26_p2o_stage3
