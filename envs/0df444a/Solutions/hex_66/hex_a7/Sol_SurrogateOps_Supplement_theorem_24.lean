-- Prove2me | solution 1 for SurrogateOps.Supplement.theorem_24
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:41:54.713705+00:00
-- url     : https://prove2.me/submissions/c7fb1125-f7ce-4122-83e5-8784c87d7198

import Mathlib
import Definitions.hex_82.hex_a5.Def_SurrogateOps_FunAccNear
import Definitions.hex_6c.hex_93.Def_SurrogateOps_GradAccNear

namespace SurrogateOps.Supplement

/-- **Theorem 24 (Gradient accuracy near `x0`), for `Δ̄` chosen as in Lemma 21.** Chen, Hare,
Jarry-Bolduc, Error Analysis of Surrogate Models Constructed through Operations on Sub-models,
arXiv:2112.08411v1, Theorem 24, p.15 (with Lemma 21, p.13, and the standing assumptions of §4, p.12).
For `F = f₁/f₂`, `F̃_Δ = f̃_{1,Δ}/f̃_{2,Δ}` with function and gradient accuracy of both classes near
`x0` and `N^f_2 > 0`: (a) some `Δ₀ ∈ (0, Δ̄]` satisfies `Δ₀^{N^f_2} M_{1/f₂} κ^f_2 < 1`, and (b) for
every such `Δ₀`, `{F̃_Δ}_{(0,Δ₀]}` provides order-`N^{fg}_F` gradient accuracy of `F` near `x0`,
`N^{fg}_F = min{N^f_1, N^f_2, N^g_1, N^g_2}`.

**Formalization Note.** The page's proof bounds `1/f̃_{2,Δ}` by Lemma 21, whose "sufficiently small
`Δ̄`" is stated here as (a) with `Δ₀` for the chosen `Δ̄`; on an arbitrary `(0, Δ̄]` the conclusion is
false (`MODERATION_NOTES.md`). `M` is `M_{1/f₂}(x0)`, a bound of `|1/f₂|` on `B_Δ̄(x0)` (p.12). `hne`
is the standing assumption of §4; `hm₁`, `hm₂` state that `∇f̃_{i,Δ}` exists on `B_Δ(x0)`. -/
theorem theorem_24_p2o_stage3 {d : ℕ} (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (fm₁ fm₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (Δbar Nf₁ Nf₂ Ng₁ Ng₂ κf₁ κf₂ κg₁ κg₂ M NF : ℝ)
    (hΔbar : 0 < Δbar) (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (hne : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, f₂ x ≠ 0 ∧ fm₂ Δ x ≠ 0)
    (hM : ∀ x ∈ Metric.closedBall x0 Δbar, |1 / f₂ x| ≤ M)
    (hm₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, DifferentiableAt ℝ (fm₁ Δ) x)
    (hm₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, DifferentiableAt ℝ (fm₂ Δ) x)
    (hfa₁ : FunAccNear f₁ fm₁ x0 Δbar Nf₁ κf₁) (hfa₂ : FunAccNear f₂ fm₂ x0 Δbar Nf₂ κf₂)
    (hg₁ : GradAccNear f₁ fm₁ x0 Δbar Ng₁ κg₁) (hg₂ : GradAccNear f₂ fm₂ x0 Δbar Ng₂ κg₂)
    (hN₂ : 0 < Nf₂)
    (hNF : NF = min (min Nf₁ Nf₂) (min Ng₁ Ng₂)) :
    (∃ Δ₀ ∈ Set.Ioc 0 Δbar, Δ₀ ^ Nf₂ * M * κf₂ < 1) ∧
    ∀ Δ₀ ∈ Set.Ioc 0 Δbar, Δ₀ ^ Nf₂ * M * κf₂ < 1 →
      ∃ κ, GradAccNear (fun x => f₁ x / f₂ x) (fun Δ x => fm₁ Δ x / fm₂ Δ x) x0 Δ₀ NF κ := by
        have quot : ∀ (g h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
            DifferentiableAt ℝ g x → DifferentiableAt ℝ h x → h x ≠ 0 →
            fderiv ℝ (fun y => g y / h y) x
              = (h x)⁻¹ • fderiv ℝ g x - ((h x)⁻¹ * (h x)⁻¹ * g x) • fderiv ℝ h x := by
          intro g h x hg hh hx
          have h1 := (hasFDerivAt_inv hx).comp x hh.hasFDerivAt
          have h2 := hg.hasFDerivAt.mul h1
          have hf : (fun y => g y / h y) = fun y => g y * ((fun x => x⁻¹) ∘ h) y := by
            funext y; simp [div_eq_mul_inv]
          rw [hf]
          refine (h2.congr_fderiv ?_).fderiv
          ext v
          simp [ContinuousLinearMap.toSpanSingleton_apply]
          field_simp
          ring
        have key : ∀ (u w a b : ℝ) (a' b' c' e' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
            ‖(u • a' - (u * u * a) • b') - (w • c' - (w * w * b) • e')‖ ≤
              |u - w| * ‖a'‖ + |w| * ‖a' - c'‖ + |u - w| * (|u| + |w|) * |a| * ‖b'‖
                + |w| * |w| * |a - b| * ‖b'‖ + |w| * |w| * |b| * ‖b' - e'‖ := by
          intro u w a b a' b' c' e'
          have e : (u • a' - (u * u * a) • b') - (w • c' - (w * w * b) • e') =
              (u - w) • a' + w • (a' - c') - ((u - w) * (u + w) * a) • b'
                - (w * w * (a - b)) • b' - (w * w * b) • (b' - e') := by module
          rw [e]
          have t1 := norm_sub_le ((u - w) • a' + w • (a' - c') - ((u - w) * (u + w) * a) • b'
                - (w * w * (a - b)) • b') ((w * w * b) • (b' - e'))
          have t2 := norm_sub_le ((u - w) • a' + w • (a' - c') - ((u - w) * (u + w) * a) • b')
                ((w * w * (a - b)) • b')
          have t3 := norm_sub_le ((u - w) • a' + w • (a' - c')) (((u - w) * (u + w) * a) • b')
          have t4 := norm_add_le ((u - w) • a') (w • (a' - c'))
          simp only [norm_smul, Real.norm_eq_abs, abs_mul] at t1 t2 t3 t4
          have : |u + w| ≤ |u| + |w| := abs_add_le _ _
          have : |u - w| * |u + w| * |a| * ‖b'‖ ≤ |u - w| * (|u| + |w|) * |a| * ‖b'‖ := by gcongr
          linarith
        obtain ⟨hN1, hk1, hfa1⟩ := hfa₁
        obtain ⟨hN2, hk2, hfa2⟩ := hfa₂
        obtain ⟨hNg1, hkg1, hga1⟩ := hg₁
        obtain ⟨hNg2, hkg2, hga2⟩ := hg₂
        have hx0 : x0 ∈ Metric.closedBall x0 Δbar := Metric.mem_closedBall_self hΔbar.le
        have hΔbarI : Δbar ∈ Set.Ioc 0 Δbar := ⟨hΔbar, le_rfl⟩
        have hf20 : f₂ x0 ≠ 0 := (hne Δbar hΔbarI x0 hx0).1
        have hMpos : 0 < M := lt_of_lt_of_le (abs_pos.2 (one_div_ne_zero hf20)) (hM x0 hx0)
        refine ⟨?_, ?_⟩
        · obtain ⟨K, hK⟩ : ∃ K, K = M * κf₂ := ⟨_, rfl⟩
          have hK0 : 0 ≤ K := by rw [hK]; exact mul_nonneg hMpos.le hk2
          obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 / (2 * (K + 1))) ^ Nf₂⁻¹ := ⟨_, rfl⟩
          have hrpos : 0 < r := by rw [hr]; exact Real.rpow_pos_of_pos (by positivity) _
          refine ⟨min Δbar r, ⟨lt_min hΔbar hrpos, min_le_left _ _⟩, ?_⟩
          have h1 : (min Δbar r) ^ Nf₂ ≤ r ^ Nf₂ :=
            Real.rpow_le_rpow (le_min hΔbar.le hrpos.le) (min_le_right _ _) hN₂.le
          have h2 : r ^ Nf₂ = 1 / (2 * (K + 1)) := by
            rw [hr]; exact Real.rpow_inv_rpow (by positivity) hN₂.ne'
          have h3 : (min Δbar r) ^ Nf₂ * M * κf₂ = (min Δbar r) ^ Nf₂ * K := by rw [hK]; ring
          rw [h3]
          have h4 : (min Δbar r) ^ Nf₂ * K ≤ 1 / (2 * (K + 1)) * K :=
            mul_le_mul_of_nonneg_right (h1.trans h2.le) hK0
          have h5 : 1 / (2 * (K + 1)) * K < 1 := by
            rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
          linarith
        · intro Δ₀ hΔ₀ ht
          obtain ⟨hΔ₀pos, hΔ₀le⟩ := hΔ₀
          have hcpt : IsCompact (Metric.closedBall x0 Δbar) := isCompact_closedBall x0 Δbar
          obtain ⟨A, hA⟩ := hcpt.exists_bound_of_continuousOn hf₁.continuous.continuousOn
          obtain ⟨A1, hA1⟩ := hcpt.exists_bound_of_continuousOn
            (hf₁.continuous_fderiv one_ne_zero).continuousOn
          obtain ⟨B1, hB1⟩ := hcpt.exists_bound_of_continuousOn
            (hf₂.continuous_fderiv one_ne_zero).continuousOn
          have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA x0 hx0)
          have hA10 : 0 ≤ A1 := (norm_nonneg _).trans (hA1 x0 hx0)
          have hB10 : 0 ≤ B1 := (norm_nonneg _).trans (hB1 x0 hx0)
          have hNF0 : 0 ≤ NF := by rw [hNF]; exact le_min (le_min hN1 hN2) (le_min hNg1 hNg2)
          have hNF1 : NF ≤ Nf₁ := by rw [hNF]; exact (min_le_left _ _).trans (min_le_left _ _)
          have hNF2 : NF ≤ Nf₂ := by rw [hNF]; exact (min_le_left _ _).trans (min_le_right _ _)
          have hNG1 : NF ≤ Ng₁ := by rw [hNF]; exact (min_le_right _ _).trans (min_le_left _ _)
          have hNG2 : NF ≤ Ng₂ := by rw [hNF]; exact (min_le_right _ _).trans (min_le_right _ _)
          obtain ⟨t, htdef⟩ : ∃ t, t = Δ₀ ^ Nf₂ * M * κf₂ := ⟨_, rfl⟩
          rw [← htdef] at ht
          obtain ⟨M', hM'⟩ : ∃ M', M' = M / (1 - t) := ⟨_, rfl⟩
          have hM'pos : 0 < M' := by rw [hM']; exact div_pos hMpos (by linarith)
          obtain ⟨At, hAt⟩ : ∃ At, At = A + κf₁ * Δbar ^ Nf₁ := ⟨_, rfl⟩
          have hAt0 : 0 ≤ At := by rw [hAt]; positivity
          have hpow : ∀ N, NF ≤ N → ∀ Δ ∈ Set.Ioc 0 Δbar, Δ ^ N ≤ Δbar ^ (N - NF) * Δ ^ NF := by
            intro N hN Δ hΔ
            have e : Δ ^ N = Δ ^ (N - NF) * Δ ^ NF := by
              rw [← Real.rpow_add hΔ.1]; ring_nf
            rw [e]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hΔ.1.le hΔ.2 (by linarith))
              (Real.rpow_nonneg hΔ.1.le _)
          obtain ⟨c1, hc1⟩ : ∃ c, c = Δbar ^ (Nf₁ - NF) := ⟨_, rfl⟩
          obtain ⟨c2, hc2⟩ : ∃ c, c = Δbar ^ (Nf₂ - NF) := ⟨_, rfl⟩
          obtain ⟨cg1, hcg1⟩ : ∃ c, c = Δbar ^ (Ng₁ - NF) := ⟨_, rfl⟩
          obtain ⟨cg2, hcg2⟩ : ∃ c, c = Δbar ^ (Ng₂ - NF) := ⟨_, rfl⟩
          have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
          have hc20 : 0 ≤ c2 := by rw [hc2]; positivity
          have hcg10 : 0 ≤ cg1 := by rw [hcg1]; positivity
          have hcg20 : 0 ≤ cg2 := by rw [hcg2]; positivity
          obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = κf₂ * c2 * M * M' * A1 + M' * (κg₁ * cg1)
              + κf₂ * c2 * M * M' * (M + M') * A * B1 + M' * M' * (κf₁ * c1) * B1
              + M' * M' * At * (κg₂ * cg2) := ⟨_, rfl⟩
          have hmain : ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ x ∈ Metric.closedBall x0 Δ,
              ‖fderiv ℝ (fun x => f₁ x / f₂ x) x - fderiv ℝ (fun x => fm₁ Δ x / fm₂ Δ x) x‖
                ≤ κ * Δ ^ NF := by
            intro Δ hΔ x hx
            have hΔ' : Δ ∈ Set.Ioc 0 Δbar := ⟨hΔ.1, hΔ.2.trans hΔ₀le⟩
            have hxb : x ∈ Metric.closedBall x0 Δbar :=
              Metric.closedBall_subset_closedBall hΔ'.2 hx
            obtain ⟨hb, hbm⟩ := hne Δ hΔ' x hx
            have hX0 : 0 ≤ Δ ^ NF := Real.rpow_nonneg hΔ.1.le _
            rw [quot _ _ _ (hf₁.differentiable one_ne_zero x) (hf₂.differentiable one_ne_zero x) hb,
              quot _ _ _ (hm₁ Δ hΔ' x hx) (hm₂ Δ hΔ' x hx) hbm]
            refine (key _ _ _ _ _ _ _ _).trans ?_
            have hu : |(f₂ x)⁻¹| ≤ M := by rw [← one_div]; exact hM x hxb
            have e2 : |f₂ x - fm₂ Δ x| ≤ κf₂ * Δ ^ Nf₂ := hfa2 Δ hΔ' x hx
            have hΔN : Δ ^ Nf₂ ≤ Δ₀ ^ Nf₂ := Real.rpow_le_rpow hΔ.1.le hΔ.2 hN₂.le
            have hbpos : 0 < |f₂ x| := abs_pos.2 hb
            have hbmpos : 0 < |fm₂ Δ x| := abs_pos.2 hbm
            have hbabs : 1 ≤ M * |f₂ x| := by
              rw [abs_inv] at hu
              calc (1:ℝ) = |f₂ x|⁻¹ * |f₂ x| := (inv_mul_cancel₀ hbpos.ne').symm
                _ ≤ M * |f₂ x| := mul_le_mul_of_nonneg_right hu hbpos.le
            have htri : |f₂ x| - |fm₂ Δ x| ≤ |f₂ x - fm₂ Δ x| := abs_sub_abs_le_abs_sub _ _
            have hMk : M * (κf₂ * Δ ^ Nf₂) ≤ t := by
              rw [htdef]
              have : M * (κf₂ * Δ ^ Nf₂) ≤ M * (κf₂ * Δ₀ ^ Nf₂) := by gcongr
              linarith
            have hMb : 1 - t ≤ M * |fm₂ Δ x| := by nlinarith
            have hw : |(fm₂ Δ x)⁻¹| ≤ M' := by
              rw [abs_inv, inv_le_comm₀ hbmpos hM'pos, hM', inv_div, div_le_iff₀ hMpos]
              linarith
            have huw : |(f₂ x)⁻¹ - (fm₂ Δ x)⁻¹| ≤ κf₂ * c2 * M * M' * Δ ^ NF := by
              have e : (f₂ x)⁻¹ - (fm₂ Δ x)⁻¹ = (fm₂ Δ x - f₂ x) * (f₂ x)⁻¹ * (fm₂ Δ x)⁻¹ := by
                field_simp
              rw [e, abs_mul, abs_mul, abs_sub_comm]
              have e2' : |f₂ x - fm₂ Δ x| ≤ κf₂ * (c2 * Δ ^ NF) := by
                rw [hc2]; exact e2.trans (mul_le_mul_of_nonneg_left (hpow _ hNF2 Δ hΔ') hk2)
              calc |f₂ x - fm₂ Δ x| * |(f₂ x)⁻¹| * |(fm₂ Δ x)⁻¹|
                  ≤ (κf₂ * (c2 * Δ ^ NF)) * M * M' := by gcongr
                _ = κf₂ * c2 * M * M' * Δ ^ NF := by ring
            have ha : |f₁ x| ≤ A := by simpa [Real.norm_eq_abs] using hA x hxb
            have e1 : |f₁ x - fm₁ Δ x| ≤ κf₁ * c1 * Δ ^ NF := by
              have := (hfa1 Δ hΔ' x hx).trans (mul_le_mul_of_nonneg_left (hpow _ hNF1 Δ hΔ') hk1)
              rw [hc1]; linarith
            have hat : |fm₁ Δ x| ≤ At := by
              have h1 := abs_sub_abs_le_abs_sub (fm₁ Δ x) (f₁ x)
              rw [abs_sub_comm] at h1
              have h2 : Δ ^ Nf₁ ≤ Δbar ^ Nf₁ := Real.rpow_le_rpow hΔ.1.le hΔ'.2 hN1
              have h3 := hfa1 Δ hΔ' x hx
              have h4 : κf₁ * Δ ^ Nf₁ ≤ κf₁ * Δbar ^ Nf₁ := mul_le_mul_of_nonneg_left h2 hk1
              rw [hAt]; linarith
            have ha' : ‖fderiv ℝ f₁ x‖ ≤ A1 := hA1 x hxb
            have hb' : ‖fderiv ℝ f₂ x‖ ≤ B1 := hB1 x hxb
            have g1 : ‖fderiv ℝ f₁ x - fderiv ℝ (fm₁ Δ) x‖ ≤ κg₁ * cg1 * Δ ^ NF := by
              have := (hga1 Δ hΔ' x hx).trans (mul_le_mul_of_nonneg_left (hpow _ hNG1 Δ hΔ') hkg1)
              rw [hcg1]; linarith
            have g2 : ‖fderiv ℝ f₂ x - fderiv ℝ (fm₂ Δ) x‖ ≤ κg₂ * cg2 * Δ ^ NF := by
              have := (hga2 Δ hΔ' x hx).trans (mul_le_mul_of_nonneg_left (hpow _ hNG2 Δ hΔ') hkg2)
              rw [hcg2]; linarith
            have hM0 := hMpos.le
            have hM'0 := hM'pos.le
            have hX := hX0
            have hk2' := hk2
            have p1 : |(f₂ x)⁻¹ - (fm₂ Δ x)⁻¹| * ‖fderiv ℝ f₁ x‖ ≤ (κf₂ * c2 * M * M' * Δ ^ NF) * A1 :=
              mul_le_mul huw ha' (norm_nonneg _) (by positivity)
            have p2 : |(fm₂ Δ x)⁻¹| * ‖fderiv ℝ f₁ x - fderiv ℝ (fm₁ Δ) x‖ ≤ M' * (κg₁ * cg1 * Δ ^ NF) :=
              mul_le_mul hw g1 (norm_nonneg _) hM'0
            have p3 : |(f₂ x)⁻¹ - (fm₂ Δ x)⁻¹| * (|(f₂ x)⁻¹| + |(fm₂ Δ x)⁻¹|) * |f₁ x| * ‖fderiv ℝ f₂ x‖
                ≤ (κf₂ * c2 * M * M' * Δ ^ NF) * (M + M') * A * B1 := by
              apply mul_le_mul _ hb' (norm_nonneg _) (by positivity)
              apply mul_le_mul _ ha (abs_nonneg _) (by positivity)
              exact mul_le_mul huw (add_le_add hu hw) (by positivity) (by positivity)
            have p4 : |(fm₂ Δ x)⁻¹| * |(fm₂ Δ x)⁻¹| * |f₁ x - fm₁ Δ x| * ‖fderiv ℝ f₂ x‖
                ≤ M' * M' * (κf₁ * c1 * Δ ^ NF) * B1 := by
              apply mul_le_mul _ hb' (norm_nonneg _) (by positivity)
              apply mul_le_mul _ e1 (abs_nonneg _) (by positivity)
              exact mul_le_mul hw hw (abs_nonneg _) hM'0
            have p5 : |(fm₂ Δ x)⁻¹| * |(fm₂ Δ x)⁻¹| * |fm₁ Δ x| * ‖fderiv ℝ f₂ x - fderiv ℝ (fm₂ Δ) x‖
                ≤ M' * M' * At * (κg₂ * cg2 * Δ ^ NF) := by
              apply mul_le_mul _ g2 (norm_nonneg _) (by positivity)
              apply mul_le_mul _ hat (abs_nonneg _) (by positivity)
              exact mul_le_mul hw hw (abs_nonneg _) hM'0
            have hsum : (κf₂ * c2 * M * M' * Δ ^ NF) * A1 + M' * (κg₁ * cg1 * Δ ^ NF)
                  + (κf₂ * c2 * M * M' * Δ ^ NF) * (M + M') * A * B1
                  + M' * M' * (κf₁ * c1 * Δ ^ NF) * B1 + M' * M' * At * (κg₂ * cg2 * Δ ^ NF)
                  = κ * Δ ^ NF := by rw [hκ]; ring
            linarith
          have hκ0 : 0 ≤ κ := by
            have h := (norm_nonneg _).trans (hmain Δ₀ ⟨hΔ₀pos, le_rfl⟩ x0
              (Metric.mem_closedBall_self hΔ₀pos.le))
            have hp : 0 < Δ₀ ^ NF := Real.rpow_pos_of_pos hΔ₀pos _
            exact nonneg_of_mul_nonneg_left h hp
          exact ⟨κ, hNF0, hκ0, hmain⟩

end SurrogateOps.Supplement

theorem solution : type_of% @SurrogateOps.Supplement.theorem_24_p2o_stage3 := @SurrogateOps.Supplement.theorem_24_p2o_stage3
