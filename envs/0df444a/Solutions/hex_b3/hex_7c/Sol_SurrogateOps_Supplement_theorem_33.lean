-- Prove2me | solution 1 for SurrogateOps.Supplement.theorem_33
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:44:08.197079+00:00
-- url     : https://prove2.me/submissions/d660be22-e574-4dfd-8f03-a715c3072fee

import Mathlib
import Definitions.hex_54.hex_6d.Def_SurrogateOps_GradAccAt
import Definitions.hex_ff.hex_51.Def_SurrogateOps_HessAccAt
import Definitions.hex_40.hex_fd.Def_SurrogateOps_Supplement_VecGradAccAt
import Definitions.hex_ad.hex_8c.Def_SurrogateOps_Supplement_VecHessAccAt

open SurrogateOps
open SurrogateOps.Supplement

/-- **Theorem 33 (Hessian accuracy at `x0`).** Chen, Hare, Jarry-Bolduc, Error Analysis of Surrogate
Models Constructed through Operations on Sub-models, arXiv:2112.08411v1, Theorem 33, p.21 (standing
assumptions of §5, p.18).
For `f₁ : ℝ^d → ℝ^m`, `f₂ : ℝ^m → ℝ` in `C²`, `F = f₂ ∘ f₁`, `F̃_Δ = f̃_{2,Δ} ∘ f̃_{1,Δ}`, models exact
at `x0` and at `f₁(x0)` respectively, and `N^{gh}_F = min{N^g_1, N^g_2, N^h_1, N^h_2}`:
`‖∇²F(x0) - ∇²F̃_Δ(x0)‖ ≤ K Δ^{N^{gh}_F}` with `K` the constant of the page, and `{F̃_Δ}` provides
order-`N^{gh}_F` Hessian accuracy of `F` at `x0`.

**Formalization Note.** Order-∞ function accuracy with constant `0` is the equality of model and
function at the point (p.6). `∇f₁` is the Jacobian and `∇²f₁` the second derivative
`ℝ^d →L[ℝ] ℝ^d →L[ℝ] ℝ^m`, each with its operator norm. `Mgt₁`, `Mht₁` are `M_{∇f̃₁}(x0)`,
`M_{∇²f̃₁}(x0)` (uniform bounds at `x0`); `Mgt₂`, `Mht₂` are `M_{∇f̃₂}(f₁(x0))`, `M_{∇²f̃₂}(f₁(x0))`
(uniform bounds at `f₁(x0)`), stated as hypotheses (Corollary 5). `hm₁`, `hm₂` state that the model
Hessians exist (`ContDiffAt`: every `C²` model qualifies). -/
theorem solution {d m : ℕ} (f₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (f₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (fm₁ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (fm₂ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (Δbar Ng₁ Ng₂ Nh₁ Nh₂ κg₁ κg₂ κh₁ κh₂ Mgt₁ Mht₁ Mgt₂ Mht₂ NF K : ℝ)
    (hΔbar : 0 < Δbar) (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hm₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, ContDiffAt ℝ 2 (fm₁ Δ) x0)
    (hm₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ContDiffAt ℝ 2 (fm₂ Δ) (f₁ x0))
    (he₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, fm₁ Δ x0 = f₁ x0)
    (he₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, fm₂ Δ (f₁ x0) = f₂ (f₁ x0))
    (hg₁ : VecGradAccAt f₁ fm₁ x0 Δbar Ng₁ κg₁)
    (hh₁ : VecHessAccAt f₁ fm₁ x0 Δbar Nh₁ κh₁)
    (hg₂ : GradAccAt f₂ fm₂ (f₁ x0) Δbar Ng₂ κg₂)
    (hh₂ : HessAccAt f₂ fm₂ (f₁ x0) Δbar Nh₂ κh₂)
    (hMgt₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, ‖fderiv ℝ (fm₁ Δ) x0‖ ≤ Mgt₁)
    (hMht₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, ‖fderiv ℝ (fderiv ℝ (fm₁ Δ)) x0‖ ≤ Mht₁)
    (hMgt₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ‖fderiv ℝ (fm₂ Δ) (f₁ x0)‖ ≤ Mgt₂)
    (hMht₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ‖fderiv ℝ (fderiv ℝ (fm₂ Δ)) (f₁ x0)‖ ≤ Mht₂)
    (hNF : NF = min (min Ng₁ Ng₂) (min Nh₁ Nh₂))
    (hK : K = Mht₂ * (‖fderiv ℝ f₁ x0‖ + Mgt₁) * κg₁ * Δbar ^ (Ng₁ - NF)
        + Mht₁ * κg₂ * Δbar ^ (Ng₂ - NF)
        + (‖fderiv ℝ f₂ (f₁ x0)‖ + Mgt₂) * κh₁ * Δbar ^ (Nh₁ - NF)
        + ‖fderiv ℝ f₁ x0‖ ^ 2 * κh₂ * Δbar ^ (Nh₂ - NF)) :
    (∀ Δ ∈ Set.Ioc 0 Δbar,
      ‖fderiv ℝ (fderiv ℝ (fun x => f₂ (f₁ x))) x0
          - fderiv ℝ (fderiv ℝ (fun x => fm₂ Δ (fm₁ Δ x))) x0‖
        ≤ K * Δ ^ NF) ∧
    ∃ κ, HessAccAt (fun x => f₂ (f₁ x)) (fun Δ x => fm₂ Δ (fm₁ Δ x)) x0 Δbar NF κ := by
      have comp2 : ∀ (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
          (h : EuclideanSpace ℝ (Fin m) → ℝ), ContDiffAt ℝ 2 g x0 → ContDiffAt ℝ 2 h (g x0) →
          fderiv ℝ (fderiv ℝ (fun x => h (g x))) x0 =
            (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)) ℝ
              (fderiv ℝ h (g x0))).comp (fderiv ℝ (fderiv ℝ g) x0) +
            ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)) ℝ).flip
              (fderiv ℝ g x0)).comp ((fderiv ℝ (fderiv ℝ h) (g x0)).comp (fderiv ℝ g x0)) := by
        intro g h hg hh
        have hg1 : ∀ᶠ y in nhds x0, DifferentiableAt ℝ g y :=
          (hg.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
        have hh1 : ∀ᶠ z in nhds (g x0), DifferentiableAt ℝ h z :=
          (hh.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
        have hh1' : ∀ᶠ y in nhds x0, DifferentiableAt ℝ h (g y) :=
          hg.continuousAt.tendsto.eventually hh1
        have heq : fderiv ℝ (fun x => h (g x)) =ᶠ[nhds x0]
            fun x => (fderiv ℝ h (g x)).comp (fderiv ℝ g x) :=
          (hg1.and hh1').mono fun y hy => fderiv_comp y hy.2 hy.1
        rw [heq.fderiv_eq]
        have hc : HasFDerivAt (fun x => fderiv ℝ h (g x))
            ((fderiv ℝ (fderiv ℝ h) (g x0)).comp (fderiv ℝ g x0)) x0 :=
          ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp x0
            ((hg.differentiableAt (by norm_num)).hasFDerivAt)
        have hd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x0) x0 :=
          ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
        exact (hc.clm_comp hd).fderiv
      have alg : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
          [NormedSpace ℝ F] (A At : E →L[ℝ] F) (B Bt : E →L[ℝ] E →L[ℝ] F) (G2 G2t : F →L[ℝ] ℝ)
          (H2 H2t : F →L[ℝ] F →L[ℝ] ℝ),
          ‖((ContinuousLinearMap.compL ℝ E F ℝ G2).comp B +
            ((ContinuousLinearMap.compL ℝ E F ℝ).flip A).comp (H2.comp A)) -
           ((ContinuousLinearMap.compL ℝ E F ℝ G2t).comp Bt +
            ((ContinuousLinearMap.compL ℝ E F ℝ).flip At).comp (H2t.comp At))‖ ≤
            ‖G2‖ * ‖B - Bt‖ + ‖G2 - G2t‖ * ‖Bt‖ + ‖A‖ * ‖H2 - H2t‖ * ‖A‖
              + ‖A‖ * ‖H2t‖ * ‖A - At‖ + ‖A - At‖ * ‖H2t‖ * ‖At‖ := by
        intro E F _ _ _ _ A At B Bt G2 G2t H2 H2t
        have hC1 : ∀ L : F →L[ℝ] ℝ, ‖ContinuousLinearMap.compL ℝ E F ℝ L‖ ≤ ‖L‖ := fun L => by
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
          simp only [ContinuousLinearMap.compL_apply]
          exact ContinuousLinearMap.opNorm_comp_le _ _
        have hC2 : ∀ L : E →L[ℝ] F, ‖(ContinuousLinearMap.compL ℝ E F ℝ).flip L‖ ≤ ‖L‖ := fun L => by
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
          simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
          rw [mul_comm]
          exact ContinuousLinearMap.opNorm_comp_le _ _
        have key : ((ContinuousLinearMap.compL ℝ E F ℝ G2).comp B +
            ((ContinuousLinearMap.compL ℝ E F ℝ).flip A).comp (H2.comp A)) -
           ((ContinuousLinearMap.compL ℝ E F ℝ G2t).comp Bt +
            ((ContinuousLinearMap.compL ℝ E F ℝ).flip At).comp (H2t.comp At))
            = (ContinuousLinearMap.compL ℝ E F ℝ G2).comp (B - Bt)
              + (ContinuousLinearMap.compL ℝ E F ℝ (G2 - G2t)).comp Bt
              + ((ContinuousLinearMap.compL ℝ E F ℝ).flip A).comp ((H2 - H2t).comp A)
              + ((ContinuousLinearMap.compL ℝ E F ℝ).flip A).comp (H2t.comp (A - At))
              + ((ContinuousLinearMap.compL ℝ E F ℝ).flip (A - At)).comp (H2t.comp At) := by
          refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
          simp
          ring
        rw [key]
        have n5 : ∀ (a b c e f : E →L[ℝ] E →L[ℝ] ℝ), ‖a+b+c+e+f‖ ≤ ‖a‖+‖b‖+‖c‖+‖e‖+‖f‖ := by
          intro a b c e f
          have := norm_add_le (a+b+c+e) f
          have := norm_add_le (a+b+c) e
          have := norm_add_le (a+b) c
          have := norm_add_le a b
          linarith
        refine (n5 _ _ _ _ _).trans (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_)
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hC1 _)
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hC1 _)
        · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [mul_assoc]
          gcongr
          · exact hC2 _
          · exact ContinuousLinearMap.opNorm_comp_le _ _
        · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [mul_assoc]
          gcongr
          · exact hC2 _
          · exact ContinuousLinearMap.opNorm_comp_le _ _
        · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [mul_assoc]
          gcongr
          · exact hC2 _
          · exact ContinuousLinearMap.opNorm_comp_le _ _
      have hΔbarmem : Δbar ∈ Set.Ioc 0 Δbar := ⟨hΔbar, le_rfl⟩
      obtain ⟨hNg₁, hκg₁, hg₁⟩ := hg₁
      obtain ⟨hNh₁, hκh₁, hh₁⟩ := hh₁
      obtain ⟨hNg₂, hκg₂, hg₂⟩ := hg₂
      obtain ⟨hNh₂, hκh₂, hh₂⟩ := hh₂
      have hMgt₁0 : 0 ≤ Mgt₁ := (norm_nonneg (fderiv ℝ (fm₁ Δbar) x0)).trans (hMgt₁ Δbar hΔbarmem)
      have hMht₁0 : 0 ≤ Mht₁ := (norm_nonneg (fderiv ℝ (fderiv ℝ (fm₁ Δbar)) x0)).trans (hMht₁ Δbar hΔbarmem)
      have hMgt₂0 : 0 ≤ Mgt₂ := (norm_nonneg (fderiv ℝ (fm₂ Δbar) (f₁ x0))).trans (hMgt₂ Δbar hΔbarmem)
      have hMht₂0 : 0 ≤ Mht₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ (fm₂ Δbar)) (f₁ x0))).trans (hMht₂ Δbar hΔbarmem)
      have hNF1 : NF ≤ Ng₁ := by rw [hNF]; exact (min_le_left _ _).trans (min_le_left _ _)
      have hNF2 : NF ≤ Ng₂ := by rw [hNF]; exact (min_le_left _ _).trans (min_le_right _ _)
      have hNF3 : NF ≤ Nh₁ := by rw [hNF]; exact (min_le_right _ _).trans (min_le_left _ _)
      have hNF4 : NF ≤ Nh₂ := by rw [hNF]; exact (min_le_right _ _).trans (min_le_right _ _)
      have hNF0 : 0 ≤ NF := by rw [hNF]; exact le_min (le_min hNg₁ hNg₂) (le_min hNh₁ hNh₂)
      have main : ∀ Δ ∈ Set.Ioc 0 Δbar,
          ‖fderiv ℝ (fderiv ℝ (fun x => f₂ (f₁ x))) x0
              - fderiv ℝ (fderiv ℝ (fun x => fm₂ Δ (fm₁ Δ x))) x0‖ ≤ K * Δ ^ NF := by
        intro Δ hΔ
        have hm2' : ContDiffAt ℝ 2 (fm₂ Δ) (fm₁ Δ x0) := by rw [he₁ Δ hΔ]; exact hm₂ Δ hΔ
        rw [comp2 f₁ f₂ hf₁.contDiffAt hf₂.contDiffAt, comp2 (fm₁ Δ) (fm₂ Δ) (hm₁ Δ hΔ) hm2',
          he₁ Δ hΔ]
        refine (alg _ _ _ _ _ _ _ _).trans ?_
        have hq : 0 ≤ Δ ^ NF := Real.rpow_nonneg hΔ.1.le _
        have pw : ∀ N, NF ≤ N → Δ ^ N ≤ Δbar ^ (N - NF) * Δ ^ NF := by
          intro N hN
          rw [show Δ ^ N = Δ ^ (N - NF) * Δ ^ NF by rw [← Real.rpow_add hΔ.1, sub_add_cancel]]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hΔ.1.le hΔ.2 (sub_nonneg.2 hN)) hq
        have R1 : 0 ≤ Δbar ^ (Ng₁ - NF) := Real.rpow_nonneg hΔbar.le _
        have R2 : 0 ≤ Δbar ^ (Ng₂ - NF) := Real.rpow_nonneg hΔbar.le _
        have R3 : 0 ≤ Δbar ^ (Nh₁ - NF) := Real.rpow_nonneg hΔbar.le _
        have a1 := (hg₁ Δ hΔ).trans (mul_le_mul_of_nonneg_left (pw Ng₁ hNF1) hκg₁)
        have a2 := (hh₁ Δ hΔ).trans (mul_le_mul_of_nonneg_left (pw Nh₁ hNF3) hκh₁)
        have a3 := (hg₂ Δ hΔ).trans (mul_le_mul_of_nonneg_left (pw Ng₂ hNF2) hκg₂)
        have a4 := (hh₂ Δ hΔ).trans (mul_le_mul_of_nonneg_left (pw Nh₂ hNF4) hκh₂)
        have b1 := hMgt₁ Δ hΔ
        have b2 := hMht₁ Δ hΔ
        have b4 := hMht₂ Δ hΔ
        have k1 : 0 ≤ κg₁ * (Δbar ^ (Ng₁ - NF) * Δ ^ NF) := mul_nonneg hκg₁ (mul_nonneg R1 hq)
        have k2 : 0 ≤ κg₂ * (Δbar ^ (Ng₂ - NF) * Δ ^ NF) := mul_nonneg hκg₂ (mul_nonneg R2 hq)
        have k3 : 0 ≤ κh₁ * (Δbar ^ (Nh₁ - NF) * Δ ^ NF) := mul_nonneg hκh₁ (mul_nonneg R3 hq)
        have t1 := mul_le_mul_of_nonneg_left a2 (norm_nonneg (fderiv ℝ f₂ (f₁ x0)))
        have t2 := mul_le_mul a3 b2 (norm_nonneg (fderiv ℝ (fderiv ℝ (fm₁ Δ)) x0)) k2
        have t3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left a4 (norm_nonneg (fderiv ℝ f₁ x0))) (norm_nonneg (fderiv ℝ f₁ x0))
        have t4 := mul_le_mul (mul_le_mul_of_nonneg_left b4 (norm_nonneg (fderiv ℝ f₁ x0))) a1
          (norm_nonneg (fderiv ℝ f₁ x0 - fderiv ℝ (fm₁ Δ) x0)) (mul_nonneg (norm_nonneg (fderiv ℝ f₁ x0)) hMht₂0)
        have t5 := mul_le_mul (mul_le_mul a1 b4 (norm_nonneg (fderiv ℝ (fderiv ℝ (fm₂ Δ)) (f₁ x0))) k1) b1
          (norm_nonneg (fderiv ℝ (fm₁ Δ) x0))
          (mul_nonneg k1 hMht₂0)
        have ex : 0 ≤ Mgt₂ * (κh₁ * (Δbar ^ (Nh₁ - NF) * Δ ^ NF)) := mul_nonneg hMgt₂0 k3
        rw [hK]
        linarith
      have hK0 : 0 ≤ K := by
        have h1 := (norm_nonneg (fderiv ℝ (fderiv ℝ (fun x => f₂ (f₁ x))) x0 - fderiv ℝ (fderiv ℝ (fun x => fm₂ Δbar (fm₁ Δbar x))) x0)).trans (main Δbar hΔbarmem)
        have h2 : 0 < Δbar ^ NF := Real.rpow_pos_of_pos hΔbar _
        by_contra hneg
        rw [not_le] at hneg
        have := mul_neg_of_neg_of_pos hneg h2
        linarith
      exact ⟨main, K, hNF0, hK0, main⟩
