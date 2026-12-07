-- Prove2me | solution 1 for SurrogateOps.Supplement.theorem_13
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:38:59.843564+00:00
-- url     : https://prove2.me/submissions/f86713da-ead7-4c0a-ad14-e625e096e8e3

import Mathlib
import Definitions.hex_82.hex_a5.Def_SurrogateOps_FunAccNear
import Definitions.hex_6c.hex_93.Def_SurrogateOps_GradAccNear
import Definitions.hex_ae.hex_b0.Def_SurrogateOps_HessAccNear

namespace SurrogateOps.Supplement

/-- **Theorem 13 (Hessian accuracy near `x0`).** Chen, Hare, Jarry-Bolduc, Error Analysis of
Surrogate Models Constructed through Operations on Sub-models, arXiv:2112.08411v1, Theorem 13, p.8.
For `F = f₁f₂` and `F̃_Δ = f̃_{1,Δ}f̃_{2,Δ}`, if each class provides order-`N^f_i` function, order-`N^g_i`
gradient and order-`N^h_i` Hessian accuracy of `f_i` near `x0`, then `{F̃_Δ}` provides order-`N^{fgh}_F`
Hessian accuracy of `F` near `x0`, `N^{fgh}_F = min{N^f_1, N^f_2, N^g_1, N^g_2, N^h_1, N^h_2}`.

**Formalization Note.** `∇²f̃_{i,Δ}(x)` must exist on `B_Δ(x0)` for the page's statement to make
sense; `hm₁`, `hm₂` state that (`ContDiffAt`: every `C²` model qualifies). The conclusion's constant
is existential and depends on neither `Δ` nor `x`. -/
theorem theorem_13_p2o_stage3 {d : ℕ} (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (fm₁ fm₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (Δbar Nf₁ Nf₂ Ng₁ Ng₂ Nh₁ Nh₂ κf₁ κf₂ κg₁ κg₂ κh₁ κh₂ NF : ℝ)
    (hΔbar : 0 < Δbar) (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hm₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, ContDiffAt ℝ 2 (fm₁ Δ) x)
    (hm₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, ContDiffAt ℝ 2 (fm₂ Δ) x)
    (hfa₁ : FunAccNear f₁ fm₁ x0 Δbar Nf₁ κf₁) (hfa₂ : FunAccNear f₂ fm₂ x0 Δbar Nf₂ κf₂)
    (hg₁ : GradAccNear f₁ fm₁ x0 Δbar Ng₁ κg₁) (hg₂ : GradAccNear f₂ fm₂ x0 Δbar Ng₂ κg₂)
    (hh₁ : HessAccNear f₁ fm₁ x0 Δbar Nh₁ κh₁) (hh₂ : HessAccNear f₂ fm₂ x0 Δbar Nh₂ κh₂)
    (hNF : NF = min (min (min Nf₁ Nf₂) (min Ng₁ Ng₂)) (min Nh₁ Nh₂)) :
    ∃ κ, HessAccNear (fun x => f₁ x * f₂ x) (fun Δ x => fm₁ Δ x * fm₂ Δ x) x0 Δbar NF κ := by
      have hprod : ∀ (u v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
          ContDiffAt ℝ 2 u x → ContDiffAt ℝ 2 v x →
          fderiv ℝ (fderiv ℝ (fun y => u y * v y)) x =
            (u x • fderiv ℝ (fderiv ℝ v) x + (fderiv ℝ u x).smulRight (fderiv ℝ v x)) +
            (v x • fderiv ℝ (fderiv ℝ u) x + (fderiv ℝ v x).smulRight (fderiv ℝ u x)) := by
        intro u v x hu hv
        have hev : fderiv ℝ (fun y => u y * v y) =ᶠ[nhds x]
            fun y => u y • fderiv ℝ v y + v y • fderiv ℝ u y := by
          filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y hu' hv'
          exact fderiv_fun_mul (hu'.differentiableAt (by norm_num)) (hv'.differentiableAt (by norm_num))
        rw [hev.fderiv_eq]
        have hu1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
          (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        have hv1 : DifferentiableAt ℝ (fderiv ℝ v) x :=
          (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        have hu0 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
        have hv0 : DifferentiableAt ℝ v x := hv.differentiableAt (by norm_num)
        exact ((hu0.hasFDerivAt.smul hv1.hasFDerivAt).add (hv0.hasFDerivAt.smul hu1.hasFDerivAt)).fderiv
      have hsc : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b : ℝ) (A B : V),
          ‖a • A - b • B‖ ≤ |a - b| * ‖A‖ + |b| * ‖A - B‖ := by
        intro V _ _ a b A B
        have : a • A - b • B = (a - b) • A + b • (A - B) := by
          module
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hsr : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (L1 L2 v1 v2 : V →L[ℝ] ℝ),
          ‖L1.smulRight v1 - L2.smulRight v2‖ ≤ ‖L1 - L2‖ * ‖v1‖ + ‖L2‖ * ‖v1 - v2‖ := by
        intro V _ _ L1 L2 v1 v2
        have : L1.smulRight v1 - L2.smulRight v2 = (L1 - L2).smulRight v1 + L2.smulRight (v1 - v2) := by
          ext y z
          simp [ContinuousLinearMap.smulRight_apply]
          ring
        rw [this]
        refine (norm_add_le ((L1 - L2).smulRight v1) (L2.smulRight (v1 - v2))).trans ?_
        rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply]
      have h4 : ∀ {V : Type} [NormedAddCommGroup V] (p1 p2 p3 p4 q1 q2 q3 q4 : V),
          ‖(p1 + p2) + (p3 + p4) - ((q1 + q2) + (q3 + q4))‖ ≤
            ‖p1 - q1‖ + ‖p2 - q2‖ + ‖p3 - q3‖ + ‖p4 - q4‖ := by
        intro V _ p1 p2 p3 p4 q1 q2 q3 q4
        have : (p1 + p2) + (p3 + p4) - ((q1 + q2) + (q3 + q4)) =
            (p1 - q1) + (p2 - q2) + (p3 - q3) + (p4 - q4) := by abel
        rw [this]
        exact norm_add₄_le
      have hnb : ∀ {V : Type} [NormedAddCommGroup V] (a b : V), ‖b‖ ≤ ‖a‖ + ‖a - b‖ := by
        intro V _ a b
        calc ‖b‖ = ‖a - (a - b)‖ := by rw [sub_sub_cancel]
          _ ≤ _ := norm_sub_le _ _
      obtain ⟨hNf1, hκf1, hF1⟩ := hfa₁
      obtain ⟨hNf2, hκf2, hF2⟩ := hfa₂
      obtain ⟨hNg1, hκg1, hG1⟩ := hg₁
      obtain ⟨hNg2, hκg2, hG2⟩ := hg₂
      obtain ⟨hNh1, hκh1, hH1⟩ := hh₁
      obtain ⟨hNh2, hκh2, hH2⟩ := hh₂
      have hK : IsCompact (Metric.closedBall x0 Δbar) := isCompact_closedBall x0 Δbar
      have hx0K : x0 ∈ Metric.closedBall x0 Δbar := Metric.mem_closedBall_self hΔbar.le
      have hD2c : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 f →
          Continuous (fderiv ℝ (fderiv ℝ f)) := fun f hf =>
        (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
      obtain ⟨A1, hA1⟩ := hK.exists_bound_of_continuousOn hf₁.continuous.continuousOn
      obtain ⟨A2, hA2⟩ := hK.exists_bound_of_continuousOn hf₂.continuous.continuousOn
      obtain ⟨G1, hGb1⟩ := hK.exists_bound_of_continuousOn
        (hf₁.continuous_fderiv (by norm_num)).continuousOn
      obtain ⟨G2, hGb2⟩ := hK.exists_bound_of_continuousOn
        (hf₂.continuous_fderiv (by norm_num)).continuousOn
      obtain ⟨H1, hHb1⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f₁)) (hD2c f₁ hf₁).continuousOn
      obtain ⟨H2, hHb2⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f₂)) (hD2c f₂ hf₂).continuousOn
      have hA1n : 0 ≤ A1 := (norm_nonneg _).trans (hA1 x0 hx0K)
      have hA2n : 0 ≤ A2 := (norm_nonneg _).trans (hA2 x0 hx0K)
      have hG1n : 0 ≤ G1 := (norm_nonneg _).trans (hGb1 x0 hx0K)
      have hG2n : 0 ≤ G2 := (norm_nonneg _).trans (hGb2 x0 hx0K)
      have hH1n : 0 ≤ H1 := (norm_nonneg _).trans (hHb1 x0 hx0K)
      have hH2n : 0 ≤ H2 := (norm_nonneg _).trans (hHb2 x0 hx0K)
      have hNF0 : 0 ≤ NF := by
        rw [hNF]; exact le_min (le_min (le_min hNf1 hNf2) (le_min hNg1 hNg2)) (le_min hNh1 hNh2)
      have lf1 : NF ≤ Nf₁ := by rw [hNF]; simp
      have lf2 : NF ≤ Nf₂ := by rw [hNF]; simp
      have lg1 : NF ≤ Ng₁ := by rw [hNF]; simp
      have lg2 : NF ≤ Ng₂ := by rw [hNF]; simp
      have lh1 : NF ≤ Nh₁ := by rw [hNF]; simp
      have lh2 : NF ≤ Nh₂ := by rw [hNF]; simp
      set L : ℝ := Δbar ^ (Nf₁ - NF) + Δbar ^ (Nf₂ - NF) + Δbar ^ (Ng₁ - NF) + Δbar ^ (Ng₂ - NF)
        + Δbar ^ (Nh₁ - NF) + Δbar ^ (Nh₂ - NF) with hL
      set Bp : ℝ := Δbar ^ Nf₁ + Δbar ^ Nf₂ + Δbar ^ Ng₁ + Δbar ^ Ng₂ with hBp
      have hpos : ∀ N : ℝ, 0 ≤ Δbar ^ N := fun N => Real.rpow_nonneg hΔbar.le N
      have hLn : 0 ≤ L := by
        have := hpos (Nf₁ - NF); have := hpos (Nf₂ - NF); have := hpos (Ng₁ - NF)
        have := hpos (Ng₂ - NF); have := hpos (Nh₁ - NF); have := hpos (Nh₂ - NF)
        rw [hL]; linarith
      have hBpn : 0 ≤ Bp := by
        have := hpos Nf₁; have := hpos Nf₂; have := hpos Ng₁; have := hpos Ng₂
        rw [hBp]; linarith
      have hpow : ∀ N : ℝ, NF ≤ N → ∀ Δ ∈ Set.Ioc 0 Δbar, Δ ^ N ≤ Δbar ^ (N - NF) * Δ ^ NF := by
        intro N hN Δ hΔ
        have h1 : Δ ^ N = Δ ^ (N - NF) * Δ ^ NF := by
          rw [← Real.rpow_add hΔ.1]; congr 1; ring
        rw [h1]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hΔ.1.le _)
        exact Real.rpow_le_rpow hΔ.1.le hΔ.2 (by linarith)
      have hpowB : ∀ N : ℝ, 0 ≤ N → ∀ Δ ∈ Set.Ioc 0 Δbar, Δ ^ N ≤ Δbar ^ N := by
        intro N hN Δ hΔ
        exact Real.rpow_le_rpow hΔ.1.le hΔ.2 hN
      have hconv : ∀ N κ : ℝ, 0 ≤ κ → NF ≤ N → Δbar ^ (N - NF) ≤ L → ∀ Δ ∈ Set.Ioc 0 Δbar,
          κ * Δ ^ N ≤ κ * L * Δ ^ NF := by
        intro N κ hκ hN hc Δ hΔ
        have he : 0 ≤ Δ ^ NF := Real.rpow_nonneg hΔ.1.le _
        calc κ * Δ ^ N ≤ κ * (Δbar ^ (N - NF) * Δ ^ NF) :=
              mul_le_mul_of_nonneg_left (hpow N hN Δ hΔ) hκ
          _ ≤ κ * (L * Δ ^ NF) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc he) hκ
          _ = κ * L * Δ ^ NF := by ring
      have hcf1 : Δbar ^ (Nf₁ - NF) ≤ L := by
        have := hpos (Nf₁ - NF); have := hpos (Nf₂ - NF); have := hpos (Ng₁ - NF)
        have := hpos (Ng₂ - NF); have := hpos (Nh₁ - NF); have := hpos (Nh₂ - NF)
        rw [hL]; linarith
      have hcf2 : Δbar ^ (Nf₂ - NF) ≤ L := by
        have := hpos (Nf₁ - NF); have := hpos (Nf₂ - NF); have := hpos (Ng₁ - NF)
        have := hpos (Ng₂ - NF); have := hpos (Nh₁ - NF); have := hpos (Nh₂ - NF)
        rw [hL]; linarith
      have hcg1 : Δbar ^ (Ng₁ - NF) ≤ L := by
        have := hpos (Nf₁ - NF); have := hpos (Nf₂ - NF); have := hpos (Ng₁ - NF)
        have := hpos (Ng₂ - NF); have := hpos (Nh₁ - NF); have := hpos (Nh₂ - NF)
        rw [hL]; linarith
      have hcg2 : Δbar ^ (Ng₂ - NF) ≤ L := by
        have := hpos (Nf₁ - NF); have := hpos (Nf₂ - NF); have := hpos (Ng₁ - NF)
        have := hpos (Ng₂ - NF); have := hpos (Nh₁ - NF); have := hpos (Nh₂ - NF)
        rw [hL]; linarith
      have hch1 : Δbar ^ (Nh₁ - NF) ≤ L := by
        have := hpos (Nf₁ - NF); have := hpos (Nf₂ - NF); have := hpos (Ng₁ - NF)
        have := hpos (Ng₂ - NF); have := hpos (Nh₁ - NF); have := hpos (Nh₂ - NF)
        rw [hL]; linarith
      have hch2 : Δbar ^ (Nh₂ - NF) ≤ L := by
        have := hpos (Nf₁ - NF); have := hpos (Nf₂ - NF); have := hpos (Ng₁ - NF)
        have := hpos (Ng₂ - NF); have := hpos (Nh₁ - NF); have := hpos (Nh₂ - NF)
        rw [hL]; linarith
      have hBf1 : Δbar ^ Nf₁ ≤ Bp := by
        have := hpos Nf₁; have := hpos Nf₂; have := hpos Ng₁; have := hpos Ng₂
        rw [hBp]; linarith
      have hBf2 : Δbar ^ Nf₂ ≤ Bp := by
        have := hpos Nf₁; have := hpos Nf₂; have := hpos Ng₁; have := hpos Ng₂
        rw [hBp]; linarith
      have hBg1 : Δbar ^ Ng₁ ≤ Bp := by
        have := hpos Nf₁; have := hpos Nf₂; have := hpos Ng₁; have := hpos Ng₂
        rw [hBp]; linarith
      have hBg2 : Δbar ^ Ng₂ ≤ Bp := by
        have := hpos Nf₁; have := hpos Nf₂; have := hpos Ng₁; have := hpos Ng₂
        rw [hBp]; linarith
      refine ⟨L * (κf₁ * H2 + (A1 + κf₁ * Bp) * κh₂ + κg₁ * G2 + (G1 + κg₁ * Bp) * κg₂
          + κf₂ * H1 + (A2 + κf₂ * Bp) * κh₁ + κg₂ * G1 + (G2 + κg₂ * Bp) * κg₁),
        hNF0, by positivity, ?_⟩
      intro Δ hΔ x hx
      have hxK : x ∈ Metric.closedBall x0 Δbar := Metric.closedBall_subset_closedBall hΔ.2 hx
      have he : 0 ≤ Δ ^ NF := Real.rpow_nonneg hΔ.1.le _
      beta_reduce
      rw [hprod f₁ f₂ x hf₁.contDiffAt hf₂.contDiffAt,
        hprod (fm₁ Δ) (fm₂ Δ) x (hm₁ Δ hΔ x hx) (hm₂ Δ hΔ x hx)]
      refine (h4 (V := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) _ _ _ _ _ _ _ _).trans ?_
      have t1 := hsc (f₁ x) (fm₁ Δ x) (fderiv ℝ (fderiv ℝ f₂) x) (fderiv ℝ (fderiv ℝ (fm₂ Δ)) x)
      have t2 := hsr (fderiv ℝ f₁ x) (fderiv ℝ (fm₁ Δ) x) (fderiv ℝ f₂ x) (fderiv ℝ (fm₂ Δ) x)
      have t3 := hsc (f₂ x) (fm₂ Δ x) (fderiv ℝ (fderiv ℝ f₁) x) (fderiv ℝ (fderiv ℝ (fm₁ Δ)) x)
      have t4 := hsr (fderiv ℝ f₂ x) (fderiv ℝ (fm₂ Δ) x) (fderiv ℝ f₁ x) (fderiv ℝ (fm₁ Δ) x)
      have e1 := (hF1 Δ hΔ x hx).trans (hconv _ _ hκf1 lf1 hcf1 Δ hΔ)
      have e2 := (hF2 Δ hΔ x hx).trans (hconv _ _ hκf2 lf2 hcf2 Δ hΔ)
      have g1 := (hG1 Δ hΔ x hx).trans (hconv _ _ hκg1 lg1 hcg1 Δ hΔ)
      have g2 := (hG2 Δ hΔ x hx).trans (hconv _ _ hκg2 lg2 hcg2 Δ hΔ)
      have k1 := (hH1 Δ hΔ x hx).trans (hconv _ _ hκh1 lh1 hch1 Δ hΔ)
      have k2 := (hH2 Δ hΔ x hx).trans (hconv _ _ hκh2 lh2 hch2 Δ hΔ)
      have b1 : |fm₁ Δ x| ≤ A1 + κf₁ * Bp := by
        have h := hnb (f₁ x) (fm₁ Δ x)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at h
        have h1 := hA1 x hxK
        rw [Real.norm_eq_abs] at h1
        have h2 := (hF1 Δ hΔ x hx).trans
          (mul_le_mul_of_nonneg_left ((hpowB _ hNf1 Δ hΔ).trans hBf1) hκf1)
        linarith
      have b2 : |fm₂ Δ x| ≤ A2 + κf₂ * Bp := by
        have h := hnb (f₂ x) (fm₂ Δ x)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at h
        have h1 := hA2 x hxK
        rw [Real.norm_eq_abs] at h1
        have h2 := (hF2 Δ hΔ x hx).trans
          (mul_le_mul_of_nonneg_left ((hpowB _ hNf2 Δ hΔ).trans hBf2) hκf2)
        linarith
      have c1 : ‖fderiv ℝ (fm₁ Δ) x‖ ≤ G1 + κg₁ * Bp := by
        have h := hnb (fderiv ℝ f₁ x) (fderiv ℝ (fm₁ Δ) x)
        have h1 := hGb1 x hxK
        have h2 := (hG1 Δ hΔ x hx).trans
          (mul_le_mul_of_nonneg_left ((hpowB _ hNg1 Δ hΔ).trans hBg1) hκg1)
        linarith
      have c2 : ‖fderiv ℝ (fm₂ Δ) x‖ ≤ G2 + κg₂ * Bp := by
        have h := hnb (fderiv ℝ f₂ x) (fderiv ℝ (fm₂ Δ) x)
        have h1 := hGb2 x hxK
        have h2 := (hG2 Δ hΔ x hx).trans
          (mul_le_mul_of_nonneg_left ((hpowB _ hNg2 Δ hΔ).trans hBg2) hκg2)
        linarith
      have p1 := mul_le_mul e1 (hHb2 x hxK) (by positivity) (by positivity)
      have p2 := mul_le_mul b1 k2 (by positivity) (by positivity)
      have p3 := mul_le_mul g1 (hGb2 x hxK) (by positivity) (by positivity)
      have p4 := mul_le_mul c1 g2 (by positivity) (by positivity)
      have p5 := mul_le_mul e2 (hHb1 x hxK) (by positivity) (by positivity)
      have p6 := mul_le_mul b2 k1 (by positivity) (by positivity)
      have p7 := mul_le_mul g2 (hGb1 x hxK) (by positivity) (by positivity)
      have p8 := mul_le_mul c2 g1 (by positivity) (by positivity)
      linarith

end SurrogateOps.Supplement

theorem solution : type_of% @SurrogateOps.Supplement.theorem_13_p2o_stage3 := @SurrogateOps.Supplement.theorem_13_p2o_stage3
