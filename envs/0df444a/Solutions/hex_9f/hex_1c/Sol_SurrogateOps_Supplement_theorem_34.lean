-- Prove2me | solution 1 for SurrogateOps.Supplement.theorem_34
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:44:30.042078+00:00
-- url     : https://prove2.me/submissions/504a50bb-1c63-41fb-a004-f05495e0df98

import Mathlib
import Definitions.hex_ae.hex_b0.Def_SurrogateOps_HessAccNear
import Definitions.hex_ad.hex_85.Def_SurrogateOps_Supplement_VecFunAccNear
import Definitions.hex_cc.hex_9b.Def_SurrogateOps_Supplement_VecGradAccNear
import Definitions.hex_88.hex_58.Def_SurrogateOps_Supplement_VecHessAccNear

open SurrogateOps
open SurrogateOps.Supplement

/-- **Theorem 34 (Hessian accuracy near `x0`), corrected.** Chen, Hare, Jarry-Bolduc, Error
Analysis of Surrogate Models Constructed through Operations on Sub-models, arXiv:2112.08411v1,
Theorem 34 and its proof, p.22 (standing assumptions of §5, p.18).
For `f₁ : ℝ^d → ℝ^m`, `f₂ : ℝ^m → ℝ` in `C²`, `F = f₂ ∘ f₁`, `F̃_Δ = f̃_{2,Δ} ∘ f̃_{1,Δ}`: if
`{f̃_{1,Δ}}` provides order-`N^f_1` function, order-`N^g_1` gradient and order-`N^h_1` Hessian accuracy
of `f₁` near `x0`, `f̃_{2,Δ}` has order-`N^f_2` function, order-`N^g_2` gradient and order-`N^h_2`
Hessian accuracy of `f₂` at the points `f₁(x)`, `x ∈ B_Δ(x0)`, `N^f_1 > 0`, `{f̃_{2,Δ}} ⊆ C³`, and
`‖∇³f̃_{2,Δ}‖ ≤ M_{∇³f̃₂}` on the segments `[f₁(x), f̃_{1,Δ}(x)]`, `x ∈ B_Δ(x0)`, then `{F̃_Δ}` provides
order-`N^{fgh}_F` Hessian accuracy of `F` near `x0`,
`N^{fgh}_F = min{N^f_1, N^f_2, N^g_1, N^g_2, N^h_1, N^h_2}`.

**Formalization Note.** As printed the theorem is false (counterexamples in `DISPROOF.md`): the page
assumes accuracy and the third-derivative bound of `f̃_{2,Δ}` near `f₁(x0)`, while the four displays of
the proof use them at `f₁(x)` and on `[f₁(x), f̃_{1,Δ}(x)]`. This statement assumes exactly what the
proof uses. `∇³f̃₂` is `iteratedFDeriv ℝ 3`, the third derivative as a trilinear map, with its operator
norm; Jacobian and second derivative of `f₁` are as in Theorem 33. `hm₁` states that
`∇²f̃_{1,Δ}` exists on `B_Δ(x0)` (`ContDiffAt`: every `C²` model qualifies). -/
theorem solution {d m : ℕ} (f₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (f₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (fm₁ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (fm₂ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (Δbar Nf₁ Nf₂ Ng₁ Ng₂ Nh₁ Nh₂ κf₁ κf₂ κg₁ κg₂ κh₁ κh₂ M3t₂ NF : ℝ)
    (hΔbar : 0 < Δbar) (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hm₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, ContDiffAt ℝ 2 (fm₁ Δ) x)
    (hm₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ContDiff ℝ 3 (fm₂ Δ))
    (hfa₁ : VecFunAccNear f₁ fm₁ x0 Δbar Nf₁ κf₁)
    (hg₁ : VecGradAccNear f₁ fm₁ x0 Δbar Ng₁ κg₁)
    (hh₁ : VecHessAccNear f₁ fm₁ x0 Δbar Nh₁ κh₁)
    (hNf₂ : 0 ≤ Nf₂) (hκf₂ : 0 ≤ κf₂) (hNg₂ : 0 ≤ Ng₂) (hκg₂ : 0 ≤ κg₂)
    (hNh₂ : 0 ≤ Nh₂) (hκh₂ : 0 ≤ κh₂)
    (hfa₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
      |f₂ (f₁ x) - fm₂ Δ (f₁ x)| ≤ κf₂ * Δ ^ Nf₂)
    (hg₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
      ‖fderiv ℝ f₂ (f₁ x) - fderiv ℝ (fm₂ Δ) (f₁ x)‖ ≤ κg₂ * Δ ^ Ng₂)
    (hh₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
      ‖fderiv ℝ (fderiv ℝ f₂) (f₁ x) - fderiv ℝ (fderiv ℝ (fm₂ Δ)) (f₁ x)‖ ≤ κh₂ * Δ ^ Nh₂)
    (hN₁ : 0 < Nf₁)
    (hM3t₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
      ∀ y ∈ segment ℝ (f₁ x) (fm₁ Δ x), ‖iteratedFDeriv ℝ 3 (fm₂ Δ) y‖ ≤ M3t₂)
    (hNF : NF = min (min (min Nf₁ Nf₂) (min Ng₁ Ng₂)) (min Nh₁ Nh₂)) :
    ∃ κ, HessAccNear (fun x => f₂ (f₁ x)) (fun Δ x => fm₂ Δ (fm₁ Δ x)) x0 Δbar NF κ := by
      have main : ∀ {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
          [NormedAddCommGroup M] [NormedSpace ℝ M] (f₁ : E → M)
            (f₂ : M → ℝ)
            (fm₁ : ℝ → E → M)
            (fm₂ : ℝ → M → ℝ) (x0 : E)
            (Δbar Nf₁ Nf₂ Ng₁ Ng₂ Nh₁ Nh₂ κf₁ κf₂ κg₁ κg₂ κh₁ κh₂ M3t₂ NF : ℝ)
            (hΔbar : 0 < Δbar) (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
            (hm₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, ContDiffAt ℝ 2 (fm₁ Δ) x)
            (hm₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ContDiff ℝ 3 (fm₂ Δ))
            (hfa₁ : VecFunAccNear f₁ fm₁ x0 Δbar Nf₁ κf₁)
            (hg₁ : VecGradAccNear f₁ fm₁ x0 Δbar Ng₁ κg₁)
            (hh₁ : VecHessAccNear f₁ fm₁ x0 Δbar Nh₁ κh₁)
            (hNf₂ : 0 ≤ Nf₂) (hκf₂ : 0 ≤ κf₂) (hNg₂ : 0 ≤ Ng₂) (hκg₂ : 0 ≤ κg₂)
            (hNh₂ : 0 ≤ Nh₂) (hκh₂ : 0 ≤ κh₂)
            (hfa₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
              |f₂ (f₁ x) - fm₂ Δ (f₁ x)| ≤ κf₂ * Δ ^ Nf₂)
            (hg₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
              ‖fderiv ℝ f₂ (f₁ x) - fderiv ℝ (fm₂ Δ) (f₁ x)‖ ≤ κg₂ * Δ ^ Ng₂)
            (hh₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
              ‖fderiv ℝ (fderiv ℝ f₂) (f₁ x) - fderiv ℝ (fderiv ℝ (fm₂ Δ)) (f₁ x)‖ ≤ κh₂ * Δ ^ Nh₂)
            (hN₁ : 0 < Nf₁)
            (hM3t₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
              ∀ y ∈ segment ℝ (f₁ x) (fm₁ Δ x), ‖iteratedFDeriv ℝ 3 (fm₂ Δ) y‖ ≤ M3t₂)
            (hNF : NF = min (min (min Nf₁ Nf₂) (min Ng₁ Ng₂)) (min Nh₁ Nh₂)),
          ∃ κ, HessAccNear (fun x => f₂ (f₁ x)) (fun Δ x => fm₂ Δ (fm₁ Δ x)) x0 Δbar NF κ := by
        intro E M _ _ _ _ _ f₁ f₂ fm₁ fm₂ x0 Δbar Nf₁ Nf₂ Ng₁ Ng₂ Nh₁ Nh₂ κf₁ κf₂ κg₁ κg₂ κh₁ κh₂ M3t₂ NF hΔbar hf₁ hf₂ hm₁ hm₂ hfa₁ hg₁ hh₁ hNf₂ hκf₂ hNg₂ hκg₂ hNh₂ hκh₂ hfa₂ hg₂ hh₂ hN₁ hM3t₂ hNF
        obtain ⟨hNf₁0, hκf₁, hfa₁'⟩ := hfa₁
        obtain ⟨hNg₁, hκg₁, hg₁'⟩ := hg₁
        obtain ⟨hNh₁, hκh₁, hh₁'⟩ := hh₁
        have hNF0 : 0 ≤ NF := by
          rw [hNF]; simp only [le_min_iff]; exact ⟨⟨⟨hN₁.le, hNf₂⟩, ⟨hNg₁, hNg₂⟩⟩, hNh₁, hNh₂⟩
        have hNFf₁ : NF ≤ Nf₁ := by
          rw [hNF]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
        have hNFg₁ : NF ≤ Ng₁ := by
          rw [hNF]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        have hNFg₂ : NF ≤ Ng₂ := by
          rw [hNF]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        have hNFh₁ : NF ≤ Nh₁ := by
          rw [hNF]; exact (min_le_right _ _).trans (min_le_left _ _)
        have hNFh₂ : NF ≤ Nh₂ := by
          rw [hNF]; exact (min_le_right _ _).trans (min_le_right _ _)
        have hM3 : 0 ≤ M3t₂ := (norm_nonneg _).trans (hM3t₂ Δbar ⟨hΔbar, le_rfl⟩ x0
          (Metric.mem_closedBall_self hΔbar.le) (f₁ x0) (left_mem_segment ℝ _ _))
        have pw : ∀ N, NF ≤ N → ∀ Δ : ℝ, 0 < Δ → Δ ≤ Δbar → Δ ^ N ≤ Δbar ^ (N - NF) * Δ ^ NF := by
          intro N hN Δ h0 h1
          have : Δ ^ N = Δ ^ (N - NF) * Δ ^ NF := by rw [← Real.rpow_add h0]; ring_nf
          rw [this]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0.le h1 (by linarith)) (Real.rpow_nonneg h0.le _)
        have lip2 : ∀ (φ : M → ℝ), ContDiff ℝ 3 φ →
            ∀ (a b : M) (C : ℝ),
            (∀ y ∈ segment ℝ a b, ‖iteratedFDeriv ℝ 3 φ y‖ ≤ C) →
            ∀ y ∈ segment ℝ a b, ‖fderiv ℝ (fderiv ℝ φ) y - fderiv ℝ (fderiv ℝ φ) a‖ ≤ C * ‖b - a‖ := by
          intro φ hφ a b C hC y hy
          have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC a (left_mem_segment ℝ a b))
          have mv : ‖iteratedFDeriv ℝ 2 φ y - iteratedFDeriv ℝ 2 φ a‖ ≤ C * ‖y - a‖ :=
            (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le
              (fun z _ => (hφ.differentiable_iteratedFDeriv (by norm_num)) z)
              (fun z hz => by rw [norm_fderiv_iteratedFDeriv]; exact hC z hz)
              (left_mem_segment ℝ a b) hy
          have hya : ‖y - a‖ ≤ ‖b - a‖ := by
            have := (convex_closedBall a ‖b - a‖).segment_subset
              (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm]) hy
            simpa [dist_eq_norm] using this
          refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v => ?_
          have e : (fderiv ℝ (fderiv ℝ φ) y - fderiv ℝ (fderiv ℝ φ) a) u v
              = (iteratedFDeriv ℝ 2 φ y - iteratedFDeriv ℝ 2 φ a) ![u, v] := by
            simp [iteratedFDeriv_two_apply]
          rw [e]
          calc _ ≤ ‖iteratedFDeriv ℝ 2 φ y - iteratedFDeriv ℝ 2 φ a‖
                * ∏ i, ‖(![u, v] : Fin 2 → M) i‖ :=
                ContinuousMultilinearMap.le_opNorm _ _
            _ = ‖iteratedFDeriv ℝ 2 φ y - iteratedFDeriv ℝ 2 φ a‖ * (‖u‖ * ‖v‖) := by
                simp [Fin.prod_univ_two]
            _ ≤ C * ‖b - a‖ * (‖u‖ * ‖v‖) := by
                gcongr; exact mv.trans (by gcongr)
            _ = _ := by ring
        have comp2 : ∀ (g : M → ℝ)
            (h : E → M) (x : E),
            ContDiff ℝ 2 g → ContDiffAt ℝ 2 h x → ∀ v w,
            fderiv ℝ (fderiv ℝ (fun y => g (h y))) x v w
              = fderiv ℝ g (h x) (fderiv ℝ (fderiv ℝ h) x v w)
                + fderiv ℝ (fderiv ℝ g) (h x) (fderiv ℝ h x v) (fderiv ℝ h x w) := by
          intro g h x hg hh v w
          have hev : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 h y := hh.eventually (by simp)
          have hfd : fderiv ℝ (fun y => g (h y)) =ᶠ[nhds x]
              fun y => (fderiv ℝ g (h y)).comp (fderiv ℝ h y) :=
            hev.mono fun y hy => fderiv_comp y (hg.differentiable (by norm_num) (h y))
              (hy.differentiableAt (by norm_num))
          have hgd : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
          have hc : HasFDerivAt (fun y => fderiv ℝ g (h y))
              ((fderiv ℝ (fderiv ℝ g) (h x)).comp (fderiv ℝ h x)) x :=
            (hgd.differentiable (by norm_num) (h x)).hasFDerivAt.comp x
              (hh.differentiableAt (by norm_num)).hasFDerivAt
          have hdd : DifferentiableAt ℝ (fderiv ℝ h) x :=
            (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
          have := hc.clm_comp hdd.hasFDerivAt
          rw [hfd.fderiv_eq, this.fderiv]
          simp [add_comm]
        have alg : ∀ (g g' : M →L[ℝ] ℝ)
            (A A' : M →L[ℝ] M →L[ℝ] ℝ)
            (J J' : E →L[ℝ] M)
            (H H' : E →L[ℝ] E →L[ℝ] M)
            (T S : E →L[ℝ] E →L[ℝ] ℝ),
            (∀ v w, T v w = g (H v w) + A (J v) (J w)) →
            (∀ v w, S v w = g' (H' v w) + A' (J' v) (J' w)) →
            ‖T - S‖ ≤ ‖g - g'‖ * ‖H‖ + ‖g'‖ * ‖H - H'‖ + ‖A - A'‖ * ‖J‖ * ‖J‖
              + ‖A'‖ * ‖J - J'‖ * ‖J‖ + ‖A'‖ * ‖J'‖ * ‖J - J'‖ := by
          intro g g' A A' J J' H H' T S hT hS
          refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
          rw [sub_apply, sub_apply, hT, hS]
          have e : g (H v w) + A (J v) (J w) - (g' (H' v w) + A' (J' v) (J' w))
              = (g - g') (H v w) + g' ((H - H') v w) + (A - A') (J v) (J w)
                + A' ((J - J') v) (J w) + A' (J' v) ((J - J') w) := by
            simp only [sub_apply, map_sub]; ring
          rw [e]
          have t1 : ‖(g - g') (H v w)‖ ≤ ‖g - g'‖ * ‖H‖ * ‖v‖ * ‖w‖ := by
            calc _ ≤ ‖g - g'‖ * ‖H v w‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ ‖g - g'‖ * (‖H‖ * ‖v‖ * ‖w‖) := by gcongr; exact ContinuousLinearMap.le_opNorm₂ _ _ _
              _ = _ := by ring
          have t2 : ‖g' ((H - H') v w)‖ ≤ ‖g'‖ * ‖H - H'‖ * ‖v‖ * ‖w‖ := by
            calc _ ≤ ‖g'‖ * ‖(H - H') v w‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ ‖g'‖ * (‖H - H'‖ * ‖v‖ * ‖w‖) := by gcongr; exact ContinuousLinearMap.le_opNorm₂ _ _ _
              _ = _ := by ring
          have t3 : ‖(A - A') (J v) (J w)‖ ≤ ‖A - A'‖ * ‖J‖ * ‖J‖ * ‖v‖ * ‖w‖ := by
            calc _ ≤ ‖A - A'‖ * ‖J v‖ * ‖J w‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
              _ ≤ ‖A - A'‖ * (‖J‖ * ‖v‖) * (‖J‖ * ‖w‖) := by
                gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
              _ = _ := by ring
          have t4 : ‖A' ((J - J') v) (J w)‖ ≤ ‖A'‖ * ‖J - J'‖ * ‖J‖ * ‖v‖ * ‖w‖ := by
            calc _ ≤ ‖A'‖ * ‖(J - J') v‖ * ‖J w‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
              _ ≤ ‖A'‖ * (‖J - J'‖ * ‖v‖) * (‖J‖ * ‖w‖) := by
                gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
              _ = _ := by ring
          have t5 : ‖A' (J' v) ((J - J') w)‖ ≤ ‖A'‖ * ‖J'‖ * ‖J - J'‖ * ‖v‖ * ‖w‖ := by
            calc _ ≤ ‖A'‖ * ‖J' v‖ * ‖(J - J') w‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
              _ ≤ ‖A'‖ * (‖J'‖ * ‖v‖) * (‖J - J'‖ * ‖w‖) := by
                gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
              _ = _ := by ring
          have h5 := norm_add_le ((g - g') (H v w) + g' ((H - H') v w) + (A - A') (J v) (J w)
            + A' ((J - J') v) (J w)) (A' (J' v) ((J - J') w))
          have h4 := norm_add_le ((g - g') (H v w) + g' ((H - H') v w) + (A - A') (J v) (J w))
            (A' ((J - J') v) (J w))
          have h3 := norm_add_le ((g - g') (H v w) + g' ((H - H') v w)) ((A - A') (J v) (J w))
          have h2 := norm_add_le ((g - g') (H v w)) (g' ((H - H') v w))
          have hring : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 a9 x y : ℝ),
              (a1*a2 + a3*a4 + a5*a6*a6 + a7*a8*a6 + a7*a9*a8)*x*y
                = a1*a2*x*y + a3*a4*x*y + a5*a6*a6*x*y + a7*a8*a6*x*y + a7*a9*a8*x*y := by
            intros; ring
          rw [hring]
          linarith
        have hK := isCompact_closedBall x0 Δbar
        have hx0K : x0 ∈ Metric.closedBall x0 Δbar := Metric.mem_closedBall_self hΔbar.le
        obtain ⟨BJ, hBJ⟩ := hK.exists_bound_of_continuousOn
          (hf₁.continuous_fderiv (by norm_num)).continuousOn
        obtain ⟨BH, hBH⟩ := hK.exists_bound_of_continuousOn
          ((hf₁.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).continuousOn
        have hK2 := hK.image hf₁.continuous
        have hx0K2 : f₁ x0 ∈ f₁ '' Metric.closedBall x0 Δbar := Set.mem_image_of_mem f₁ hx0K
        obtain ⟨Bg, hBg⟩ := hK2.exists_bound_of_continuousOn
          (hf₂.continuous_fderiv (by norm_num)).continuousOn
        obtain ⟨BA, hBA⟩ := hK2.exists_bound_of_continuousOn
          ((hf₂.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).continuousOn
        have hBJ0 : 0 ≤ BJ := (norm_nonneg _).trans (hBJ x0 hx0K)
        have hBH0 : 0 ≤ BH := (norm_nonneg _).trans (hBH x0 hx0K)
        have hBg0 : 0 ≤ Bg := (norm_nonneg _).trans (hBg _ hx0K2)
        have hBA0 : 0 ≤ BA := (norm_nonneg _).trans (hBA _ hx0K2)
        have hP0 : 0 ≤ Δbar ^ NF := Real.rpow_nonneg hΔbar.le _
        obtain ⟨cf, hcf⟩ : ∃ c : ℝ, c = κf₁ * Δbar ^ (Nf₁ - NF) := ⟨_, rfl⟩
        obtain ⟨cJ, hcJ⟩ : ∃ c : ℝ, c = κg₁ * Δbar ^ (Ng₁ - NF) := ⟨_, rfl⟩
        obtain ⟨cH, hcH⟩ : ∃ c : ℝ, c = κh₁ * Δbar ^ (Nh₁ - NF) := ⟨_, rfl⟩
        obtain ⟨cA2, hcA2⟩ : ∃ c : ℝ, c = κh₂ * Δbar ^ (Nh₂ - NF) := ⟨_, rfl⟩
        obtain ⟨cg2, hcg2⟩ : ∃ c : ℝ, c = κg₂ * Δbar ^ (Ng₂ - NF) := ⟨_, rfl⟩
        have hcf0 : 0 ≤ cf := by rw [hcf]; exact mul_nonneg hκf₁ (Real.rpow_nonneg hΔbar.le _)
        have hcJ0 : 0 ≤ cJ := by rw [hcJ]; exact mul_nonneg hκg₁ (Real.rpow_nonneg hΔbar.le _)
        have hcH0 : 0 ≤ cH := by rw [hcH]; exact mul_nonneg hκh₁ (Real.rpow_nonneg hΔbar.le _)
        have hcA20 : 0 ≤ cA2 := by rw [hcA2]; exact mul_nonneg hκh₂ (Real.rpow_nonneg hΔbar.le _)
        have hcg20 : 0 ≤ cg2 := by rw [hcg2]; exact mul_nonneg hκg₂ (Real.rpow_nonneg hΔbar.le _)
        obtain ⟨cA, hcA⟩ : ∃ c : ℝ, c = cA2 + M3t₂ * cf := ⟨_, rfl⟩
        have hcA0 : 0 ≤ cA := by rw [hcA]; positivity
        obtain ⟨C2, hC2⟩ : ∃ c : ℝ, c = BA + cA * Δbar ^ NF := ⟨_, rfl⟩
        have hC20 : 0 ≤ C2 := by rw [hC2]; positivity
        obtain ⟨cg, hcg⟩ : ∃ c : ℝ, c = cg2 + C2 * cf := ⟨_, rfl⟩
        have hcg0 : 0 ≤ cg := by rw [hcg]; positivity
        refine ⟨cg * BH + (Bg + cg * Δbar ^ NF) * cH + cA * BJ * BJ + (BA + cA * Δbar ^ NF) * cJ * BJ
          + (BA + cA * Δbar ^ NF) * (BJ + cJ * Δbar ^ NF) * cJ, hNF0, by positivity, ?_⟩
        intro Δ hΔ x hx
        obtain ⟨hΔ0, hΔ1⟩ := hΔ
        have hΔ' : Δ ∈ Set.Ioc 0 Δbar := ⟨hΔ0, hΔ1⟩
        have hxK : x ∈ Metric.closedBall x0 Δbar := Metric.closedBall_subset_closedBall hΔ1 hx
        have hP : 0 ≤ Δ ^ NF := Real.rpow_nonneg hΔ0.le _
        have hPP0 : Δ ^ NF ≤ Δbar ^ NF := Real.rpow_le_rpow hΔ0.le hΔ1 hNF0
        have ef : ‖f₁ x - fm₁ Δ x‖ ≤ cf * Δ ^ NF := (hfa₁' Δ hΔ' x hx).trans (by
          rw [hcf, mul_assoc]; exact mul_le_mul_of_nonneg_left (pw _ hNFf₁ Δ hΔ0 hΔ1) hκf₁)
        have eJ : ‖fderiv ℝ f₁ x - fderiv ℝ (fm₁ Δ) x‖ ≤ cJ * Δ ^ NF := (hg₁' Δ hΔ' x hx).trans (by
          rw [hcJ, mul_assoc]; exact mul_le_mul_of_nonneg_left (pw _ hNFg₁ Δ hΔ0 hΔ1) hκg₁)
        have eH : ‖fderiv ℝ (fderiv ℝ f₁) x - fderiv ℝ (fderiv ℝ (fm₁ Δ)) x‖ ≤ cH * Δ ^ NF :=
          (hh₁' Δ hΔ' x hx).trans (by
            rw [hcH, mul_assoc]; exact mul_le_mul_of_nonneg_left (pw _ hNFh₁ Δ hΔ0 hΔ1) hκh₁)
        have eA2 : ‖fderiv ℝ (fderiv ℝ f₂) (f₁ x) - fderiv ℝ (fderiv ℝ (fm₂ Δ)) (f₁ x)‖
            ≤ cA2 * Δ ^ NF := (hh₂ Δ hΔ' x hx).trans (by
          rw [hcA2, mul_assoc]; exact mul_le_mul_of_nonneg_left (pw _ hNFh₂ Δ hΔ0 hΔ1) hκh₂)
        have eg2 : ‖fderiv ℝ f₂ (f₁ x) - fderiv ℝ (fm₂ Δ) (f₁ x)‖ ≤ cg2 * Δ ^ NF :=
          (hg₂ Δ hΔ' x hx).trans (by
            rw [hcg2, mul_assoc]; exact mul_le_mul_of_nonneg_left (pw _ hNFg₂ Δ hΔ0 hΔ1) hκg₂)
        have hba : ‖fm₁ Δ x - f₁ x‖ ≤ cf * Δ ^ NF := (norm_sub_rev _ _).le.trans ef
        have L2 := lip2 (fm₂ Δ) (hm₂ Δ hΔ') (f₁ x) (fm₁ Δ x) M3t₂ (hM3t₂ Δ hΔ' x hx)
        have hM3b : M3t₂ * ‖fm₁ Δ x - f₁ x‖ ≤ M3t₂ * cf * Δ ^ NF := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hba hM3
        have eA : ‖fderiv ℝ (fderiv ℝ f₂) (f₁ x) - fderiv ℝ (fderiv ℝ (fm₂ Δ)) (fm₁ Δ x)‖
            ≤ cA * Δ ^ NF := by
          have h1 := L2 (fm₁ Δ x) (right_mem_segment ℝ _ _)
          have tri := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (fderiv ℝ f₂) (f₁ x))
            (fderiv ℝ (fderiv ℝ (fm₂ Δ)) (f₁ x)) (fderiv ℝ (fderiv ℝ (fm₂ Δ)) (fm₁ Δ x))
          have e' := norm_sub_rev (fderiv ℝ (fderiv ℝ (fm₂ Δ)) (f₁ x)) (fderiv ℝ (fderiv ℝ (fm₂ Δ)) (fm₁ Δ x))
          have : cA * Δ ^ NF = cA2 * Δ ^ NF + M3t₂ * cf * Δ ^ NF := by rw [hcA]; ring
          rw [this]
          linarith
        have hD2 : ∀ y ∈ segment ℝ (f₁ x) (fm₁ Δ x), ‖fderiv ℝ (fderiv ℝ (fm₂ Δ)) y‖ ≤ C2 := by
          intro y hy
          have h1 := L2 y hy
          have t1 := norm_sub_norm_le (fderiv ℝ (fderiv ℝ (fm₂ Δ)) y) (fderiv ℝ (fderiv ℝ (fm₂ Δ)) (f₁ x))
          have t2 := norm_sub_norm_le (fderiv ℝ (fderiv ℝ (fm₂ Δ)) (f₁ x)) (fderiv ℝ (fderiv ℝ f₂) (f₁ x))
          have t2' := norm_sub_rev (fderiv ℝ (fderiv ℝ (fm₂ Δ)) (f₁ x)) (fderiv ℝ (fderiv ℝ f₂) (f₁ x))
          have t3 := hBA _ (Set.mem_image_of_mem f₁ hxK)
          have t4 : cA * Δ ^ NF ≤ cA * Δbar ^ NF := mul_le_mul_of_nonneg_left hPP0 hcA0
          have : cA * Δ ^ NF = cA2 * Δ ^ NF + M3t₂ * cf * Δ ^ NF := by rw [hcA]; ring
          rw [hC2]
          linarith
        have L1 : ‖fderiv ℝ (fm₂ Δ) (fm₁ Δ x) - fderiv ℝ (fm₂ Δ) (f₁ x)‖ ≤ C2 * ‖fm₁ Δ x - f₁ x‖ :=
          (convex_segment _ _).norm_image_sub_le_of_norm_fderiv_le
            (fun z _ => (((hm₂ Δ hΔ').fderiv_right (m := 2) (by norm_num)).differentiable
              (by norm_num)) z) hD2 (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
        have eg : ‖fderiv ℝ f₂ (f₁ x) - fderiv ℝ (fm₂ Δ) (fm₁ Δ x)‖ ≤ cg * Δ ^ NF := by
          have tri := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ f₂ (f₁ x))
            (fderiv ℝ (fm₂ Δ) (f₁ x)) (fderiv ℝ (fm₂ Δ) (fm₁ Δ x))
          have e' := norm_sub_rev (fderiv ℝ (fm₂ Δ) (f₁ x)) (fderiv ℝ (fm₂ Δ) (fm₁ Δ x))
          have h2 : C2 * ‖fm₁ Δ x - f₁ x‖ ≤ C2 * cf * Δ ^ NF := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hba hC20
          have : cg * Δ ^ NF = cg2 * Δ ^ NF + C2 * cf * Δ ^ NF := by rw [hcg]; ring
          rw [this]
          linarith
        have bJ := hBJ x hxK
        have bH := hBH x hxK
        have bg := hBg _ (Set.mem_image_of_mem f₁ hxK)
        have bA := hBA _ (Set.mem_image_of_mem f₁ hxK)
        have bJ' : ‖fderiv ℝ (fm₁ Δ) x‖ ≤ BJ + cJ * Δbar ^ NF := by
          have := norm_sub_norm_le (fderiv ℝ (fm₁ Δ) x) (fderiv ℝ f₁ x)
          have e' := norm_sub_rev (fderiv ℝ (fm₁ Δ) x) (fderiv ℝ f₁ x)
          have t4 : cJ * Δ ^ NF ≤ cJ * Δbar ^ NF := mul_le_mul_of_nonneg_left hPP0 hcJ0
          linarith
        have bg' : ‖fderiv ℝ (fm₂ Δ) (fm₁ Δ x)‖ ≤ Bg + cg * Δbar ^ NF := by
          have := norm_sub_norm_le (fderiv ℝ (fm₂ Δ) (fm₁ Δ x)) (fderiv ℝ f₂ (f₁ x))
          have e' := norm_sub_rev (fderiv ℝ (fm₂ Δ) (fm₁ Δ x)) (fderiv ℝ f₂ (f₁ x))
          have t4 : cg * Δ ^ NF ≤ cg * Δbar ^ NF := mul_le_mul_of_nonneg_left hPP0 hcg0
          linarith
        have bA' : ‖fderiv ℝ (fderiv ℝ (fm₂ Δ)) (fm₁ Δ x)‖ ≤ BA + cA * Δbar ^ NF := by
          have := norm_sub_norm_le (fderiv ℝ (fderiv ℝ (fm₂ Δ)) (fm₁ Δ x)) (fderiv ℝ (fderiv ℝ f₂) (f₁ x))
          have e' := norm_sub_rev (fderiv ℝ (fderiv ℝ (fm₂ Δ)) (fm₁ Δ x)) (fderiv ℝ (fderiv ℝ f₂) (f₁ x))
          have t4 : cA * Δ ^ NF ≤ cA * Δbar ^ NF := mul_le_mul_of_nonneg_left hPP0 hcA0
          linarith
        have hT := comp2 f₂ f₁ x hf₂ hf₁.contDiffAt
        have hS := comp2 (fm₂ Δ) (fm₁ Δ) x ((hm₂ Δ hΔ').of_le (by norm_num)) (hm₁ Δ hΔ' x hx)
        have key := alg _ _ _ _ _ _ _ _ _ _ hT hS
        show ‖fderiv ℝ (fderiv ℝ (fun x => f₂ (f₁ x))) x
          - fderiv ℝ (fderiv ℝ (fun y => fm₂ Δ (fm₁ Δ y))) x‖ ≤ _
        refine key.trans ?_
        have fin : ∀ (n1 n2 n3 n4 n5 n6 n7 n8 n9 P P0 : ℝ),
            0 ≤ n1 → 0 ≤ n2 → 0 ≤ n3 → 0 ≤ n4 → 0 ≤ n5 → 0 ≤ n6 → 0 ≤ n7 → 0 ≤ n8 → 0 ≤ n9 →
            0 ≤ P → n1 ≤ cg * P → n2 ≤ BH → n3 ≤ Bg + cg * P0 → n4 ≤ cH * P → n5 ≤ cA * P →
            n6 ≤ BJ → n7 ≤ BA + cA * P0 → n8 ≤ cJ * P → n9 ≤ BJ + cJ * P0 → 0 ≤ P0 →
            n1 * n2 + n3 * n4 + n5 * n6 * n6 + n7 * n8 * n6 + n7 * n9 * n8
              ≤ (cg * BH + (Bg + cg * P0) * cH + cA * BJ * BJ + (BA + cA * P0) * cJ * BJ
                + (BA + cA * P0) * (BJ + cJ * P0) * cJ) * P := by
          intro n1 n2 n3 n4 n5 n6 n7 n8 n9 P P0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hP e1 e2 e3 e4 e5 e6 e7 e8 e9 hP0'
          have k1 : n1 * n2 ≤ cg * P * BH := mul_le_mul e1 e2 h2 (by positivity)
          have k2 : n3 * n4 ≤ (Bg + cg * P0) * (cH * P) := mul_le_mul e3 e4 h4 (by positivity)
          have k3 : n5 * n6 * n6 ≤ cA * P * BJ * BJ :=
            mul_le_mul (mul_le_mul e5 e6 h6 (by positivity)) e6 h6 (by positivity)
          have k4 : n7 * n8 * n6 ≤ (BA + cA * P0) * (cJ * P) * BJ :=
            mul_le_mul (mul_le_mul e7 e8 h8 (by positivity)) e6 h6 (by positivity)
          have k5 : n7 * n9 * n8 ≤ (BA + cA * P0) * (BJ + cJ * P0) * (cJ * P) :=
            mul_le_mul (mul_le_mul e7 e9 h9 (by positivity)) e8 h8 (by positivity)
          have : (cg * BH + (Bg + cg * P0) * cH + cA * BJ * BJ + (BA + cA * P0) * cJ * BJ
                + (BA + cA * P0) * (BJ + cJ * P0) * cJ) * P
              = cg * P * BH + (Bg + cg * P0) * (cH * P) + cA * P * BJ * BJ
                + (BA + cA * P0) * (cJ * P) * BJ + (BA + cA * P0) * (BJ + cJ * P0) * (cJ * P) := by ring
          rw [this]
          linarith
        exact fin _ _ _ _ _ _ _ _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
          (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hP
          eg bH bg' eH eA bJ bA' eJ bJ' hP0
      exact main f₁ f₂ fm₁ fm₂ x0 Δbar Nf₁ Nf₂ Ng₁ Ng₂ Nh₁ Nh₂ κf₁ κf₂ κg₁ κg₂ κh₁ κh₂ M3t₂ NF hΔbar hf₁ hf₂ hm₁ hm₂ hfa₁ hg₁ hh₁ hNf₂ hκf₂ hNg₂ hκg₂ hNh₂ hκh₂ hfa₂ hg₂ hh₂ hN₁ hM3t₂ hNF
