-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalyticProof_cauchy_polydisc_3d7ddf488cc0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:22.044099+00:00
-- url     : https://prove2.me/submissions/e09b4071-317e-4409-a573-432808df1948

import Mathlib
import Definitions.hex_30.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocUnifAnalytic
import Definitions.hex_5d.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocUnifAnalytic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology Complex MeasureTheory Metric
open scoped Real
open GroundTheory.Heights₂.Heights.EffectiveHS.LocUnifAnalyticProof
namespace GroundTheory.Heights₂.Heights.EffectiveHS.LocUnifAnalyticProof
theorem _root_.solution : ∀ (D : ℕ) (g : (Fin D → ℂ) → ℂ) (c : Fin D → ℂ) (r : ℝ),
    ContinuousOn g {w | ∀ j, ‖w j - c j‖ ≤ r} →
    (∀ w ∈ {w : Fin D → ℂ | ∀ j, ‖w j - c j‖ ≤ r}, ∀ j,
      DifferentiableAt ℂ (fun t => g (Function.update w j t)) (w j)) →
    ∀ z : Fin D → ℂ, (∀ j, ‖z j - c j‖ < r) →
      (2 * π * I) ^ D * g z = ∯ w in T(c, fun _ => r), (∏ j, (w j - z j)⁻¹) * g w
  | 0, g, c, r, _, _, z, _ => by
    simp [Subsingleton.elim z c]
  | D + 1, g, c, r, hc, hd, z, hz => by
    have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) (hz 0)
    have mem : ∀ (t : ℂ) (y : Fin D → ℂ), ‖t - c 0‖ ≤ r → (∀ j, ‖y j - c (Fin.succ j)‖ ≤ r) →
        (Fin.cons t y : Fin (D + 1) → ℂ) ∈ {w : Fin (D + 1) → ℂ | ∀ j, ‖w j - c j‖ ≤ r} := by
      intro t y ht hy j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using ht
      · simpa using hy j
    have h1 : DifferentiableOn ℂ (fun t => g (Fin.cons t (Fin.tail z))) (closedBall (c 0) r) := by
      intro t ht
      have hm := mem t (Fin.tail z) (by simpa [dist_eq_norm] using ht)
        (fun j => (hz j.succ).le)
      have := hd _ hm 0
      simp only [Fin.update_cons_zero, Fin.cons_zero] at this
      exact this.differentiableWithinAt
    have hz0 : z 0 ∈ ball (c 0) r := by simpa [dist_eq_norm] using hz 0
    have hC := h1.circleIntegral_sub_inv_smul hz0
    have hin : ∀ x ∈ sphere (c 0) r,
        (∯ y in T(c ∘ Fin.succ, fun _ => r), (∏ j, (y j - Fin.tail z j)⁻¹) * g (Fin.cons x y))
          = (2 * π * I) ^ D * g (Fin.cons x (Fin.tail z)) := by
      intro x hx
      have hx' : ‖x - c 0‖ ≤ r := by
        rw [mem_sphere, dist_eq_norm] at hx; exact hx.le
      refine (solution D (fun y => g (Fin.cons x y)) (c ∘ Fin.succ) r ?_ ?_
        (Fin.tail z) ?_).symm
      · have hcons : Continuous (fun y : Fin D → ℂ => (Fin.cons x y : Fin (D + 1) → ℂ)) :=
          continuous_const.finCons continuous_id
        refine hc.comp hcons.continuousOn ?_
        intro y hy; exact mem x y hx' hy
      · intro y hy j
        have := hd _ (mem x y hx' hy) j.succ
        simpa [Fin.cons_update] using this
      · intro j; exact hz j.succ
    have hint : TorusIntegrable (fun w : Fin (D + 1) → ℂ => (∏ j, (w j - z j)⁻¹) * g w) c
        (fun _ => r) := by
      have hcont : Continuous (fun θ : Fin (D + 1) → ℝ =>
          (∏ j, (torusMap c (fun _ => r) θ j - z j)⁻¹) * g (torusMap c (fun _ => r) θ)) := by
        refine Continuous.mul ?_ ?_
        · refine continuous_finsetProd _ fun j _ => ?_
          have hj : Continuous fun θ : Fin (D + 1) → ℝ => torusMap c (fun _ => r) θ j - z j := by
            unfold torusMap; fun_prop
          refine hj.inv₀ fun θ h => ?_
          have h2 := norm_torusMap_sub c hr.le θ j
          rw [sub_eq_zero] at h
          rw [h] at h2
          linarith [hz j]
        · exact hc.comp_continuous (continuous_torusMap' c _)
            fun θ j => (norm_torusMap_sub c hr.le θ j).le
      exact hcont.continuousOn.integrableOn_compact isCompact_Icc
    calc (2 * π * I) ^ (D + 1) * g z
        = (2 * π * I) ^ D * ∮ x in C(c 0, r), (x - z 0)⁻¹ • g (Fin.cons x (Fin.tail z)) := by
          rw [hC, smul_eq_mul, Fin.cons_self_tail]; ring
      _ = ∮ x in C(c 0, r), (x - z 0)⁻¹ * ∯ y in T(c ∘ Fin.succ, fun _ => r),
            (∏ j, (y j - Fin.tail z j)⁻¹) * g (Fin.cons x y) := by
          rw [← circleIntegral.integral_const_mul]
          refine circleIntegral.integral_congr hr.le fun x hx => ?_
          simp only [smul_eq_mul]
          rw [hin x hx]; ring
      _ = _ := by
          rw [torusIntegral_succ hint]
          congr 1
          funext x
          rw [← torusIntegral_const_mul]
          congr 1
          funext y
          simp [Fin.prod_univ_succ, Fin.tail]
          ring
end GroundTheory.Heights₂.Heights.EffectiveHS.LocUnifAnalyticProof
