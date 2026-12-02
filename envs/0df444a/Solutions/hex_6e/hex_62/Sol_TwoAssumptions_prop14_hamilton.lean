-- Prove2me | solution 1 for TwoAssumptions.prop14_hamilton
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:14:53.134759+00:00
-- url     : https://prove2.me/submissions/20fd2958-9318-47ab-a507-f9f27d695de5

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open scoped ContDiff
namespace TwoAssumptions

theorem _root_.solution (n : ℕ)
    (u v : Fin n → ℝ → ℝ → ℝ → ℝ)
    (hu : ∀ i, ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ => u i z.1 z.2.1 z.2.2))
    (hv : ∀ i, ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ => v i z.1 z.2.1 z.2.2))
    (hdiv : ∀ i q p t, fderiv ℝ (fun q' => u i q' p t) q 1 + fderiv ℝ (fun p' => v i q p' t) p 1 = 0) :
    ∃ H : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ,
      (∀ i q p t, fderiv ℝ (fun p' => H q p' t) p (Pi.single i 1) = u i (q i) (p i) t) ∧
      (∀ i q p t, fderiv ℝ (fun q' => H q' p t) q (Pi.single i 1) = -v i (q i) (p i) t)  := by
  have hasq : ∀ V : ℝ → ℝ → ℝ → ℝ, ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ => V z.1 z.2.1 z.2.2) → ∀ q p t,
      HasDerivAt (fun q' => V q' p t) (fderiv ℝ (fun z : ℝ × ℝ × ℝ => V z.1 z.2.1 z.2.2) (q, p, t) ((1:ℝ), (0:ℝ), (0:ℝ))) q := by
    intro V hV q p t
    have h1 : HasFDerivAt (fun z : ℝ × ℝ × ℝ => V z.1 z.2.1 z.2.2)
        (fderiv ℝ (fun z : ℝ × ℝ × ℝ => V z.1 z.2.1 z.2.2) (q, p, t)) (q, p, t) :=
      ((hV.differentiable (by norm_num)) (q, p, t)).hasFDerivAt
    have h2 : HasDerivAt (fun q' : ℝ => ((q', p, t) : ℝ × ℝ × ℝ)) ((1:ℝ), (0:ℝ), (0:ℝ)) q :=
      (hasDerivAt_id q).prodMk ((hasDerivAt_const q p).prodMk (hasDerivAt_const q t))
    exact h1.comp_hasDerivAt q h2
  have hasp : ∀ V : ℝ → ℝ → ℝ → ℝ, ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ => V z.1 z.2.1 z.2.2) → ∀ q p t,
      HasDerivAt (fun p' => V q p' t) (fderiv ℝ (fun z : ℝ × ℝ × ℝ => V z.1 z.2.1 z.2.2) (q, p, t) ((0:ℝ), (1:ℝ), (0:ℝ))) p := by
    intro V hV q p t
    have h1 : HasFDerivAt (fun z : ℝ × ℝ × ℝ => V z.1 z.2.1 z.2.2)
        (fderiv ℝ (fun z : ℝ × ℝ × ℝ => V z.1 z.2.1 z.2.2) (q, p, t)) (q, p, t) :=
      ((hV.differentiable (by norm_num)) (q, p, t)).hasFDerivAt
    have h2 : HasDerivAt (fun p' : ℝ => ((q, p', t) : ℝ × ℝ × ℝ)) ((0:ℝ), (1:ℝ), (0:ℝ)) p :=
      (hasDerivAt_const p q).prodMk ((hasDerivAt_id p).prodMk (hasDerivAt_const p t))
    exact h1.comp_hasDerivAt p h2
  have hcont : ∀ V : ℝ → ℝ → ℝ → ℝ, ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ => V z.1 z.2.1 z.2.2) → ∀ w : ℝ × ℝ × ℝ,
      Continuous (fun z : ℝ × ℝ × ℝ => fderiv ℝ (fun z : ℝ × ℝ × ℝ => V z.1 z.2.1 z.2.2) z w) := by
    intro V hV w
    exact (hV.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hVc : ∀ V : ℝ → ℝ → ℝ → ℝ, ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ => V z.1 z.2.1 z.2.2) →
      Continuous (fun z : ℝ × ℝ × ℝ => V z.1 z.2.1 z.2.2) := fun V hV => hV.continuous
  have single : ∀ i, ∃ Hi : ℝ → ℝ → ℝ → ℝ, (∀ q p t, HasDerivAt (fun p' => Hi q p' t) (u i q p t) p) ∧
      (∀ q p t, HasDerivAt (fun q' => Hi q' p t) (-v i q p t) q) := by
    intro i
    have hu' := hu i
    have hv' := hv i
    refine ⟨fun q p t => (∫ s in (0:ℝ)..p, u i q s t) - ∫ r in (0:ℝ)..q, v i r 0 t, ?_, ?_⟩
    · intro q p t
      have hc : Continuous (fun s => u i q s t) :=
        (hVc (u i) hu').comp (Continuous.prodMk continuous_const (Continuous.prodMk continuous_id continuous_const))
      exact (hc.integral_hasStrictDerivAt 0 p).hasDerivAt.sub_const (∫ r in (0:ℝ)..q, v i r 0 t)
    · intro q p t
      have hcq := hcont (u i) hu' ((1:ℝ), (0:ℝ), (0:ℝ))
      obtain ⟨C, hC⟩ := ((isCompact_closedBall q 1).prod (isCompact_uIcc (a := (0:ℝ)) (b := p))).exists_bound_of_continuousOn
        ((hcq.comp (Continuous.prodMk continuous_fst (Continuous.prodMk continuous_snd continuous_const))).continuousOn)
      have hF : HasDerivAt (fun x => ∫ s in (0:ℝ)..p, u i x s t)
          (∫ s in (0:ℝ)..p, fderiv ℝ (fun z : ℝ × ℝ × ℝ => u i z.1 z.2.1 z.2.2) (q, s, t) ((1:ℝ), (0:ℝ), (0:ℝ))) q := by
        refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun x s => u i x s t) (F' := fun x s => fderiv ℝ (fun z : ℝ × ℝ × ℝ => u i z.1 z.2.1 z.2.2) (x, s, t) ((1:ℝ), (0:ℝ), (0:ℝ)))
          (s := Metric.ball q 1) (bound := fun _ => C) (Metric.ball_mem_nhds q one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
        · refine Filter.Eventually.of_forall (fun x => ?_)
          exact ((hVc (u i) hu').comp (Continuous.prodMk continuous_const (Continuous.prodMk continuous_id continuous_const))).aestronglyMeasurable
        · exact (((hVc (u i) hu').comp (Continuous.prodMk continuous_const (Continuous.prodMk continuous_id continuous_const))).intervalIntegrable _ _)
        · exact (hcq.comp (Continuous.prodMk continuous_const (Continuous.prodMk continuous_id continuous_const))).aestronglyMeasurable
        · refine Filter.Eventually.of_forall (fun s hs x hx => ?_)
          exact hC (x, s) ⟨Metric.ball_subset_closedBall hx, Set.uIoc_subset_uIcc hs⟩
        · exact intervalIntegrable_const
        · exact Filter.Eventually.of_forall (fun s hs x hx => hasq (u i) hu' x s t)
      have hG : HasDerivAt (fun q' => ∫ r in (0:ℝ)..q', v i r 0 t) (v i q 0 t) q :=
        (((hVc (v i) hv').comp (Continuous.prodMk continuous_id (Continuous.prodMk continuous_const continuous_const))).integral_hasStrictDerivAt 0 q).hasDerivAt
      have hH := hF.sub hG
      have hvt : ∀ s, fderiv ℝ (fun z : ℝ × ℝ × ℝ => u i z.1 z.2.1 z.2.2) (q, s, t) ((1:ℝ), (0:ℝ), (0:ℝ)) =
          - fderiv ℝ (fun z : ℝ × ℝ × ℝ => v i z.1 z.2.1 z.2.2) (q, s, t) ((0:ℝ), (1:ℝ), (0:ℝ)) := by
        intro s
        have := hdiv i q s t
        rw [fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv, (hasq (u i) hu' q s t).deriv, (hasp (v i) hv' q s t).deriv] at this
        linarith
      have hint : ∫ s in (0:ℝ)..p, fderiv ℝ (fun z : ℝ × ℝ × ℝ => v i z.1 z.2.1 z.2.2) (q, s, t) ((0:ℝ), (1:ℝ), (0:ℝ)) = v i q p t - v i q 0 t := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasp (v i) hv' q s t) ?_
        exact ((hcont (v i) hv' ((0:ℝ), (1:ℝ), (0:ℝ))).comp (Continuous.prodMk continuous_const (Continuous.prodMk continuous_id continuous_const))).intervalIntegrable _ _
      have hval : (∫ s in (0:ℝ)..p, fderiv ℝ (fun z : ℝ × ℝ × ℝ => u i z.1 z.2.1 z.2.2) (q, s, t) ((1:ℝ), (0:ℝ), (0:ℝ))) - v i q 0 t = -v i q p t := by
        simp_rw [hvt]
        rw [intervalIntegral.integral_neg, hint]
        ring
      rw [hval] at hH
      exact hH
  choose Hi hHp hHq using single
  have hsum : ∀ (G G' : Fin n → ℝ → ℝ), (∀ j x, HasDerivAt (G j) (G' j x) x) → ∀ (x : Fin n → ℝ) (i : Fin n),
      fderiv ℝ (fun y : Fin n → ℝ => ∑ j, G j (y j)) x (Pi.single i 1) = G' i (x i) := by
    intro G G' hG x i
    have : HasFDerivAt (fun y : Fin n → ℝ => ∑ j, G j (y j))
        (∑ j, (G' j (x j)) • (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
      refine HasFDerivAt.fun_sum (u := Finset.univ) ?_
      intro j _
      have h := HasFDerivAt.comp x (g := G j) (f := fun y : Fin n → ℝ => y j) ((hG j (x j)).hasFDerivAt) (hasFDerivAt_apply j x)
      exact h.congr_fderiv (by ext y; simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm])
    rw [this.fderiv]
    simp [Pi.single_apply]
  refine ⟨fun q p t => ∑ j, Hi j (q j) (p j) t, ?_, ?_⟩
  · intro i q p t
    exact hsum (fun j y => Hi j (q j) y t) (fun j y => u j (q j) y t) (fun j x => hHp j (q j) x t) p i
  · intro i q p t
    exact hsum (fun j y => Hi j y (p j) t) (fun j y => -v j y (p j) t) (fun j x => hHq j x (p j) t) q i


end TwoAssumptions
