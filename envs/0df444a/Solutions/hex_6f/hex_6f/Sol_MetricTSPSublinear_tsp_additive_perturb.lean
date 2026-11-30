-- Prove2me | solution 1 for MetricTSPSublinear.tsp_additive_perturb
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:13:13.784192+00:00
-- url     : https://prove2.me/submissions/8d0f266f-b5da-455d-a757-265918e3d6af

import Definitions.hex_fa.hex_29.Def_MetricTSP_model

theorem solution {n : ℕ} (d d' : Fin n → Fin n → ℝ) (hd0 : ∀ u v, 0 ≤ d u v)
    (hd0' : ∀ u v, 0 ≤ d' u v) (ε : ℝ) (hε : ∀ u v, |d u v - d' u v| ≤ ε) :
    |MetricTSP.tspOpt d - MetricTSP.tspOpt d'| ≤ n * ε := by
  have one_side : ∀ e e' : Fin n → Fin n → ℝ, (∀ u v, 0 ≤ e u v) → (∀ u v, e u v ≤ e' u v + ε) →
      MetricTSP.tspOpt e ≤ MetricTSP.tspOpt e' + n * ε := by
    intro e e' he hle
    rw [← sub_le_iff_le_add]
    conv_rhs => unfold MetricTSP.tspOpt
    refine le_csInf ⟨_, Equiv.refl _, rfl⟩ ?_
    rintro t ⟨π, rfl⟩
    rw [sub_le_iff_le_add]
    have h1 : MetricTSP.tspOpt e ≤ MetricTSP.tourCost e π := by
      refine csInf_le ⟨0, ?_⟩ ⟨π, rfl⟩
      rintro s ⟨τ, rfl⟩
      exact Finset.sum_nonneg (fun i _ => he _ _)
    have h2 : MetricTSP.tourCost e π ≤ MetricTSP.tourCost e' π + n * ε := by
      unfold MetricTSP.tourCost
      calc ∑ i, e (π i) (π (finRotate n i)) ≤ ∑ i, (e' (π i) (π (finRotate n i)) + ε) :=
            Finset.sum_le_sum (fun i _ => hle _ _)
        _ = ∑ i, e' (π i) (π (finRotate n i)) + n * ε := by
            rw [Finset.sum_add_distrib]; simp
    linarith
  have a := one_side d d' hd0 (fun u v => by have := (abs_le.mp (hε u v)).2; linarith)
  have b := one_side d' d hd0' (fun u v => by have := (abs_le.mp (hε u v)).1; linarith)
  rw [abs_le]; constructor <;> linarith
