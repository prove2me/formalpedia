-- Prove2me | solution 1 for MetricTSPSublinear.sum_metric_superadd
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:46:41.793456+00:00
-- url     : https://prove2.me/submissions/e424ba24-9d92-4b8a-8c25-49aec18b28cc

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

open MetricTSPSublinear in
theorem solution {n : ℕ} (d₁ d₂ : Fin n → Fin n → ℝ) (h₁ : DoublingMST.IsMetric d₁)
    (h₂ : DoublingMST.IsMetric d₂) (S : Finset (Fin n)) :
    DoublingMST.mstWeight d₁ + DoublingMST.mstWeight d₂ ≤
      DoublingMST.mstWeight (fun u v => d₁ u v + d₂ u v) ∧
    cutLP d₁ S + cutLP d₂ S ≤ cutLP (fun u v => d₁ u v + d₂ u v) S ∧
    MetricTSP.tspOpt d₁ + MetricTSP.tspOpt d₂ ≤ MetricTSP.tspOpt (fun u v => d₁ u v + d₂ u v) := by
  classical
  set d : Fin n → Fin n → ℝ := fun u v => d₁ u v + d₂ u v with hd
  have hnn : ∀ (c : Fin n → Fin n → ℝ), DoublingMST.IsMetric c → ∀ e, 0 ≤ DoublingMST.edgeCost c e := by
    intro c hc e
    induction e with
    | _ x y =>
      show 0 ≤ min (c x y) (c y x)
      rw [hc.2.1 y x, min_self]
      have h := hc.2.2 x y x
      rw [(hc.1 x x).2 rfl, hc.2.1 y x] at h
      linarith
  have hadd : ∀ e, DoublingMST.edgeCost d e = DoublingMST.edgeCost d₁ e + DoublingMST.edgeCost d₂ e := by
    intro e
    induction e with
    | _ x y =>
      show min (d₁ x y + d₂ x y) (d₁ y x + d₂ y x) = min (d₁ x y) (d₁ y x) + min (d₂ x y) (d₂ y x)
      rw [h₁.2.1 y x, h₂.2.1 y x, min_self, min_self, min_self]
  refine ⟨?_, ?_, ?_⟩
  · -- MST
    have hbdd : ∀ c : Fin n → Fin n → ℝ, BddBelow {w : ℝ | ∃ T : Finset (Sym2 (Fin n)),
        (DoublingMST.completeGraph n).IsSpanningTree T ∧ DoublingMST.treeWeight c T = w} := by
      intro c
      refine ((Set.finite_range (DoublingMST.treeWeight c)).subset ?_).bddBelow
      rintro w ⟨T, -, rfl⟩; exact ⟨T, rfl⟩
    by_cases hT : ∃ T : Finset (Sym2 (Fin n)), (DoublingMST.completeGraph n).IsSpanningTree T
    · obtain ⟨T₀, hT₀⟩ := hT
      conv_rhs => unfold DoublingMST.mstWeight
      refine le_csInf ⟨_, T₀, hT₀, rfl⟩ ?_
      rintro w ⟨T, hT, rfl⟩
      have e : DoublingMST.treeWeight d T = DoublingMST.treeWeight d₁ T + DoublingMST.treeWeight d₂ T := by
        unfold DoublingMST.treeWeight
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun e _ => hadd e)
      rw [e]
      exact add_le_add (csInf_le (hbdd d₁) ⟨T, hT, rfl⟩) (csInf_le (hbdd d₂) ⟨T, hT, rfl⟩)
    · have hempty : ∀ c : Fin n → Fin n → ℝ, DoublingMST.mstWeight c = 0 := by
        intro c
        unfold DoublingMST.mstWeight
        have : {w : ℝ | ∃ T : Finset (Sym2 (Fin n)),
            (DoublingMST.completeGraph n).IsSpanningTree T ∧ DoublingMST.treeWeight c T = w} = ∅ := by
          ext w; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨T, hT', -⟩; exact hT ⟨T, hT'⟩
        rw [this, Real.sInf_empty]
      rw [hempty, hempty, hempty]; norm_num
  · -- Cut LP
    have hbdd : ∀ c : Fin n → Fin n → ℝ, DoublingMST.IsMetric c → BddBelow {t : ℝ |
        ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible S x ∧
          t = ∑ e ∈ pairsIn S, DoublingMST.edgeCost c e * x e} := by
      intro c hc
      refine ⟨0, ?_⟩
      rintro t ⟨x, hx, rfl⟩
      exact Finset.sum_nonneg (fun e _ => mul_nonneg (hnn c hc e) (hx.1 e))
    by_cases hX : ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible S x
    · obtain ⟨x₀, hx₀⟩ := hX
      conv_rhs => unfold cutLP
      refine le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_
      rintro t ⟨x, hx, rfl⟩
      have e : ∑ e ∈ pairsIn S, DoublingMST.edgeCost d e * x e =
          ∑ e ∈ pairsIn S, DoublingMST.edgeCost d₁ e * x e +
            ∑ e ∈ pairsIn S, DoublingMST.edgeCost d₂ e * x e := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun e _ => by rw [hadd e]; ring)
      rw [e]
      exact add_le_add (csInf_le (hbdd d₁ h₁) ⟨x, hx, rfl⟩) (csInf_le (hbdd d₂ h₂) ⟨x, hx, rfl⟩)
    · have hempty : ∀ c : Fin n → Fin n → ℝ, cutLP c S = 0 := by
        intro c
        unfold cutLP
        have : {t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible S x ∧
            t = ∑ e ∈ pairsIn S, DoublingMST.edgeCost c e * x e} = ∅ := by
          ext t; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨x, hx, -⟩; exact hX ⟨x, hx⟩
        rw [this, Real.sInf_empty]
      rw [hempty, hempty, hempty]; norm_num
  · -- TSP
    have hbdd : ∀ c : Fin n → Fin n → ℝ, BddBelow {t : ℝ | ∃ π : Equiv.Perm (Fin n),
        t = MetricTSP.tourCost c π} := by
      intro c
      refine ((Set.finite_range (fun π => MetricTSP.tourCost c π)).subset ?_).bddBelow
      rintro t ⟨π, rfl⟩; exact ⟨π, rfl⟩
    conv_rhs => unfold MetricTSP.tspOpt
    refine le_csInf ⟨_, 1, rfl⟩ ?_
    rintro t ⟨π, rfl⟩
    have e : MetricTSP.tourCost d π = MetricTSP.tourCost d₁ π + MetricTSP.tourCost d₂ π := by
      unfold MetricTSP.tourCost
      rw [← Finset.sum_add_distrib]
    rw [e]
    exact add_le_add (csInf_le (hbdd d₁) ⟨π, rfl⟩) (csInf_le (hbdd d₂) ⟨π, rfl⟩)
