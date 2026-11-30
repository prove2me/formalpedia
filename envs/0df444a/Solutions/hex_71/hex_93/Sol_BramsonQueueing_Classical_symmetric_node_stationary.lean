-- Prove2me | solution 1 for BramsonQueueing.Classical.symmetric_node_stationary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:13:25.495644+00:00
-- url     : https://prove2.me/submissions/05a03cef-a0d0-4913-9ceb-77c76119f262

import Theorems.hex_6c.hex_fc.Thm_BramsonQueueing_Classical_PF_stationary_of_subbalance
import Theorems.hex_a7.hex_4c.Thm_BramsonQueueing_Classical_PF_mass_tsum
import Theorems.hex_6b.hex_ab.Thm_BramsonQueueing_Classical_PF_node_queue_balance

open scoped NNReal ENNReal
open BramsonQueueing.Classical

instance PFm28_countableState {C : Type*} [Fintype C] (D : Station C) : Countable D.State := by
  unfold Station.State; infer_instance

theorem solution {C : Type*} [Fintype C] [Nonempty C]
    (D : Station C) (α : C → ℝ≥0) (hD : D.Admissible α)
    (hSym : D.kelly = false) :
    let m : C → ℝ≥0∞ := fun k => ∑' s : ℕ, (s : ℝ≥0∞) *
      (D.mixture k s : ℝ≥0∞) * (D.stageMean k s : ℝ≥0∞)
    let ρ : ℝ≥0∞ := ∑ k ∈ D.classes, m k * (α k : ℝ≥0∞)
    let B : ℝ≥0∞ := ∑' n : ℕ, ρ ^ n /
      ∏ i ∈ Finset.range n, (D.phi (i+1) : ℝ≥0∞)
    let π : D.State → ℝ≥0∞ := fun x => B⁻¹ * ∏ i : Fin x.val.length,
      let a := x.val.get i
      (D.mixture a.1 a.2.1 : ℝ≥0∞) * (D.stageMean a.1 a.2.1 : ℝ≥0∞) *
        (α a.1 : ℝ≥0∞) / (D.phi (i.val+1) : ℝ≥0∞)
    B ≠ ⊤ → (∑' x, π x = 1) ∧ ∀ t, 0 ≤ t → ∀ y,
      ∑' x, π x * transition (D.node.queue (fun k => (α k : ℝ≥0∞))).rate t x y = π y := by
  classical
  intro m ρ B π hB
  obtain ⟨hDv, -, hreg, -⟩ := hD
  set a : C → ℝ≥0∞ := fun k => (α k : ℝ≥0∞) with ha
  have hfa : ∀ k, a k ≠ ⊤ := fun k => ENNReal.coe_ne_top
  have hmean : ∀ k, D.mean k = m k := by
    intro k
    simp [Station.mean, Station.prob, Station.meanStage, hSym, m]
  have hBn : B = D.normalizer a := by
    simp only [B, ρ, Station.normalizer, Station.load, hmean, a]
  have hπ : π = D.mass a := by
    funext x
    simp only [π, Station.mass, hBn]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Station.prob, Station.meanStage, hSym, a]
  have hnorm : ∑' x, π x = 1 := by
    rw [hπ]; exact PF.mass_tsum D hDv a hfa (by rw [← hBn]; exact hB)
  have hfin : ∀ x, D.mass a x ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top (by simp) ((hπ ▸ hnorm) ▸ ENNReal.le_tsum x)
  refine ⟨hnorm, ?_⟩
  have hst := PF.stationary_of_subbalance (D.node.queue a).rate π hreg hnorm (by
    intro y; rw [hπ]
    exact le_of_eq (PF.node_queue_balance D hDv a hfa hfin y))
  exact hst.2
