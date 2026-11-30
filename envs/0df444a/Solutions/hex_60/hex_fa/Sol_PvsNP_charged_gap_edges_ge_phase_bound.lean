-- Prove2me | solution 1 for PvsNP.charged_gap_edges_ge_phase_bound
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T23:27:38.886548+00:00
-- url     : https://prove2.me/submissions/7d7f9c41-a1fe-4a57-abd2-9ff3105d8304

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

theorem solution {Gap Edge : Type*} [DecidableEq Edge]
    (gaps : Finset Gap) (edges : Gap → Finset Edge)
    (period minimumWidth phaseBound : ℕ) (phase : Gap → Fin period)
    (charge : Gap → ℕ) (crossings : Edge → ℕ)
    (separated : (gaps : Set Gap).PairwiseDisjoint edges)
    (width : ∀ g ∈ gaps, minimumWidth ≤ (edges g).card)
    (eachEdge : ∀ g ∈ gaps, ∀ e ∈ edges g, charge g ≤ crossings e)
    (eachPhase : ∀ a : Fin period, phaseBound ≤ ∑ g ∈ gaps.filter (fun g => phase g = a), charge g) :
    minimumWidth * (period * phaseBound) ≤ ∑ e ∈ gaps.biUnion edges, crossings e := by
  have phaseSum : period * phaseBound ≤ ∑ g ∈ gaps, charge g := by
    calc
      _ = ∑ _a : Fin period, phaseBound := by simp
      _ ≤ ∑ a : Fin period, ∑ g ∈ gaps.filter (fun g => phase g = a), charge g :=
        Finset.sum_le_sum (fun a _ => eachPhase a)
      _ = _ := Finset.sum_fiberwise gaps phase charge
  have gapSum (g : Gap) (member : g ∈ gaps) :
      minimumWidth * charge g ≤ ∑ e ∈ edges g, crossings e := by
    calc
      _ ≤ (edges g).card * charge g := Nat.mul_le_mul_right _ (width g member)
      _ = ∑ _e ∈ edges g, charge g := by simp
      _ ≤ _ := Finset.sum_le_sum (eachEdge g member)
  calc
    _ ≤ minimumWidth * (∑ g ∈ gaps, charge g) := Nat.mul_le_mul_left _ phaseSum
    _ = ∑ g ∈ gaps, minimumWidth * charge g := Finset.mul_sum _ _ _
    _ ≤ ∑ g ∈ gaps, ∑ e ∈ edges g, crossings e := Finset.sum_le_sum gapSum
    _ = _ := (Finset.sum_biUnion separated).symm
