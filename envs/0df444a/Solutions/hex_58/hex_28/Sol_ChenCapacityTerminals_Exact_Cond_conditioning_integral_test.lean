-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cond.conditioning_integral_test
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:19:00.782275+00:00
-- url     : https://prove2.me/submissions/746f0183-41e0-4e1e-86b9-71c30bad4349

import Theorems.hex_26.hex_30.Thm_ChenCapacityTerminals_Exact_Cert_demand_feasibility_iff
import Theorems.hex_9a.hex_e3.Thm_ChenCapacityTerminals_Exact_Cert_demand_feasibility_integral

set_option autoImplicit false

open Finset FlowsNetworks.MaxFlow

theorem solution {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (q : N)
    (hcapZ : ∀ p ∈ G.arcs, ∃ z : ℤ, G.cap p.1 p.2 = z) (b : N → ℕ) (P Q : ℕ) (hQ : 0 < Q) :
    -- conditioning at the rational rate η = P / Q ...
    (∀ X : Finset N, q ∉ X → (P / Q : ℝ) * (X.sum fun v => (b v : ℝ)) ≤ arcSum G G.cap Xᶜ X) ↔
    -- ... iff, after scaling capacities by the denominator Q, one integral flow from the root
    -- delivers P b(v) to every nonroot v
    ∃ g : N → N → ℝ, SupportedOnArcs G g ∧
      (∀ p ∈ G.arcs, 0 ≤ g p.1 p.2 ∧ g p.1 p.2 ≤ Q * G.cap p.1 p.2) ∧
      (∀ v, v ≠ q → -netFlowOut G g v = P * b v) ∧
      ∀ p ∈ G.arcs, ∃ z : ℤ, g p.1 p.2 = z := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  let G' : Network N :=
    { arcs := G.arcs, loopless := G.loopless, cap := fun u v => (Q : ℝ) * G.cap u v,
      cap_nonneg := fun p hp => mul_nonneg hQR.le (G.cap_nonneg p hp) }
  have hnet : ∀ g v, netFlowOut G' g v = netFlowOut G g v := fun _ _ => rfl
  have harc : ∀ X : Finset N, arcSum G' G'.cap Xᶜ X = Q * arcSum G G.cap Xᶜ X := by
    intro X
    simp only [arcSum, arcsBetween, mul_sum]
    rfl
  have hsupp : ∀ g, SupportedOnArcs G' g ↔ SupportedOnArcs G g := fun _ => Iff.rfl
  have hw : ∀ v, (0 : ℝ) ≤ P * b v := fun v => by positivity
  have hsum : ∀ X : Finset N, (X.sum fun v => (P : ℝ) * b v) = P * X.sum fun v => (b v : ℝ) :=
    fun X => (mul_sum _ _ _).symm
  -- conditioning at P/Q is the cut condition for demands P b in the scaled network
  have hcond : (∀ X : Finset N, q ∉ X → (P / Q : ℝ) * (X.sum fun v => (b v : ℝ)) ≤
      arcSum G G.cap Xᶜ X) ↔
      ∀ X : Finset N, Disjoint X {q} → (X.sum fun v => (P : ℝ) * b v) ≤ arcSum G' G'.cap Xᶜ X := by
    constructor
    · intro h X hX
      have := h X (fun hq => disjoint_left.mp hX hq (mem_singleton_self q))
      rw [hsum, harc]
      rw [div_mul_eq_mul_div, div_le_iff₀ hQR] at this
      linarith
    · intro h X hqX
      have := h X (disjoint_singleton_right.mpr hqX)
      rw [hsum, harc] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ hQR]
      linarith
  constructor
  · intro hc
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ :=
      ChenCapacityTerminals.Exact.Cert.demand_feasibility_integral G' {q} (fun v => (P : ℝ) * b v) hw
        (hcond.mp hc)
        (fun p hp => by
          obtain ⟨z, hz⟩ := hcapZ p hp
          exact ⟨Q * z, by simp only [G', hz]; push_cast; ring⟩)
        (fun v => ⟨P * b v, by push_cast; ring⟩)
    exact ⟨g, hg1, hg2, fun v hv => by rw [← hnet]; exact hg3 v (by simpa using hv), hg4⟩
  · rintro ⟨g, hg1, hg2, hg3, -⟩
    apply hcond.mpr
    exact (ChenCapacityTerminals.Exact.Cert.demand_feasibility_iff G' {q} (fun v => (P : ℝ) * b v) hw).mpr
      ⟨g, hg1, hg2, fun v hv => by rw [hnet]; exact hg3 v (by simpa using hv)⟩
