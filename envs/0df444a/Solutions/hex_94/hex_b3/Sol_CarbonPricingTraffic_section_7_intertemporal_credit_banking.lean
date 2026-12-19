-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_intertemporal_credit_banking
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:37:56.394593+00:00
-- url     : https://prove2.me/submissions/73e3bb36-25cf-4f8f-a11f-bb346f288a00

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_c7.hex_4b.Thm_CarbonPricingTraffic_proposition_4_1

namespace CarbonPricingTraffic.BNK

open Filter Topology Set

theorem uniqueDiffOn_orthant {ι : Type} [Fintype ι] : UniqueDiffOn ℝ (Ici (0 : ι → ℝ)) := by
  refine uniqueDiffOn_convex (convex_Ici (0 : ι → ℝ)) ⟨fun _ => 1, ?_⟩
  rw [mem_interior]
  refine ⟨Set.pi Set.univ (fun _ => Ioi 0), fun y hy => ?_,
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi), fun i _ => by simp⟩
  exact fun i => (hy i (Set.mem_univ i)).le

open Classical in
/-- `Φ + t G` is a convex potential of `c^t` (single class, constant externalities, `t ≥ 0`). -/
theorem pot_price (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    IsConvexPotential N.feasible (fun x => Φ x + t * N.G1 g0 x)
      (Inst.pricedCost τ (N.single g0) (fun _ => t)) := by
  obtain ⟨⟨hd, hg⟩, hc⟩ := hΦ
  set L : N.Flow →L[ℝ] ℝ := t • ∑ ip, g0 ip • ContinuousLinearMap.proj ip with hL
  have hlin : ∀ x, HasFDerivAt (fun x : N.Flow => t * N.G1 g0 x) L x := by
    intro x
    have : (fun x : N.Flow => t * N.G1 g0 x) = fun x => L x := by
      funext y
      simp only [hL, Inst.G1, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [this]
    exact L.hasFDerivAt
  refine ⟨⟨hd.add fun x _ => (hlin x).differentiableAt.differentiableWithinAt, fun x hx a => ?_⟩, ?_⟩
  · have hx0 : x ∈ Ici (0 : N.Flow) := hx.1
    have h1 : HasFDerivWithinAt (fun x => Φ x + t * N.G1 g0 x)
        (fderivWithin ℝ Φ (Ici 0) x + L) (Ici 0) x :=
      (hd x hx0).hasFDerivWithinAt.add (hlin x).hasFDerivWithinAt
    rw [h1.fderivWithin (uniqueDiffOn_orthant x hx0), ContinuousLinearMap.add_apply]
    have h2 := hg x hx a
    have h3 : L (Pi.single a 1) = t * g0 a := by
      simp only [hL, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hp : Inst.pricedCost τ (N.single g0) (fun _ => t) x a = τ x a + t * g0 a := by
      simp only [Inst.pricedCost, Inst.single, Fintype.univ_unit, Finset.sum_singleton]
    rw [hp]
    convert congrArg₂ (· + ·) h2 h3 using 3
    all_goals (congr 1; exact Subsingleton.elim _ _)
  · refine hc.add ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
    simp only [Inst.G1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ip _ => by ring

end CarbonPricingTraffic.BNK

open CarbonPricingTraffic CarbonPricingTraffic.BNK in
theorem solution {S : Type} [Fintype S] (N : S → Inst)
    (τ : ∀ s, (N s).Flow → (N s).Flow) (Φ : ∀ s, (N s).Flow → ℝ)
    (hΦ : ∀ s, IsConvexPotential (N s).feasible (Φ s) (τ s)) (g0 : ∀ s, (N s).Path → ℝ)
    (B t : ℝ) (ht : 0 ≤ t) (x : ∀ s, (N s).Flow) (hx : ∀ s, x s ∈ (N s).WE1 (τ s) (g0 s) t)
    (hB : ∑ s, (N s).G1 (g0 s) (x s) ≤ B) (hcs : t * (B - ∑ s, (N s).G1 (g0 s) (x s)) = 0) :
    (∀ y : ∀ s, (N s).Flow, (∀ s, y s ∈ (N s).feasible) → ∑ s, (N s).G1 (g0 s) (y s) ≤ B →
      ∑ s, Φ s (x s) ≤ ∑ s, Φ s (y s)) ∧
    (∀ Bs : S → ℝ, ∑ s, Bs s = B → ∀ y : ∀ s, (N s).Flow,
      (∀ s, y s ∈ (N s).feasible ∧ (N s).G1 (g0 s) (y s) ≤ Bs s) →
      ∑ s, Φ s (x s) ≤ ∑ s, Φ s (y s)) := by
  have hmin : ∀ s, ∀ y ∈ (N s).feasible,
      Φ s (x s) + t * (N s).G1 (g0 s) (x s) ≤ Φ s y + t * (N s).G1 (g0 s) y := by
    intro s y hy
    have P := proposition_4_1 (N s) _ _ (pot_price (N s) (τ s) (Φ s) (hΦ s) (g0 s) t ht)
    exact (P.1 (x s) (hx s).1).1 (hx s) y hy
  have part1 : ∀ y : ∀ s, (N s).Flow, (∀ s, y s ∈ (N s).feasible) →
      ∑ s, (N s).G1 (g0 s) (y s) ≤ B → ∑ s, Φ s (x s) ≤ ∑ s, Φ s (y s) := by
    intro y hy hyB
    have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hmin s (y s) (hy s)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have h1 : t * ∑ s, (N s).G1 (g0 s) (y s) ≤ t * B := mul_le_mul_of_nonneg_left hyB ht
    nlinarith
  refine ⟨part1, fun Bs hBs y hy => part1 y (fun s => (hy s).1) ?_⟩
  rw [← hBs]
  exact Finset.sum_le_sum fun s _ => (hy s).2
