-- Prove2me | solution 1 for CarbonPricingTraffic.section_3_2_affine_smooth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:51:23.353137+00:00
-- url     : https://prove2.me/submissions/c14742e4-e097-4fc0-a146-74fb9d94ec4c

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_34.hex_5c.Thm_CarbonPricingTraffic_theorem_3_4_strict

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ) (hsym : ∀ i k, A i k = A k i)
    (hpsd : ∀ v : N.Flow, 0 ≤ ∑ i, ∑ k, v i * A i k * v k) (b : N.Flow) (hb : ∀ ip, 0 ≤ b ip)
    (hg : ∀ x ∈ N.feasible, ∀ ip, 0 ≤ ∑ k, A ip k * x k + b ip) :
    IsSmooth N (fun x ip => ∑ k, A ip k * x k + b ip) 1 (1 / 4) ∧
    ∀ (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ), IsConvexPotential N.feasible Φ τ →
      ContinuousOn τ N.feasible → ∀ B : ℝ,
        N.StrictlyFeasible (fun (_ : Unit) => fun x ip => ∑ k, A ip k * x k + b ip) (fun _ => B) →
        N.StrictlyImplementable τ (fun (_ : Unit) => fun x ip => ∑ k, A ip k * x k + b ip)
          (fun _ => 4 / 3 * B) := by
  have hgxy : ∀ u w : N.Flow, ∑ ip, (∑ k, A ip k * u k + b ip) * w ip =
      (∑ i, ∑ k, w i * A i k * u k) + ∑ i, b i * w i := by
    intro u w
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hswap : ∀ u w : N.Flow, ∑ i, ∑ k, u i * A i k * w k = ∑ i, ∑ k, w i * A i k * u k := by
    intro u w
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hsym k i]; ring
  have hsm : IsSmooth N (fun x ip => ∑ k, A ip k * x k + b ip) 1 (1 / 4) := by
    refine ⟨one_pos, by norm_num, by norm_num, hg, fun x hx y hy => ?_⟩
    simp only
    rw [hgxy x y, hgxy y y, hgxy x x]
    have hq := hpsd (fun i => y i - x i / 2)
    have hexp : ∑ i, ∑ k, (y i - x i / 2) * A i k * (y k - x k / 2) =
        (∑ i, ∑ k, y i * A i k * y k) - 1 / 2 * (∑ i, ∑ k, y i * A i k * x k) -
          1 / 2 * (∑ i, ∑ k, x i * A i k * y k) + 1 / 4 * (∑ i, ∑ k, x i * A i k * x k) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hexp, hswap x y] at hq
    have hbx : 0 ≤ ∑ i, b i * x i := Finset.sum_nonneg fun i _ => mul_nonneg (hb i) (hx.1 i)
    linarith
  refine ⟨hsm, fun τ Φ hΦ hτ B hB => ?_⟩
  have hgc : ContinuousOn (fun x : N.Flow => fun ip => ∑ k, A ip k * x k + b ip) N.feasible := by
    refine Continuous.continuousOn (continuous_pi fun ip => ?_)
    exact (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)).add
      continuous_const
  have h := theorem_3_4_strict N τ Φ hΦ hτ (fun (_ : Unit) => fun x ip => ∑ k, A ip k * x k + b ip)
    (fun _ => hgc) (fun _ => 1) (fun _ => 1 / 4) (fun _ => hsm) (fun _ => B) hB
  have e : (fun (_ : Unit) => ((Fintype.card Unit : ℕ) : ℝ) * ((1 : ℝ) / (1 - 1 / 4)) * B) =
      fun _ => 4 / 3 * B := by
    funext _; simp only [Fintype.card_unit, Nat.cast_one]; ring
  rw [e] at h
  exact h
