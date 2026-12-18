-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_4_2_gap_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:11:10.872577+00:00
-- url     : https://prove2.me/submissions/81f8f455-ae76-4c07-8d02-f2df2946d40b

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

open CarbonPricingTraffic in
theorem solution (N : Inst) (c y : N.Flow) :
    IsGreatest ((fun x => ∑ ip, c ip * (y ip - x ip)) '' N.feasible)
        (∑ ip, c ip * y ip - ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty
          (fun p : N.P i => c ⟨i, p⟩)) ∧
      sSup ((fun x => ∑ ip, c ip * (y ip - x ip)) '' N.feasible) =
        ∑ ip, c ip * y ip - ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty
          (fun p : N.P i => c ⟨i, p⟩) := by
  classical
  set μ : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c ⟨i, p⟩)
    with hμ
  have hμle : ∀ ip : N.Path, μ ip.1 ≤ c ip := fun ip =>
    Finset.inf'_le (fun p : N.P ip.1 => c ⟨ip.1, p⟩) (Finset.mem_univ ip.2)
  have hsplit : ∀ x : N.Flow, ∑ ip, c ip * (y ip - x ip) = ∑ ip, c ip * y ip - ∑ ip, c ip * x ip := by
    intro x; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hlow : ∀ x ∈ N.feasible, ∑ i, N.d i * μ i ≤ ∑ ip, c ip * x ip := by
    intro x hx
    have e : ∑ i, N.d i * μ i = ∑ ip, μ ip.1 * x ip := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hx.2 i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    exact Finset.sum_le_sum fun ip _ => mul_le_mul_of_nonneg_right (hμle ip) (hx.1 ip)
  -- an optimal vertex: all demand on a cheapest path
  have hp : ∀ i, ∃ p : N.P i, c ⟨i, p⟩ = μ i := fun i => by
    obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun p : N.P i => c ⟨i, p⟩)
    exact ⟨p, hp.symm⟩
  choose pstar hpstar using hp
  let xs : N.Flow := fun ip => if ip.2 = pstar ip.1 then N.d ip.1 else 0
  have hxs : xs ∈ N.feasible := by
    refine ⟨fun ip => ?_, fun i => ?_⟩
    · simp only [xs]; split_ifs
      · exact (N.d_pos _).le
      · exact le_refl _
    · simp only [xs]
      rw [Finset.sum_ite_eq' Finset.univ (pstar i) (fun _ => N.d i)]
      simp
  have hval : ∑ ip, c ip * xs ip = ∑ i, N.d i * μ i := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [xs, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (pstar i) (fun p => c ⟨i, p⟩ * N.d i)]
    simp only [Finset.mem_univ, if_true, hpstar i]
    ring
  have hG : IsGreatest ((fun x => ∑ ip, c ip * (y ip - x ip)) '' N.feasible)
      (∑ ip, c ip * y ip - ∑ i, N.d i * μ i) := by
    refine ⟨⟨xs, hxs, by simp only; rw [hsplit, hval]⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simp only
    rw [hsplit]
    linarith [hlow x hx]
  exact ⟨hG, hG.csSup_eq⟩
