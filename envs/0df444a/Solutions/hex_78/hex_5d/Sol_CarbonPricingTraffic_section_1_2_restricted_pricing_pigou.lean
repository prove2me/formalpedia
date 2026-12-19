-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_restricted_pricing_pigou
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:14:10.3754+00:00
-- url     : https://prove2.me/submissions/66beca3c-573e-4b7f-a5e8-4b52a511a112

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then x ⟨(), 0⟩ else 1
    let T : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
    (∀ y ∈ N.feasible, 3 / 4 ≤ T y) ∧
    (∀ θ : ℝ, 0 ≤ θ → ∀ x : N.Flow,
      N.IsWardrop (fun y ip => τ y ip + if (ip.2 : Fin 2) = 0 then 0 else θ) x →
        x ⟨(), 0⟩ = 1 ∧ T x = 1) ∧
    ∃ xs : N.Flow, N.IsWardrop (fun y ip => τ y ip + if (ip.2 : Fin 2) = 0 then 1 / 2 else 0) xs ∧
      T xs = 3 / 4 := by
  intro N τ T
  have hall : ∀ ip : N.Path, ip = ⟨(), 0⟩ ∨ ip = ⟨(), 1⟩ := by
    rintro ⟨u, p⟩
    have hu : u = () := rfl
    subst hu
    fin_cases p
    · left; rfl
    · right; rfl
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), 0⟩ + f ⟨(), 1⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique]
    exact Fin.sum_univ_two (fun p => f ⟨default, p⟩)
  have hfeas : ∀ x : N.Flow, x ∈ N.feasible ↔ 0 ≤ x ⟨(), 0⟩ ∧ 0 ≤ x ⟨(), 1⟩ ∧
      x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1 := by
    intro x
    constructor
    · rintro ⟨h0, hd⟩
      refine ⟨h0 _, h0 _, ?_⟩
      have := hd ()
      rw [Fin.sum_univ_two] at this
      exact this
    · rintro ⟨h0, h1, hs⟩
      refine ⟨fun ip => ?_, fun i => ?_⟩
      · rcases hall ip with rfl | rfl
        · exact h0
        · exact h1
      · show ∑ p : Fin 2, x ⟨i, p⟩ = 1
        rw [Fin.sum_univ_two]; exact hs
  have v0 : ∀ (a b : ℝ), (if (0 : Fin 2) = 0 then a else b) = a := fun a b => by simp
  have v1 : ∀ (a b : ℝ), (if (1 : Fin 2) = 0 then a else b) = b := fun a b => by simp +decide
  have hτ0 : ∀ x : N.Flow, τ x ⟨(), 0⟩ = x ⟨(), 0⟩ := fun x => v0 _ 1
  have hτ1 : ∀ x : N.Flow, τ x ⟨(), 1⟩ = 1 := fun x => v1 (x ⟨(), 0⟩) 1
  have hT : ∀ x : N.Flow, T x = x ⟨(), 0⟩ * x ⟨(), 0⟩ + x ⟨(), 1⟩ := by
    intro x
    show ∑ ip, τ x ip * x ip = _
    rw [hsum, hτ0 x, hτ1 x]; ring
  refine ⟨fun y hy => ?_, fun θ hθ x hx => ?_, ?_⟩
  · obtain ⟨_, _, hs⟩ := (hfeas y).1 hy
    rw [hT]
    have : y ⟨(), 1⟩ = 1 - y ⟨(), 0⟩ := by linarith
    rw [this]
    nlinarith [sq_nonneg (y ⟨(), 0⟩ - 1 / 2)]
  · obtain ⟨h0, h1, hs⟩ := (hfeas x).1 hx.1
    have hx1 : x ⟨(), 1⟩ = 0 := by
      rcases h1.lt_or_eq with hp | hp
      · exfalso
        have := hx.2 () 1 0 hp
        change τ x ⟨(), 1⟩ + (if (1 : Fin 2) = 0 then 0 else θ) ≤
          τ x ⟨(), 0⟩ + (if (0 : Fin 2) = 0 then 0 else θ) at this
        rw [hτ0, hτ1, v0, v1] at this
        linarith
      · exact hp.symm
    have hx0 : x ⟨(), 0⟩ = 1 := by linarith
    refine ⟨hx0, ?_⟩
    rw [hT, hx0, hx1]; ring
  · let xs : N.Flow := fun _ => 1 / 2
    have hxs : xs ∈ N.feasible := (hfeas xs).2 ⟨by norm_num, by norm_num, by norm_num⟩
    refine ⟨xs, ⟨hxs, fun i p q _ => ?_⟩, ?_⟩
    · have hi : i = () := rfl
      subst hi
      have hc : ∀ r : Fin 2, τ xs ⟨(), r⟩ + (if (r : Fin 2) = 0 then (1 : ℝ) / 2 else 0) = 1 := by
        intro r
        fin_cases r
        · show τ xs ⟨(), 0⟩ + (if (0 : Fin 2) = 0 then (1 : ℝ) / 2 else 0) = 1
          rw [hτ0, v0]; norm_num [xs]
        · show τ xs ⟨(), 1⟩ + (if (1 : Fin 2) = 0 then (1 : ℝ) / 2 else 0) = 1
          rw [hτ1, v1]; ring
      change τ xs ⟨(), p⟩ + (if (p : Fin 2) = 0 then (1 : ℝ) / 2 else 0) ≤
        τ xs ⟨(), q⟩ + (if (q : Fin 2) = 0 then (1 : ℝ) / 2 else 0)
      rw [hc p, hc q]
    · rw [hT]; norm_num [xs]
