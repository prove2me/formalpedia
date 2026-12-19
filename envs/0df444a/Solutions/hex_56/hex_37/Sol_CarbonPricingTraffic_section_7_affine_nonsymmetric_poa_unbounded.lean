-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_nonsymmetric_poa_unbounded
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:40:16.184008+00:00
-- url     : https://prove2.me/submissions/de7430c1-991f-40f9-8afc-a9a41d91e914

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (s : ℝ) (hs : 0 ≤ s) :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let A : N.Path → N.Path → ℝ := fun p q => if p.2 = q.2 then 1 else if p.2 = 0 then -s else s
    let b : N.Path → ℝ := fun p => if p.2 = 0 then s else 0
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let x : N.Flow := fun _ => 1 / 2
    let y : N.Flow := fun p => if p.2 = 0 then 0 else 1
    (∀ z : N.Flow, ∑ p, z p * ∑ q, A p q * z q = ∑ p, z p ^ 2) ∧
    (∀ z ∈ N.feasible, ∀ p, 0 ≤ τ z p) ∧
    x ∈ N.WE1 τ (fun _ => 0) 0 ∧ ∑ p, τ x p * x p = (1 + s) / 2 ∧
    y ∈ N.feasible ∧ ∑ p, τ y p * y p = 1 := by
  intro N A b τ x y
  have hsum : ∀ f : N.Path → ℝ, ∑ p, f p = f ⟨(), 0⟩ + f ⟨(), 1⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique, Fin.sum_univ_two]
  have hsumP : ∀ f : Fin 2 → ℝ, ∑ p : N.P (), f p = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have A00 : A ⟨(), 0⟩ ⟨(), 0⟩ = 1 := by simp [A]
  have A01 : A ⟨(), 0⟩ ⟨(), 1⟩ = -s := by simp [A]
  have A10 : A ⟨(), 1⟩ ⟨(), 0⟩ = s := by simp [A]
  have A11 : A ⟨(), 1⟩ ⟨(), 1⟩ = 1 := by simp [A]
  have b0 : b ⟨(), 0⟩ = s := by simp [b]
  have b1 : b ⟨(), 1⟩ = 0 := by simp [b]
  have hτ0 : ∀ z : N.Flow, τ z ⟨(), 0⟩ = z ⟨(), 0⟩ - s * z ⟨(), 1⟩ + s := by
    intro z; simp only [τ, hsum, A00, A01, b0]; ring
  have hτ1 : ∀ z : N.Flow, τ z ⟨(), 1⟩ = s * z ⟨(), 0⟩ + z ⟨(), 1⟩ := by
    intro z; simp only [τ, hsum, A10, A11, b1]; ring
  have hall : ∀ p : N.Path, p = ⟨(), 0⟩ ∨ p = ⟨(), 1⟩ := by
    rintro ⟨⟨⟩, q⟩; fin_cases q <;> simp
  refine ⟨fun z => ?_, fun z hz p => ?_, ⟨⟨fun p => ?_, fun i => ?_⟩, fun i p q _ => ?_⟩, ?_,
    ⟨fun p => ?_, fun i => ?_⟩, ?_⟩
  · simp only [hsum, A00, A01, A10, A11]; ring
  · have hd := hz.2 ()
    rw [hsumP] at hd
    have h0 := hz.1 ⟨(), 0⟩
    have h1 := hz.1 ⟨(), 1⟩
    change z ⟨(), 0⟩ + z ⟨(), 1⟩ = 1 at hd
    rcases hall p with rfl | rfl
    · rw [hτ0]; nlinarith
    · rw [hτ1]; nlinarith
  · show (0 : ℝ) ≤ 1 / 2; norm_num
  · show ∑ p : N.P i, x ⟨i, p⟩ = 1
    rw [hsumP]; show (1 : ℝ) / 2 + 1 / 2 = 1; norm_num
  · have hc : ∀ r : N.P i, Inst.pricedCost τ (N.single (fun _ => 0)) (fun _ => 0) x ⟨i, r⟩ =
        1 / 2 + s / 2 := by
      intro r
      simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton,
        mul_zero, add_zero]
      cases i
      fin_cases r
      · show τ x ⟨(), 0⟩ = _; rw [hτ0]; simp only [x]; ring
      · show τ x ⟨(), 1⟩ = _; rw [hτ1]; simp only [x]; ring
    rw [hc, hc]
  · simp only [hsum, hτ0, hτ1, x]; ring
  · rcases hall p with rfl | rfl <;> simp [y]
  · show ∑ p : N.P i, y ⟨i, p⟩ = 1
    rw [hsumP]; simp [y]
  · simp only [hsum, hτ0, hτ1]; simp [y]
