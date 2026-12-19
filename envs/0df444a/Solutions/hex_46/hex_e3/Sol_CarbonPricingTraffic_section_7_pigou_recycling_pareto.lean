-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_pigou_recycling_pareto
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:18:19.787494+00:00
-- url     : https://prove2.me/submissions/fcf54004-6e4f-4ba7-8c67-8b0c8a759f16

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then x ⟨(), 0⟩ else 1
    let g : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let T : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      (N.WE1 τ g lam).Nonempty ∧
      ∀ x ∈ N.WE1 τ g lam, x ⟨(), 0⟩ = 1 - lam ∧ x ⟨(), 1⟩ = lam ∧
        (∀ p : Fin 2, 1 ≤ τ x ⟨(), p⟩ + lam * g ⟨(), p⟩) ∧
        (∀ p : Fin 2, 0 < x ⟨(), p⟩ → τ x ⟨(), p⟩ + lam * g ⟨(), p⟩ = 1) ∧
        N.G1 g x = 1 - lam ∧ 1 - lam * N.G1 g x = 1 - lam + lam ^ 2 ∧ T x = 1 - lam + lam ^ 2) ∧
    (∀ y ∈ N.feasible, 3 / 4 ≤ T y) := by
  intro N τ g T
  have f10 : ¬((1 : Fin 2) = 0) := by decide
  have hτ0 : ∀ x : N.Flow, τ x ⟨(), 0⟩ = x ⟨(), 0⟩ := fun x => by
    show (if (0 : Fin 2) = 0 then x ⟨(), 0⟩ else 1) = _; rw [if_pos rfl]
  have hτ1 : ∀ x : N.Flow, τ x ⟨(), 1⟩ = 1 := fun x => by
    show (if (1 : Fin 2) = 0 then x ⟨(), 0⟩ else 1) = _; rw [if_neg f10]
  have hg0 : g ⟨(), 0⟩ = 1 := by show (if (0 : Fin 2) = 0 then (1:ℝ) else 0) = 1; rw [if_pos rfl]
  have hg1 : g ⟨(), 1⟩ = 0 := by show (if (1 : Fin 2) = 0 then (1:ℝ) else 0) = 0; rw [if_neg f10]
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
      · obtain ⟨u, p⟩ := ip
        have hu : u = () := rfl
        subst hu
        fin_cases p
        · exact h0
        · exact h1
      · show ∑ p : Fin 2, x ⟨i, p⟩ = 1
        rw [Fin.sum_univ_two]; exact hs
  have hc : ∀ (l : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single g) (fun _ => l) x ip = τ x ip + l * g ip := by
    intro l x ip
    simp [Inst.pricedCost, Inst.single]
  have hT : ∀ x : N.Flow, T x = x ⟨(), 0⟩ ^ 2 + x ⟨(), 1⟩ := by
    intro x
    show ∑ ip, τ x ip * x ip = _
    rw [hsum, hτ0, hτ1]; ring
  have hG : ∀ x : N.Flow, N.G1 g x = x ⟨(), 0⟩ := by
    intro x
    simp only [Inst.G1]
    rw [hsum, hg0, hg1]; ring
  refine ⟨fun lam hl0 hl1 => ⟨?_, fun x hx => ?_⟩, fun y hy => ?_⟩
  · -- existence
    let x : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 1 - lam else lam
    have e0 : x ⟨(), 0⟩ = 1 - lam := by
      show (if (0 : Fin 2) = 0 then 1 - lam else lam) = _; rw [if_pos rfl]
    have e1 : x ⟨(), 1⟩ = lam := by
      show (if (1 : Fin 2) = 0 then 1 - lam else lam) = _; rw [if_neg f10]
    refine ⟨x, (hfeas x).2 ⟨by rw [e0]; linarith, by rw [e1]; exact hl0, by rw [e0, e1]; ring⟩,
      fun i p q _ => ?_⟩
    have hi : i = () := rfl
    subst hi
    rw [hc, hc]
    have c0 : τ x ⟨(), 0⟩ + lam * g ⟨(), 0⟩ = 1 := by rw [hτ0, e0, hg0]; ring
    have c1 : τ x ⟨(), 1⟩ + lam * g ⟨(), 1⟩ = 1 := by rw [hτ1, hg1]; ring
    fin_cases p <;> fin_cases q
    · exact le_rfl
    · show τ x ⟨(), 0⟩ + lam * g ⟨(), 0⟩ ≤ τ x ⟨(), 1⟩ + lam * g ⟨(), 1⟩
      rw [c0, c1]
    · show τ x ⟨(), 1⟩ + lam * g ⟨(), 1⟩ ≤ τ x ⟨(), 0⟩ + lam * g ⟨(), 0⟩
      rw [c0, c1]
    · exact le_rfl
  · obtain ⟨h0, h1, hs⟩ := (hfeas x).1 hx.1
    have c0 : τ x ⟨(), 0⟩ + lam * g ⟨(), 0⟩ = x ⟨(), 0⟩ + lam := by rw [hτ0, hg0]; ring
    have c1 : τ x ⟨(), 1⟩ + lam * g ⟨(), 1⟩ = 1 := by rw [hτ1, hg1]; ring
    have w : ∀ p q : Fin 2, 0 < x ⟨(), p⟩ →
        τ x ⟨(), p⟩ + lam * g ⟨(), p⟩ ≤ τ x ⟨(), q⟩ + lam * g ⟨(), q⟩ := by
      intro p q hp
      have := hx.2 () p q hp
      rwa [hc, hc] at this
    have xa : x ⟨(), 0⟩ = 1 - lam := by
      rcases lt_trichotomy (x ⟨(), 0⟩) (1 - lam) with hlt | heq | hgt
      · exfalso
        have hpos : 0 < x ⟨(), 1⟩ := by linarith
        have := w 1 0 hpos
        rw [c0, c1] at this
        linarith
      · exact heq
      · exfalso
        have hpos : 0 < x ⟨(), 0⟩ := by linarith
        have := w 0 1 hpos
        rw [c0, c1] at this
        linarith
    have xb : x ⟨(), 1⟩ = lam := by linarith
    have c0' : τ x ⟨(), 0⟩ + lam * g ⟨(), 0⟩ = 1 := by rw [c0, xa]; ring
    refine ⟨xa, xb, fun p => ?_, fun p _ => ?_, by rw [hG, xa], by rw [hG, xa]; ring,
      by rw [hT, xa, xb]; ring⟩
    · fin_cases p
      · show 1 ≤ τ x ⟨(), 0⟩ + lam * g ⟨(), 0⟩
        rw [c0']
      · show 1 ≤ τ x ⟨(), 1⟩ + lam * g ⟨(), 1⟩
        rw [c1]
    · fin_cases p
      · show τ x ⟨(), 0⟩ + lam * g ⟨(), 0⟩ = 1
        exact c0'
      · show τ x ⟨(), 1⟩ + lam * g ⟨(), 1⟩ = 1
        exact c1
  · obtain ⟨h0, h1, hs⟩ := (hfeas y).1 hy
    rw [hT]
    nlinarith [sq_nonneg (y ⟨(), 0⟩ - 1 / 2)]
