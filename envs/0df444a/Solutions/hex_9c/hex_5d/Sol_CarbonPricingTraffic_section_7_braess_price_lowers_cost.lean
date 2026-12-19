-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_braess_price_lowers_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:30:44.040078+00:00
-- url     : https://prove2.me/submissions/89b96c52-b4fe-4793-b1c7-52d2ff9c3255

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip =>
      if (ip.2 : Fin 3) = 0 then x ⟨(), 0⟩ + x ⟨(), 2⟩ + 1
      else if (ip.2 : Fin 3) = 1 then 1 + (x ⟨(), 1⟩ + x ⟨(), 2⟩)
      else (x ⟨(), 0⟩ + x ⟨(), 2⟩) + (x ⟨(), 1⟩ + x ⟨(), 2⟩)
    let g : N.Path → ℝ := fun ip => if (ip.2 : Fin 3) = 2 then 1 else 0
    (∀ x ∈ N.WE1 τ g 0, x ⟨(), 0⟩ = 0 ∧ x ⟨(), 1⟩ = 0 ∧ x ⟨(), 2⟩ = 1 ∧
      ∀ p : Fin 3, 0 < x ⟨(), p⟩ → τ x ⟨(), p⟩ + 0 * g ⟨(), p⟩ = 2) ∧
    (N.WE1 τ g 0).Nonempty ∧
    (∀ x ∈ N.WE1 τ g (1 / 2), x ⟨(), 0⟩ = 1 / 2 ∧ x ⟨(), 1⟩ = 1 / 2 ∧ x ⟨(), 2⟩ = 0 ∧
      ∀ p : Fin 3, τ x ⟨(), p⟩ + 1 / 2 * g ⟨(), p⟩ = 3 / 2) ∧
    (N.WE1 τ g (1 / 2)).Nonempty := by
  intro N τ g
  have f10 : ¬((1 : Fin 3) = 0) := by decide
  have f20 : ¬((2 : Fin 3) = 0) := by decide
  have f21 : ¬((2 : Fin 3) = 1) := by decide
  have f02 : ¬((0 : Fin 3) = 2) := by decide
  have f12 : ¬((1 : Fin 3) = 2) := by decide
  have hτ : ∀ x : N.Flow, τ x ⟨(), 0⟩ = x ⟨(), 0⟩ + x ⟨(), 2⟩ + 1 ∧
      τ x ⟨(), 1⟩ = 1 + (x ⟨(), 1⟩ + x ⟨(), 2⟩) ∧
      τ x ⟨(), 2⟩ = (x ⟨(), 0⟩ + x ⟨(), 2⟩) + (x ⟨(), 1⟩ + x ⟨(), 2⟩) := by
    intro x
    refine ⟨?_, ?_, ?_⟩
    · show (if (0 : Fin 3) = 0 then _ else _) = _; rw [if_pos rfl]
    · show (if (1 : Fin 3) = 0 then _ else if (1 : Fin 3) = 1 then _ else _) = _
      rw [if_neg f10, if_pos rfl]
    · show (if (2 : Fin 3) = 0 then _ else if (2 : Fin 3) = 1 then _ else _) = _
      rw [if_neg f20, if_neg f21]
  have hg : g ⟨(), 0⟩ = 0 ∧ g ⟨(), 1⟩ = 0 ∧ g ⟨(), 2⟩ = 1 := by
    refine ⟨?_, ?_, ?_⟩
    · show (if (0 : Fin 3) = 2 then (1:ℝ) else 0) = 0; rw [if_neg f02]
    · show (if (1 : Fin 3) = 2 then (1:ℝ) else 0) = 0; rw [if_neg f12]
    · show (if (2 : Fin 3) = 2 then (1:ℝ) else 0) = 1; rw [if_pos rfl]
  have hc : ∀ (l : ℝ) (x : N.Flow) (p : Fin 3),
      Inst.pricedCost τ (N.single g) (fun _ => l) x ⟨(), p⟩ = τ x ⟨(), p⟩ + l * g ⟨(), p⟩ := by
    intro l x p
    simp [Inst.pricedCost, Inst.single]
  have hdem : ∀ x : N.Flow, x ∈ N.feasible → x ⟨(), 0⟩ + x ⟨(), 1⟩ + x ⟨(), 2⟩ = 1 := by
    intro x hx
    have := hx.2 ()
    rw [Fin.sum_univ_three] at this
    exact this
  have hfeas : ∀ x : N.Flow, 0 ≤ x ⟨(), 0⟩ → 0 ≤ x ⟨(), 1⟩ → 0 ≤ x ⟨(), 2⟩ →
      x ⟨(), 0⟩ + x ⟨(), 1⟩ + x ⟨(), 2⟩ = 1 → x ∈ N.feasible := by
    intro x h0 h1 h2 hs
    refine ⟨fun ip => ?_, fun i => ?_⟩
    · obtain ⟨u, p⟩ := ip
      have hu : u = () := rfl
      subst hu
      fin_cases p
      · exact h0
      · exact h1
      · exact h2
    · show ∑ p : Fin 3, x ⟨i, p⟩ = 1
      rw [Fin.sum_univ_three]; exact hs
  obtain ⟨g0, g1, g2⟩ := hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have hs := hdem x hx.1
    have n0 := hx.1.1 ⟨(), 0⟩; have n1 := hx.1.1 ⟨(), 1⟩; have n2 := hx.1.1 ⟨(), 2⟩
    obtain ⟨t0, t1, t2⟩ := hτ x
    have x0 : x ⟨(), 0⟩ = 0 := by
      by_contra hne
      have := hx.2 () 0 2 (lt_of_le_of_ne n0 (Ne.symm hne))
      rw [hc, hc, t0, t2, g0, g2] at this
      have : x ⟨(), 0⟩ ≤ 0 := by linarith
      exact hne (le_antisymm this n0)
    have x1 : x ⟨(), 1⟩ = 0 := by
      by_contra hne
      have := hx.2 () 1 2 (lt_of_le_of_ne n1 (Ne.symm hne))
      rw [hc, hc, t1, t2, g1, g2] at this
      have : x ⟨(), 1⟩ ≤ 0 := by linarith
      exact hne (le_antisymm this n1)
    have x2 : x ⟨(), 2⟩ = 1 := by linarith
    refine ⟨x0, x1, x2, fun p hp => ?_⟩
    fin_cases p
    · simp only [Fin.zero_eta] at hp; rw [x0] at hp; exact absurd hp (lt_irrefl 0)
    · simp only [Fin.mk_one] at hp; rw [x1] at hp; exact absurd hp (lt_irrefl 0)
    · show τ x ⟨(), 2⟩ + 0 * g ⟨(), 2⟩ = 2
      rw [t2, x0, x1, x2]; ring
  · let x : N.Flow := fun ip => if (ip.2 : Fin 3) = 2 then 1 else 0
    have e0 : x ⟨(), 0⟩ = 0 := by show (if (0 : Fin 3) = 2 then (1:ℝ) else 0) = 0; rw [if_neg f02]
    have e1 : x ⟨(), 1⟩ = 0 := by show (if (1 : Fin 3) = 2 then (1:ℝ) else 0) = 0; rw [if_neg f12]
    have e2 : x ⟨(), 2⟩ = 1 := by show (if (2 : Fin 3) = 2 then (1:ℝ) else 0) = 1; rw [if_pos rfl]
    refine ⟨x, hfeas x (by rw [e0]) (by rw [e1]) (by rw [e2]; norm_num) (by rw [e0, e1, e2]; norm_num),
      fun i p q hp => ?_⟩
    obtain ⟨t0, t1, t2⟩ := hτ x
    have hp2 : p = 2 := by
      fin_cases p
      · simp only [Fin.zero_eta] at hp; change 0 < x ⟨(), 0⟩ at hp; rw [e0] at hp
        exact absurd hp (lt_irrefl 0)
      · simp only [Fin.mk_one] at hp; change 0 < x ⟨(), 1⟩ at hp; rw [e1] at hp
        exact absurd hp (lt_irrefl 0)
      · rfl
    subst hp2
    change Inst.pricedCost τ (N.single g) (fun _ => 0) x ⟨(), 2⟩ ≤
      Inst.pricedCost τ (N.single g) (fun _ => 0) x ⟨(), q⟩
    rw [hc, hc]
    fin_cases q
    · show τ x ⟨(), 2⟩ + 0 * g ⟨(), 2⟩ ≤ τ x ⟨(), 0⟩ + 0 * g ⟨(), 0⟩
      rw [t2, t0, e0, e1, e2]; norm_num
    · show τ x ⟨(), 2⟩ + 0 * g ⟨(), 2⟩ ≤ τ x ⟨(), 1⟩ + 0 * g ⟨(), 1⟩
      rw [t2, t1, e0, e1, e2]; norm_num
    · exact le_rfl
  · intro x hx
    have hs := hdem x hx.1
    have n0 := hx.1.1 ⟨(), 0⟩; have n1 := hx.1.1 ⟨(), 1⟩; have n2 := hx.1.1 ⟨(), 2⟩
    obtain ⟨t0, t1, t2⟩ := hτ x
    have x2 : x ⟨(), 2⟩ = 0 := by
      by_contra hne
      have hp := lt_of_le_of_ne n2 (Ne.symm hne)
      have a := hx.2 () 2 0 hp
      have b := hx.2 () 2 1 hp
      rw [hc, hc, t2, t0, g2, g0] at a
      rw [hc, hc, t2, t1, g2, g1] at b
      linarith
    have x0 : x ⟨(), 0⟩ = 1 / 2 := by
      rcases lt_or_eq_of_le n0 with h0 | h0
      · rcases lt_or_eq_of_le n1 with h1 | h1
        · have a := hx.2 () 0 1 h0
          have b := hx.2 () 1 0 h1
          rw [hc, hc, t0, t1, g0, g1] at a
          rw [hc, hc, t0, t1, g0, g1] at b
          linarith
        · have a := hx.2 () 0 1 h0
          rw [hc, hc, t0, t1, g0, g1] at a
          linarith
      · have hp : 0 < x ⟨(), 1⟩ := by linarith
        have b := hx.2 () 1 0 hp
        rw [hc, hc, t0, t1, g0, g1] at b
        linarith
    have x1 : x ⟨(), 1⟩ = 1 / 2 := by linarith
    refine ⟨x0, x1, x2, fun p => ?_⟩
    fin_cases p
    · show τ x ⟨(), 0⟩ + 1 / 2 * g ⟨(), 0⟩ = 3 / 2
      rw [t0, g0, x0, x2]; ring
    · show τ x ⟨(), 1⟩ + 1 / 2 * g ⟨(), 1⟩ = 3 / 2
      rw [t1, g1, x1, x2]; ring
    · show τ x ⟨(), 2⟩ + 1 / 2 * g ⟨(), 2⟩ = 3 / 2
      rw [t2, g2, x0, x1, x2]; ring
  · let x : N.Flow := fun ip => if (ip.2 : Fin 3) = 2 then 0 else 1 / 2
    have e0 : x ⟨(), 0⟩ = 1 / 2 := by
      show (if (0 : Fin 3) = 2 then (0:ℝ) else 1 / 2) = 1 / 2; rw [if_neg f02]
    have e1 : x ⟨(), 1⟩ = 1 / 2 := by
      show (if (1 : Fin 3) = 2 then (0:ℝ) else 1 / 2) = 1 / 2; rw [if_neg f12]
    have e2 : x ⟨(), 2⟩ = 0 := by
      show (if (2 : Fin 3) = 2 then (0:ℝ) else 1 / 2) = 0; rw [if_pos rfl]
    refine ⟨x, hfeas x (by rw [e0]; norm_num) (by rw [e1]; norm_num) (by rw [e2])
      (by rw [e0, e1, e2]; norm_num), fun i p q _ => ?_⟩
    obtain ⟨t0, t1, t2⟩ := hτ x
    change Inst.pricedCost τ (N.single g) (fun _ => 1 / 2) x ⟨(), p⟩ ≤
      Inst.pricedCost τ (N.single g) (fun _ => 1 / 2) x ⟨(), q⟩
    rw [hc, hc]
    have hall : ∀ r : Fin 3, τ x ⟨(), r⟩ + 1 / 2 * g ⟨(), r⟩ = 3 / 2 := by
      intro r
      fin_cases r
      · show τ x ⟨(), 0⟩ + 1 / 2 * g ⟨(), 0⟩ = 3 / 2
        rw [t0, g0, e0, e2]; ring
      · show τ x ⟨(), 1⟩ + 1 / 2 * g ⟨(), 1⟩ = 3 / 2
        rw [t1, g1, e1, e2]; ring
      · show τ x ⟨(), 2⟩ + 1 / 2 * g ⟨(), 2⟩ = 3 / 2
        rw [t2, g2, e0, e1, e2]; ring
    rw [hall p, hall q]
