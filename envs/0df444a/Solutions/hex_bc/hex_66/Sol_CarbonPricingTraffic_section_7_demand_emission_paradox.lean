-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_demand_emission_paradox
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:24:10.509785+00:00
-- url     : https://prove2.me/submissions/97e8e511-aa71-4b19-b30d-7476d656757f

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N₁ : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 1 / 2, d_pos := fun _ => by norm_num }
    let N₂ : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 1, d_pos := fun _ => by norm_num }
    let τ : N₁.Flow → N₁.Flow := fun x ip =>
      if ip.2 = 0 then (x ⟨(), 0⟩ + x ⟨(), 2⟩) + 1
      else if ip.2 = 1 then 1 + (x ⟨(), 1⟩ + x ⟨(), 2⟩)
      else (x ⟨(), 0⟩ + x ⟨(), 2⟩) + (x ⟨(), 1⟩ + x ⟨(), 2⟩)
    let g0 : N₁.Path → ℝ := fun ip => if ip.2 = 2 then 3 else 1
    (N₁.WE1 τ g0 (1 / 4)).Nonempty ∧ (∀ x ∈ N₁.WE1 τ g0 (1 / 4), N₁.G1 g0 x = 3 / 2) ∧
    (N₂.WE1 τ g0 (1 / 4)).Nonempty ∧ (∀ y ∈ N₂.WE1 τ g0 (1 / 4), N₂.G1 g0 y = 1) := by
  intro N₁ N₂ τ g0
  have hall : ∀ ip : N₁.Path, ip = ⟨(), 0⟩ ∨ ip = ⟨(), 1⟩ ∨ ip = ⟨(), 2⟩ := by
    rintro ⟨u, p⟩
    have hu : u = () := rfl
    subst hu
    fin_cases p
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  have hc : ∀ (x : N₁.Flow) (ip : N₁.Path),
      Inst.pricedCost τ (N₁.single g0) (fun _ => 1 / 4) x ip = τ x ip + 1 / 4 * g0 ip := by
    intro x ip
    simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
  have c0 : ∀ x : N₁.Flow, Inst.pricedCost τ (N₁.single g0) (fun _ => 1 / 4) x ⟨(), 0⟩ =
      x ⟨(), 0⟩ + x ⟨(), 2⟩ + 5 / 4 := by
    intro x; rw [hc]
    show (if (0 : Fin 3) = 0 then (x ⟨(), 0⟩ + x ⟨(), 2⟩) + 1 else _) +
      1 / 4 * (if (0 : Fin 3) = 2 then (3 : ℝ) else 1) = _
    simp; ring
  have c1 : ∀ x : N₁.Flow, Inst.pricedCost τ (N₁.single g0) (fun _ => 1 / 4) x ⟨(), 1⟩ =
      x ⟨(), 1⟩ + x ⟨(), 2⟩ + 5 / 4 := by
    intro x; rw [hc]
    show (if (1 : Fin 3) = 0 then (x ⟨(), 0⟩ + x ⟨(), 2⟩) + 1
      else if (1 : Fin 3) = 1 then 1 + (x ⟨(), 1⟩ + x ⟨(), 2⟩) else _) +
      1 / 4 * (if (1 : Fin 3) = 2 then (3 : ℝ) else 1) = _
    simp; ring
  have c2 : ∀ x : N₁.Flow, Inst.pricedCost τ (N₁.single g0) (fun _ => 1 / 4) x ⟨(), 2⟩ =
      x ⟨(), 0⟩ + x ⟨(), 1⟩ + 2 * x ⟨(), 2⟩ + 3 / 4 := by
    intro x; rw [hc]
    show (if (2 : Fin 3) = 0 then (x ⟨(), 0⟩ + x ⟨(), 2⟩) + 1
      else if (2 : Fin 3) = 1 then 1 + (x ⟨(), 1⟩ + x ⟨(), 2⟩)
      else (x ⟨(), 0⟩ + x ⟨(), 2⟩) + (x ⟨(), 1⟩ + x ⟨(), 2⟩)) +
      1 / 4 * (if (2 : Fin 3) = 2 then (3 : ℝ) else 1) = _
    simp; ring
  -- feasibility in terms of the three coordinates, for a demand `D`
  have hsum3 : ∀ x : N₁.Flow, ∑ p : Fin 3, x ⟨(), p⟩ = x ⟨(), 0⟩ + x ⟨(), 1⟩ + x ⟨(), 2⟩ :=
    fun x => Fin.sum_univ_three _
  -- the Wardrop property for given coordinates (shared by both demands)
  have wardrop_of : ∀ x : N₁.Flow,
      (0 < x ⟨(), 0⟩ → x ⟨(), 0⟩ + x ⟨(), 2⟩ + 5 / 4 ≤ x ⟨(), 1⟩ + x ⟨(), 2⟩ + 5 / 4 ∧
        x ⟨(), 0⟩ + x ⟨(), 2⟩ + 5 / 4 ≤ x ⟨(), 0⟩ + x ⟨(), 1⟩ + 2 * x ⟨(), 2⟩ + 3 / 4) →
      (0 < x ⟨(), 1⟩ → x ⟨(), 1⟩ + x ⟨(), 2⟩ + 5 / 4 ≤ x ⟨(), 0⟩ + x ⟨(), 2⟩ + 5 / 4 ∧
        x ⟨(), 1⟩ + x ⟨(), 2⟩ + 5 / 4 ≤ x ⟨(), 0⟩ + x ⟨(), 1⟩ + 2 * x ⟨(), 2⟩ + 3 / 4) →
      (0 < x ⟨(), 2⟩ → x ⟨(), 0⟩ + x ⟨(), 1⟩ + 2 * x ⟨(), 2⟩ + 3 / 4 ≤ x ⟨(), 0⟩ + x ⟨(), 2⟩ + 5 / 4 ∧
        x ⟨(), 0⟩ + x ⟨(), 1⟩ + 2 * x ⟨(), 2⟩ + 3 / 4 ≤ x ⟨(), 1⟩ + x ⟨(), 2⟩ + 5 / 4) →
      ∀ (i : Unit) (p q : Fin 3), 0 < x ⟨i, p⟩ →
        Inst.pricedCost τ (N₁.single g0) (fun _ => 1 / 4) x ⟨i, p⟩ ≤
          Inst.pricedCost τ (N₁.single g0) (fun _ => 1 / 4) x ⟨i, q⟩ := by
    intro x h0 h1 h2 i p q hp
    rcases hall ⟨i, p⟩ with h | h | h <;> rcases hall ⟨i, q⟩ with h' | h' | h' <;>
      rw [h, h'] <;> rw [h] at hp <;> simp only [c0, c1, c2] <;>
      first | exact le_rfl | exact (h0 hp).1 | exact (h0 hp).2 | exact (h1 hp).1 |
        exact (h1 hp).2 | exact (h2 hp).1 | exact (h2 hp).2
  -- extract the Wardrop inequalities from membership
  have ext : ∀ x : N₁.Flow, (∀ (i : Unit) (p q : Fin 3), 0 < x ⟨i, p⟩ →
        Inst.pricedCost τ (N₁.single g0) (fun _ => 1 / 4) x ⟨i, p⟩ ≤
          Inst.pricedCost τ (N₁.single g0) (fun _ => 1 / 4) x ⟨i, q⟩) →
      (0 < x ⟨(), 0⟩ → x ⟨(), 0⟩ + x ⟨(), 2⟩ + 5 / 4 ≤ x ⟨(), 0⟩ + x ⟨(), 1⟩ + 2 * x ⟨(), 2⟩ + 3 / 4) ∧
      (0 < x ⟨(), 1⟩ → x ⟨(), 1⟩ + x ⟨(), 2⟩ + 5 / 4 ≤ x ⟨(), 0⟩ + x ⟨(), 1⟩ + 2 * x ⟨(), 2⟩ + 3 / 4) ∧
      (0 < x ⟨(), 2⟩ → x ⟨(), 0⟩ + x ⟨(), 1⟩ + 2 * x ⟨(), 2⟩ + 3 / 4 ≤ x ⟨(), 0⟩ + x ⟨(), 2⟩ + 5 / 4 ∧
        x ⟨(), 0⟩ + x ⟨(), 1⟩ + 2 * x ⟨(), 2⟩ + 3 / 4 ≤ x ⟨(), 1⟩ + x ⟨(), 2⟩ + 5 / 4) := by
    intro x hw
    refine ⟨fun h => ?_, fun h => ?_, fun h => ⟨?_, ?_⟩⟩
    · have := hw () 0 2 h; rwa [c0, c2] at this
    · have := hw () 1 2 h; rwa [c1, c2] at this
    · have := hw () 2 0 h; rwa [c2, c0] at this
    · have := hw () 2 1 h; rwa [c2, c1] at this
  have g00 : g0 ⟨(), 0⟩ = 1 := by simp [g0] <;> decide
  have g01 : g0 ⟨(), 1⟩ = 1 := by simp [g0] <;> decide
  have g02 : g0 ⟨(), 2⟩ = 3 := by simp [g0]
  let x₁ : N₁.Flow := fun ip => if ip.2 = 2 then 1 / 2 else 0
  let y₂ : N₁.Flow := fun ip => if ip.2 = 2 then 0 else 1 / 2
  have a0 : x₁ ⟨(), 0⟩ = 0 := by simp [x₁] <;> decide
  have a1 : x₁ ⟨(), 1⟩ = 0 := by simp [x₁] <;> decide
  have a2 : x₁ ⟨(), 2⟩ = 1 / 2 := by simp [x₁] <;> decide
  have b0 : y₂ ⟨(), 0⟩ = 1 / 2 := by simp [y₂] <;> decide
  have b1 : y₂ ⟨(), 1⟩ = 1 / 2 := by simp [y₂] <;> decide
  have b2 : y₂ ⟨(), 2⟩ = 0 := by simp [y₂] <;> decide
  refine ⟨⟨x₁, ⟨⟨fun ip => ?_, fun i => ?_⟩, ?_⟩⟩, ?_, ⟨y₂, ⟨⟨fun ip => ?_, fun i => ?_⟩, ?_⟩⟩, ?_⟩
  · rcases hall ip with rfl | rfl | rfl <;> simp [a0, a1, a2]
  · show ∑ p : Fin 3, x₁ ⟨i, p⟩ = 1 / 2
    rw [hsum3, a0, a1, a2]; norm_num
  · refine wardrop_of x₁ (fun h => by rw [a0] at h; exact absurd h (lt_irrefl 0))
      (fun h => by rw [a1] at h; exact absurd h (lt_irrefl 0)) (fun _ => ?_)
    rw [a0, a1, a2]; norm_num
  · rintro x ⟨⟨hx0, hxd⟩, hw⟩
    have hs : x ⟨(), 0⟩ + x ⟨(), 1⟩ + x ⟨(), 2⟩ = 1 / 2 := by rw [← hsum3]; exact hxd ()
    obtain ⟨e0, e1, _⟩ := ext x hw
    have z0 : x ⟨(), 0⟩ = 0 := by
      rcases (hx0 ⟨(), 0⟩).lt_or_eq with h | h
      · have := e0 h; linarith [hx0 ⟨(), 1⟩, hx0 ⟨(), 2⟩]
      · exact h.symm
    have z1 : x ⟨(), 1⟩ = 0 := by
      rcases (hx0 ⟨(), 1⟩).lt_or_eq with h | h
      · have := e1 h; linarith [hx0 ⟨(), 0⟩, hx0 ⟨(), 2⟩]
      · exact h.symm
    have z2 : x ⟨(), 2⟩ = 1 / 2 := by linarith
    show ∑ ip, g0 ip * x ip = 3 / 2
    rw [Fintype.sum_sigma, Fintype.sum_unique]
    show ∑ p : Fin 3, g0 ⟨(), p⟩ * x ⟨(), p⟩ = 3 / 2
    rw [Fin.sum_univ_three, z0, z1, z2, g00, g01, g02]; norm_num
  · rcases hall ip with rfl | rfl | rfl <;> simp [b0, b1, b2]
  · show ∑ p : Fin 3, y₂ ⟨i, p⟩ = 1
    rw [hsum3, b0, b1, b2]; norm_num
  · refine wardrop_of y₂ (fun _ => ?_) (fun _ => ?_)
      (fun h => by rw [b2] at h; exact absurd h (lt_irrefl 0))
    · rw [b0, b1, b2]; norm_num
    · rw [b0, b1, b2]; norm_num
  · rintro y ⟨⟨hy0, hyd⟩, hw⟩
    have hs : y ⟨(), 0⟩ + y ⟨(), 1⟩ + y ⟨(), 2⟩ = 1 := by rw [← hsum3]; exact hyd ()
    obtain ⟨_, _, e2⟩ := ext y hw
    have z2 : y ⟨(), 2⟩ = 0 := by
      rcases (hy0 ⟨(), 2⟩).lt_or_eq with h | h
      · obtain ⟨u, v⟩ := e2 h
        linarith
      · exact h.symm
    show ∑ ip, g0 ip * y ip = 1
    rw [Fintype.sum_sigma, Fintype.sum_unique]
    show ∑ p : Fin 3, g0 ⟨(), p⟩ * y ⟨(), p⟩ = 1
    rw [Fin.sum_univ_three, z2, g00, g01, g02]
    linarith
