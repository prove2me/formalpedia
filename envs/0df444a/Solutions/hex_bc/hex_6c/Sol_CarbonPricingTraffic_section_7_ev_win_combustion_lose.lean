-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_ev_win_combustion_lose
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:32:39.699624+00:00
-- url     : https://prove2.me/submissions/88717cf1-b293-4a17-9a78-779bc307518f

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Fin 2, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip =>
      if (ip.2 : Fin 2) = 0 then x ⟨0, 0⟩ + x ⟨1, 0⟩ else x ⟨0, 1⟩ + x ⟨1, 1⟩ + 1 / 2
    let g : N.Path → ℝ := fun ip => if (ip.1 : Fin 2) = 0 ∧ (ip.2 : Fin 2) = 0 then 1 else 0
    (∀ x ∈ N.WE1 τ g 0, x ⟨0, 0⟩ + x ⟨1, 0⟩ = 5 / 4 ∧ x ⟨0, 1⟩ + x ⟨1, 1⟩ = 3 / 4 ∧
      ∀ ip : N.Path, 0 < x ip → τ x ip + 0 * g ip = 5 / 4) ∧
    ∀ l : ℝ, 1 / 2 ≤ l →
      (∀ x ∈ N.WE1 τ g l, x ⟨0, 1⟩ = 1 ∧ x ⟨1, 0⟩ = 1 ∧
        τ x ⟨0, 1⟩ + l * g ⟨0, 1⟩ = 3 / 2 ∧ τ x ⟨1, 0⟩ + l * g ⟨1, 0⟩ = 1 ∧ N.G1 g x = 0) ∧
      (N.WE1 τ g l).Nonempty := by
  intro N τ g
  have f10 : ¬((1 : Fin 2) = 0) := by decide
  have hsumP : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨0, 0⟩ + f ⟨0, 1⟩ + f ⟨1, 0⟩ + f ⟨1, 1⟩ := by
    intro f
    rw [Fintype.sum_sigma]
    show ∑ i : Fin 2, ∑ p : Fin 2, f ⟨i, p⟩ = _
    simp only [Fin.sum_univ_two]; ring
  have hc : ∀ (l : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single g) (fun _ => l) x ip = τ x ip + l * g ip := by
    intro l x ip
    simp [Inst.pricedCost, Inst.single]
  have hτA : ∀ (x : N.Flow) (i : Fin 2), τ x ⟨i, 0⟩ = x ⟨0, 0⟩ + x ⟨1, 0⟩ := by
    intro x i; simp [τ]
  have hτB : ∀ (x : N.Flow) (i : Fin 2), τ x ⟨i, 1⟩ = x ⟨0, 1⟩ + x ⟨1, 1⟩ + 1 / 2 := by
    intro x i; simp [τ, f10]
  have hg00 : g ⟨0, 0⟩ = 1 := by simp [g]
  have hg01 : g ⟨0, 1⟩ = 0 := by simp [g, f10]
  have hg10 : g ⟨1, 0⟩ = 0 := by simp [g, f10]
  have hg11 : g ⟨1, 1⟩ = 0 := by simp [g, f10]
  have hdem : ∀ x : N.Flow, x ∈ N.feasible → x ⟨0, 0⟩ + x ⟨0, 1⟩ = 1 ∧ x ⟨1, 0⟩ + x ⟨1, 1⟩ = 1 := by
    intro x hx
    have h1 : ∑ p : Fin 2, x ⟨0, p⟩ = 1 := hx.2 0
    have h2 : ∑ p : Fin 2, x ⟨1, p⟩ = 1 := hx.2 1
    rw [Fin.sum_univ_two] at h1 h2
    exact ⟨h1, h2⟩
  have hfeas : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → x ⟨0, 0⟩ + x ⟨0, 1⟩ = 1 →
      x ⟨1, 0⟩ + x ⟨1, 1⟩ = 1 → x ∈ N.feasible := by
    intro x h0 h1 h2
    refine ⟨h0, fun i => ?_⟩
    show ∑ p : Fin 2, x ⟨i, p⟩ = 1
    rw [Fin.sum_univ_two]
    fin_cases i
    · exact h1
    · exact h2
  -- the four comparison inequalities
  have cmp : ∀ (l : ℝ) (x : N.Flow), x ∈ N.WE1 τ g l → ∀ (i p q : Fin 2), 0 < x ⟨i, p⟩ →
      τ x ⟨i, p⟩ + l * g ⟨i, p⟩ ≤ τ x ⟨i, q⟩ + l * g ⟨i, q⟩ := by
    intro l x hx i p q hp
    have := hx.2 i p q hp
    rw [hc, hc] at this
    exact this
  refine ⟨?_, fun l hl => ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨d0, d1⟩ := hdem x hx.1
    have n := hx.1.1
    have n00 := n ⟨0, 0⟩; have n01 := n ⟨0, 1⟩; have n10 := n ⟨1, 0⟩; have n11 := n ⟨1, 1⟩
    -- loads balance: ℓ_A = ℓ_B + 1/2
    have hbal : x ⟨0, 0⟩ + x ⟨1, 0⟩ = x ⟨0, 1⟩ + x ⟨1, 1⟩ + 1 / 2 := by
      rcases lt_trichotomy (x ⟨0, 0⟩ + x ⟨1, 0⟩) (x ⟨0, 1⟩ + x ⟨1, 1⟩ + 1 / 2) with h | h | h
      · -- B unused
        exfalso
        have b0 : x ⟨0, 1⟩ = 0 := by
          by_contra hne
          have := cmp 0 x hx 0 1 0 (lt_of_le_of_ne n01 (Ne.symm hne))
          rw [hτA, hτB] at this; linarith
        have b1 : x ⟨1, 1⟩ = 0 := by
          by_contra hne
          have := cmp 0 x hx 1 1 0 (lt_of_le_of_ne n11 (Ne.symm hne))
          rw [hτA, hτB] at this; linarith
        rw [b0, b1] at h; linarith
      · exact h
      · exfalso
        have a0 : x ⟨0, 0⟩ = 0 := by
          by_contra hne
          have := cmp 0 x hx 0 0 1 (lt_of_le_of_ne n00 (Ne.symm hne))
          rw [hτA, hτB] at this; linarith
        have a1 : x ⟨1, 0⟩ = 0 := by
          by_contra hne
          have := cmp 0 x hx 1 0 1 (lt_of_le_of_ne n10 (Ne.symm hne))
          rw [hτA, hτB] at this; linarith
        rw [a0, a1] at h; linarith
    have eA : x ⟨0, 0⟩ + x ⟨1, 0⟩ = 5 / 4 := by linarith
    have eB : x ⟨0, 1⟩ + x ⟨1, 1⟩ = 3 / 4 := by linarith
    refine ⟨eA, eB, fun ip _ => ?_⟩
    obtain ⟨i, p⟩ := ip
    fin_cases p
    · show τ x ⟨i, 0⟩ + 0 * g ⟨i, 0⟩ = 5 / 4
      rw [hτA, eA]; ring
    · show τ x ⟨i, 1⟩ + 0 * g ⟨i, 1⟩ = 5 / 4
      rw [hτB, eB]; norm_num
  · intro x hx
    obtain ⟨d0, d1⟩ := hdem x hx.1
    have n := hx.1.1
    have n00 := n ⟨0, 0⟩; have n01 := n ⟨0, 1⟩; have n10 := n ⟨1, 0⟩; have n11 := n ⟨1, 1⟩
    have x00 : x ⟨0, 0⟩ = 0 := by
      by_contra hne
      have hp := lt_of_le_of_ne n00 (Ne.symm hne)
      have a := cmp l x hx 0 0 1 hp
      rw [hτA, hτB, hg00, hg01] at a
      have x11 : x ⟨1, 1⟩ = 0 := by
        by_contra hne'
        have b := cmp l x hx 1 1 0 (lt_of_le_of_ne n11 (Ne.symm hne'))
        rw [hτA, hτB, hg10, hg11] at b
        linarith
      rw [x11] at a
      linarith
    have x01 : x ⟨0, 1⟩ = 1 := by linarith
    have x11 : x ⟨1, 1⟩ = 0 := by
      by_contra hne
      have b := cmp l x hx 1 1 0 (lt_of_le_of_ne n11 (Ne.symm hne))
      rw [hτA, hτB, hg10, hg11] at b
      linarith
    have x10 : x ⟨1, 0⟩ = 1 := by linarith
    refine ⟨x01, x10, ?_, ?_, ?_⟩
    · rw [hτB, hg01, x01, x11]; ring
    · rw [hτA, hg10, x00, x10]; ring
    · unfold Inst.G1; rw [hsumP, hg00, hg01, hg10, hg11, x00]; ring
  · let x : N.Flow := fun ip => if (ip.1 : Fin 2) = 0 then (if (ip.2 : Fin 2) = 0 then 0 else 1)
      else (if (ip.2 : Fin 2) = 0 then 1 else 0)
    have hx : x ∈ N.feasible := hfeas x
      (by rintro ⟨i, p⟩; fin_cases i <;> fin_cases p <;> norm_num [x]) (by norm_num [x])
      (by norm_num [x, f10])
    refine ⟨x, hx, fun i p q hp => ?_⟩
    rw [hc, hc]
    revert hp
    fin_cases i <;> fin_cases p <;> fin_cases q <;> norm_num [x, τ, g, f10] <;> linarith
