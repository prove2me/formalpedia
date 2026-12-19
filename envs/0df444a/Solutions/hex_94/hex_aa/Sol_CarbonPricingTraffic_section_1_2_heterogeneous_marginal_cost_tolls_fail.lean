-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_heterogeneous_marginal_cost_tolls_fail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:27:45.092902+00:00
-- url     : https://prove2.me/submissions/9813af89-71e3-4250-95b1-dae759731469

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Fin 2, P := fun _ => Fin 2, d := fun i => if i = 0 then 1 / 4 else 7 / 4, d_pos := fun i => by split_ifs <;> norm_num }
    let α : N.I → ℝ := fun i => if i = 0 then 1 else 2
    let load : N.Flow → Fin 2 → ℝ := fun x e =>
      ∑ ip ∈ Finset.univ.filter (fun ip : N.Path => (ip.2 : Fin 2) = e), x ip
    let t : Fin 2 → ℝ → ℝ := fun e z => if e = 0 then 1 else z
    let cost : (Fin 2 → ℝ) → N.Flow → N.Flow := fun θ x ip =>
      t ip.2 (load x ip.2) + α ip.1 * θ ip.2
    let T : N.Flow → ℝ := fun x => ∑ e, load x e * t e (load x e)
    (∀ x ∈ N.feasible, 7 / 4 ≤ T x) ∧
      (∀ x, N.IsWardrop (cost (fun e => if e = 0 then 0 else 1 / 2)) x →
        load x 0 = 7 / 4 ∧ load x 1 = 1 / 4 ∧ T x = 29 / 16) ∧
      ∃ u, N.IsWardrop (cost (fun e => if e = 0 then 0 else 1 / 4)) u ∧ T u = 7 / 4 := by
  intro N α load t cost T
  have f10 : ¬((1 : Fin 2) = 0) := by decide
  have hsumP : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨0, 0⟩ + f ⟨0, 1⟩ + f ⟨1, 0⟩ + f ⟨1, 1⟩ := by
    intro f
    rw [Fintype.sum_sigma]
    show ∑ i : Fin 2, ∑ p : Fin 2, f ⟨i, p⟩ = _
    simp only [Fin.sum_univ_two]; ring
  have hload : ∀ x : N.Flow, load x 0 = x ⟨0, 0⟩ + x ⟨1, 0⟩ ∧ load x 1 = x ⟨0, 1⟩ + x ⟨1, 1⟩ := by
    intro x
    simp only [load, Finset.sum_filter]
    rw [hsumP, hsumP]
    simp [f10]
  have hT : ∀ x : N.Flow, T x = load x 0 + load x 1 * load x 1 := by
    intro x
    show ∑ e, load x e * t e (load x e) = _
    rw [Fin.sum_univ_two]; simp [t, f10]
  have hdem : ∀ x ∈ N.feasible, x ⟨0, 0⟩ + x ⟨0, 1⟩ = 1 / 4 ∧ x ⟨1, 0⟩ + x ⟨1, 1⟩ = 7 / 4 := by
    intro x hx
    have h1 : ∑ p : Fin 2, x ⟨0, p⟩ = N.d 0 := hx.2 0
    have h2 : ∑ p : Fin 2, x ⟨1, p⟩ = N.d 1 := hx.2 1
    rw [Fin.sum_univ_two] at h1 h2
    have d0 : N.d 0 = 1 / 4 := by simp [N]
    have d1 : N.d 1 = 7 / 4 := by simp [N, f10]
    rw [d0] at h1; rw [d1] at h2
    exact ⟨h1, h2⟩
  have hfeas : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → x ⟨0, 0⟩ + x ⟨0, 1⟩ = 1 / 4 →
      x ⟨1, 0⟩ + x ⟨1, 1⟩ = 7 / 4 → x ∈ N.feasible := by
    intro x h0 h1 h2
    refine ⟨h0, fun i => ?_⟩
    show ∑ p : Fin 2, x ⟨i, p⟩ = N.d i
    rw [Fin.sum_univ_two]
    fin_cases i
    · simp [N]; linarith
    · simp [N, f10]; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨d0, d1⟩ := hdem x hx
    rw [hT, (hload x).1, (hload x).2]
    nlinarith [sq_nonneg (x ⟨0, 1⟩ + x ⟨1, 1⟩ - 1 / 2)]
  · intro x hW
    obtain ⟨d0, d1⟩ := hdem x hW.1
    have hnn := hW.1.1
    have l0 := (hload x).1
    have l1 := (hload x).2
    -- commodity 1 avoids edge 1
    have h11 : x ⟨1, 1⟩ = 0 := by
      by_contra hne
      have hp : 0 < x ⟨1, 1⟩ := lt_of_le_of_ne (hnn _) (Ne.symm hne)
      have := hW.2 1 1 0 hp
      simp only [cost, t, α, f10, if_false, if_true] at this
      rw [l1] at this
      norm_num at this
      linarith [hnn ⟨0, 1⟩]
    -- commodity 0 avoids edge 0
    have h00 : x ⟨0, 0⟩ = 0 := by
      by_contra hne
      have hp : 0 < x ⟨0, 0⟩ := lt_of_le_of_ne (hnn _) (Ne.symm hne)
      have := hW.2 0 0 1 hp
      simp only [cost, t, α, f10, if_false, if_true] at this
      rw [l1] at this
      norm_num at this
      linarith
    have e0 : load x 0 = 7 / 4 := by rw [l0]; linarith
    have e1 : load x 1 = 1 / 4 := by rw [l1]; linarith
    refine ⟨e0, e1, ?_⟩
    rw [hT, e0, e1]; norm_num
  · let u : N.Flow := fun ip =>
      if (ip.1 : Fin 2) = 0 then (if (ip.2 : Fin 2) = 0 then 0 else 1 / 4)
      else (if (ip.2 : Fin 2) = 0 then 3 / 2 else 1 / 4)
    have hu : u ∈ N.feasible := hfeas u
      (by rintro ⟨i, p⟩; fin_cases i <;> fin_cases p <;> norm_num [u]) (by norm_num [u])
      (by norm_num [u, f10])
    have lu0 : load u 0 = 3 / 2 := by rw [(hload u).1]; norm_num [u, f10]
    have lu1 : load u 1 = 1 / 2 := by rw [(hload u).2]; norm_num [u, f10]
    refine ⟨u, ⟨hu, fun i p q hp => ?_⟩, ?_⟩
    · revert hp
      fin_cases i <;> fin_cases p <;> fin_cases q <;> norm_num [cost, u, t, α, lu0, lu1, f10]
    · rw [hT, lu0, lu1]; norm_num
