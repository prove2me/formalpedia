-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_capacitated_outside_option
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:06:09.059751+00:00
-- url     : https://prove2.me/submissions/63e57a14-82be-47c8-bf58-5f267ff7f2b4

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_8b.hex_42.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_iff_vi

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (o : N.I → ℝ → ℝ) (C : N.I → ℝ) :
    let N' : Inst := { I := N.I, P := fun i => Option (N.P i), d := N.d, d_pos := N.d_pos }
    let road : N'.Flow → N.Flow := fun x ip => x ⟨ip.1, some ip.2⟩
    let τ' : N'.Flow → N'.Flow := fun x ip =>
      Option.elim (ip.2 : Option (N.P ip.1)) (o ip.1 (x ⟨ip.1, none⟩))
        (fun p => τ (road x) ⟨ip.1, p⟩)
    ∀ x : N'.Flow,
      (∃ ν : N.I → ℝ, (∀ i, 0 ≤ ν i) ∧
        N'.IsWardrop (fun y ip => τ' y ip +
          Option.elim (ip.2 : Option (N.P ip.1)) (ν ip.1) (fun _ => 0)) x ∧
        (∀ i, x ⟨i, none⟩ ≤ C i) ∧ ∀ i, ν i * (x ⟨i, none⟩ - C i) = 0) ↔
      (x ∈ N'.feasible ∧ (∀ i, x ⟨i, none⟩ ≤ C i) ∧
        ∀ y ∈ N'.feasible, (∀ i, y ⟨i, none⟩ ≤ C i) →
          ∑ ip, τ' x ip * x ip ≤ ∑ ip, τ' x ip * y ip) := by
  classical
  intro N' road τ' x
  let g' : N.I → N'.Path → ℝ := fun j ip => if ip = (⟨j, none⟩ : N'.Path) then 1 else 0
  have hne : ∀ (i j : N.I) (p : Option (N.P i)), (⟨i, p⟩ : N'.Path) = ⟨j, none⟩ →
      i = j ∧ p = none := by
    intro i j p h
    have h1 := (Sigma.mk.inj_iff.1 h)
    obtain ⟨rfl, h2⟩ := h1
    exact ⟨rfl, eq_of_heq h2⟩
  have htot : ∀ (j : N.I) (y : N'.Flow),
      Inst.totalExt (Inst.constExt g') j y = y ⟨j, none⟩ := by
    intro j y
    simp only [Inst.totalExt, Inst.constExt, g', ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (⟨j, none⟩ : N'.Path) (fun ip => y ip)]
    simp
  have hsur : ∀ (ν : N.I → ℝ) (y : N'.Flow) (ip : N'.Path),
      Inst.pricedCost τ' (Inst.constExt g') ν y ip =
        τ' y ip + Option.elim (ip.2 : Option (N.P ip.1)) (ν ip.1) (fun _ => 0) := by
    intro ν y ip
    obtain ⟨i, p⟩ := ip
    simp only [Inst.pricedCost, Inst.constExt, g']
    congr 1
    cases p with
    | none =>
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [if_neg]; · ring
        intro h; exact hji (hne i j none h).1.symm
      · simp
    | some p =>
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]; · ring
      intro h
      exact Option.some_ne_none p (hne i j (some p) h).2
  have hR : ∀ y : N'.Flow, N'.Respects (Inst.constExt g') C y ↔ ∀ i, y ⟨i, none⟩ ≤ C i := by
    intro y
    simp only [Inst.Respects, htot]
    exact Iff.rfl
  have M := section_5_3_market_equilibrium_iff_vi N' τ' g' C x
  have hWE : ∀ ν : N.I → ℝ, x ∈ N'.WE τ' (Inst.constExt g') ν ↔
      N'.IsWardrop (fun y ip => τ' y ip +
        Option.elim (ip.2 : Option (N.P ip.1)) (ν ip.1) (fun _ => 0)) x := by
    intro ν
    have : Inst.pricedCost τ' (Inst.constExt g') ν = (fun y ip => τ' y ip +
        Option.elim (ip.2 : Option (N.P ip.1)) (ν ip.1) (fun _ => 0)) := by
      funext y ip; exact hsur ν y ip
    show N'.IsWardrop (Inst.pricedCost τ' (Inst.constExt g') ν) x ↔ _
    rw [this]
  constructor
  · rintro ⟨ν, h0, hW, hC, hcs⟩
    have := M.1 ⟨ν, h0, (hWE ν).2 hW, (hR x).2 hC, fun j => by rw [htot]; exact hcs j⟩
    exact ⟨this.1, (hR x).1 this.2.1, fun y hy hyC => this.2.2 y hy ((hR y).2 hyC)⟩
  · rintro ⟨hF, hC, hvi⟩
    obtain ⟨ν, h0, hW, hRx, hcs⟩ := M.2 ⟨hF, (hR x).2 hC, fun y hy hyR => hvi y hy ((hR y).1 hyR)⟩
    exact ⟨ν, h0, (hWE ν).1 hW, hC, fun i => by have := hcs i; rw [htot] at this; exact this⟩
