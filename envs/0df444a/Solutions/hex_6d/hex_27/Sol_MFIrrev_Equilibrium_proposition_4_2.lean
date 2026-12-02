-- Prove2me | solution 1 for MFIrrev.Equilibrium.proposition_4_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:52:39.015698+00:00
-- url     : https://prove2.me/submissions/04b50597-a8a8-442d-8659-554000423949
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ed.hex_21.Thm_MFIrrev_Equilibrium_vStop_antitone
import Theorems.hex_c5.hex_1d.Thm_MFIrrev_Equilibrium_vStop_lt_kappa
import Theorems.hex_a1.hex_d7.Thm_MFIrrev_Equilibrium_vStop_le_kappa
import Theorems.hex_c0.hex_ef.Thm_MFIrrev_Equilibrium_vStop_C1
import Theorems.hex_98.hex_19.Thm_MFIrrev_Equilibrium_vStop_free_boundary
import Theorems.hex_e1.hex_76.Thm_MFIrrev_Equilibrium_hitTime_optimal

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open MFIrrev.Equilibrium

theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) :
    ∃ a : Fin 2 → ℝ, (∀ j, 0 ≤ a j) ∧
      (∀ j, ∀ y : ℝ, 0 < y → (vStop m P S Q y j < m.κ ↔ a j < y)) ∧
      (∀ j, ContDiffOn ℝ 1 (fun y => vStop m P S Q y j) (Ioi 0)) ∧
      (∀ j, ContDiffOn ℝ 2 (fun y => vStop m P S Q y j) (Ioi (a j))) ∧
      (∀ j, ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 → ∃ C : ℝ, ∀ y ∈ K, y ≠ a j →
        |deriv (deriv fun z => vStop m P S Q z j) y| ≤ C) ∧
      (∀ j, ∀ y : ℝ, 0 < y → y < a j →
        genLbar m (fun z k => vStop m P S Q z k) y j - (m.ρ + m.δ) * vStop m P S Q y j
          + eta m Q j - 2 * m.c * y ≥ 0) ∧
      (∀ j, ∀ y : ℝ, a j < y →
        genLbar m (fun z k => vStop m P S Q z k) y j - (m.ρ + m.δ) * vStop m P S Q y j
          + eta m Q j - 2 * m.c * y = 0) ∧
      (∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → m.κ - vStop m P S Q y j = 0) ∧
      (∀ j, ∀ y : ℝ, a j < y → m.κ - vStop m P S Q y j ≥ 0) ∧
      (∀ x : ℝ, 0 < x → ∀ i : Fin 2,
        IsStoppingTime S.ℱ (hitTime m S a x) ∧
        ∫ ω, stopPayoff m S Q x (hitTime m S a x) ω ∂(Pcond P S i) = vStop m P S Q x i) := by
  have hanti := vStop_antitone m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ
  have hlt := vStop_lt_kappa m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ
  have hle := vStop_le_kappa m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ
  have hC1 := vStop_C1 m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ
  -- the continuation sets are nonempty
  set C : Fin 2 → Set ℝ := fun j => {y | 0 < y ∧ vStop m P S Q y j < m.κ} with hCdef
  have hne : ∀ j, (C j).Nonempty := by
    intro j
    set y0 := max 1 ((eta m Q j - (m.ρ + m.δ) * m.κ) / (2 * m.c) + 1) with hy0
    have hy0p : 0 < y0 := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h1 : (eta m Q j - (m.ρ + m.δ) * m.κ) / (2 * m.c) + 1 ≤ y0 := le_max_right _ _
    have h2 : eta m Q j - 2 * m.c * y0 - (m.ρ + m.δ) * m.κ < 0 := by
      have : eta m Q j - (m.ρ + m.δ) * m.κ < 2 * m.c * y0 := by
        rw [← div_lt_iff₀' (by positivity)]; linarith
      linarith
    exact ⟨y0, hy0p, hlt j y0 hy0p h2⟩
  have hbdd : ∀ j, BddBelow (C j) := fun j => ⟨0, fun y hy => hy.1.le⟩
  set a : Fin 2 → ℝ := fun j => sInf (C j) with hadef
  have ha0 : ∀ j, 0 ≤ a j := fun j => le_csInf (hne j) fun y hy => hy.1.le
  have hreg : ∀ j, ∀ y : ℝ, 0 < y → (vStop m P S Q y j < m.κ ↔ a j < y) := by
    intro j y hy
    constructor
    · intro hv
      have hcont : ContinuousAt (fun z => vStop m P S Q z j) y :=
        (hC1 j).continuousOn.continuousAt (Ioi_mem_nhds hy)
      have hev : ∀ᶠ z in 𝓝 y, vStop m P S Q z j < m.κ ∧ 0 < z :=
        (hcont.eventually_lt continuousAt_const hv).and (Ioi_mem_nhds hy)
      obtain ⟨z, hzy, hz⟩ := hev.exists_lt
      exact lt_of_le_of_lt (csInf_le (hbdd j) ⟨hz.2, hz.1⟩) hzy
    · intro hay
      obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt (hne j) hay
      exact lt_of_le_of_lt (hanti j hz.1 hy hzy.le) hz.2
  obtain ⟨hC2, hbd, h417_1, h417_2⟩ :=
    vStop_free_boundary m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ a ha0 hreg
  refine ⟨a, ha0, hreg, hC1, hC2, hbd, h417_1, h417_2, ?_, ?_,
    hitTime_optimal m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ a ha0 hreg⟩
  · intro j y hy hya
    have h1 : ¬ vStop m P S Q y j < m.κ := fun h => absurd ((hreg j y hy).1 h) (not_lt.2 hya)
    linarith [hle j y hy]
  · intro j y hy
    linarith [hle j y (lt_of_le_of_lt (ha0 j) hy)]
