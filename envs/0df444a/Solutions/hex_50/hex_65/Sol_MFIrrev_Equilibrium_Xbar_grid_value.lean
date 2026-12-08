-- Prove2me | solution 1 for MFIrrev.Equilibrium.Xbar_grid_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T21:12:03.067843+00:00
-- url     : https://prove2.me/submissions/6ea66d9a-2998-4246-bf68-c8ba966e3232

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_08.hex_69.Thm_MFIrrev_Equilibrium_Xbar_adapted
import Theorems.hex_f8.hex_64.Thm_MFIrrev_Equilibrium_vStop_le_payoff
import Theorems.hex_9e.hex_78.Thm_MFIrrev_Equilibrium_Xbar_grid_attain

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrevGVAL
open MFIrrev.Equilibrium

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma grid_le_iff' (j k n : ℕ) : ((j : ℝ≥0) / 2 ^ n ≤ (k : ℝ≥0) / 2 ^ n) ↔ j ≤ k := by
  rw [div_le_div_iff_of_pos_right (by positivity)]
  exact Nat.cast_le

theorem gval_main (m : Params) (P : Measure Ω) (S : Setting Ω)
    (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c)
    (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (n M : ℕ) (g : ℕ → ℝ → Fin 2 → ℝ)
    (hg : ∀ k, Measurable fun q : ℝ × Fin 2 => g k q.1 q.2) (K : ℝ)
    (hgb : ∀ k y j, 0 ≤ y → |g k y j| ≤ K * (1 + y)) (hg0 : ∀ y j, g 0 y j = m.κ)
    (hgk : ∀ k y j, g (k + 1) y j = min m.κ
        (∫ ω', ((∫ t in (0 : ℝ)..(((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ), runCost m S Q y t ω')
          + Real.exp (-(m.ρ + m.δ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) *
            g k (Xbar m S y ((1 : ℝ≥0) / 2 ^ n) ω') (S.ε ((1 : ℝ≥0) / 2 ^ n) ω'))
          ∂(Pcond P S j)))
    (x : ℝ) (hx : 0 ≤ x) (i : Fin 2) :
    ∃ σ : Ω → WithTop ℝ≥0, IsStoppingTime S.ℱ σ ∧
      (∀ ω, ∃ k ≤ M, σ ω = (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0) ∧
        g (M - k) (Xbar m S x ((k : ℝ≥0) / 2 ^ n) ω) (S.ε ((k : ℝ≥0) / 2 ^ n) ω) = m.κ ∧
        ∀ l < k, g (M - l) (Xbar m S x ((l : ℝ≥0) / 2 ^ n) ω) (S.ε ((l : ℝ≥0) / 2 ^ n) ω) < m.κ) ∧
      Integrable (stopPayoff m S Q x σ) (Pcond P S i) ∧
      g M x i = ∫ ω, stopPayoff m S Q x σ ω ∂(Pcond P S i) ∧
      vStop m P S Q x i ≤ g M x i := by
  classical
  have hle : ∀ k y j, g k y j ≤ m.κ := by
    intro k y j
    cases k with
    | zero => rw [hg0]
    | succ k => rw [hgk]; exact min_le_left _ _
  -- the condition `C l`
  let C : ℕ → Ω → Prop := fun l ω =>
    m.κ ≤ g (M - l) (Xbar m S x ((l : ℝ≥0) / 2 ^ n) ω) (S.ε ((l : ℝ≥0) / 2 ^ n) ω)
  have hex : ∀ ω, ∃ k, k ≤ M ∧ C k ω := fun ω => ⟨M, le_rfl, by simp [C, hg0]⟩
  let kf : Ω → ℕ := fun ω => Nat.find (hex ω)
  let σ : Ω → WithTop ℝ≥0 := fun ω => (((kf ω : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0)
  have hσg : ∀ ω, ∃ k ≤ M, σ ω = (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0) ∧
      g (M - k) (Xbar m S x ((k : ℝ≥0) / 2 ^ n) ω) (S.ε ((k : ℝ≥0) / 2 ^ n) ω) = m.κ ∧
      ∀ l < k, g (M - l) (Xbar m S x ((l : ℝ≥0) / 2 ^ n) ω) (S.ε ((l : ℝ≥0) / 2 ^ n) ω) < m.κ := by
    intro ω
    have hs := Nat.find_spec (hex ω)
    refine ⟨kf ω, hs.1, rfl, le_antisymm (hle _ _ _) hs.2, fun l hl => ?_⟩
    have := Nat.find_min (hex ω) hl
    have hlM : l ≤ M := hl.le.trans hs.1
    exact lt_of_not_ge fun h => this ⟨hlM, h⟩
  -- measurability of `C l`
  have hR1 : ∀ t, Measurable[S.ℱ t] (S.ε t) := hS.2.2.2.1.1
  have hCm : ∀ l : ℕ, MeasurableSet[S.ℱ ((l : ℝ≥0) / 2 ^ n)] {ω | C l ω} := by
    intro l
    have h1 : Measurable[S.ℱ ((l : ℝ≥0) / 2 ^ n)] fun ω =>
        (Xbar m S x ((l : ℝ≥0) / 2 ^ n) ω, S.ε ((l : ℝ≥0) / 2 ^ n) ω) :=
      (Xbar_adapted m P S hS x _).prodMk (hR1 _)
    have h2 : Measurable[S.ℱ ((l : ℝ≥0) / 2 ^ n)] fun ω =>
        g (M - l) (Xbar m S x ((l : ℝ≥0) / 2 ^ n) ω) (S.ε ((l : ℝ≥0) / 2 ^ n) ω) :=
      (hg (M - l)).comp h1
    exact measurableSet_le measurable_const h2
  have hσ : IsStoppingTime S.ℱ σ := by
    intro t
    have hset : {ω | σ ω ≤ (t : WithTop ℝ≥0)} =
        ⋃ (l : ℕ) (_ : l ∈ (Finset.range (M + 1)).filter (fun l : ℕ => (l : ℝ≥0) / 2 ^ n ≤ t)),
          {ω | C l ω} := by
      ext ω
      simp only [mem_setOf_eq, mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop]
      constructor
      · intro h
        have hs := Nat.find_spec (hex ω)
        refine ⟨kf ω, ⟨Nat.lt_succ_of_le hs.1, ?_⟩, hs.2⟩
        exact WithTop.coe_le_coe.1 h
      · rintro ⟨l, ⟨hlM, hlt⟩, hCl⟩
        have hk : kf ω ≤ l := Nat.find_min' (hex ω) ⟨by omega, hCl⟩
        show (((kf ω : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)
        rw [WithTop.coe_le_coe]
        exact ((grid_le_iff' _ _ n).2 hk).trans hlt
    rw [hset]
    refine Finset.measurableSet_biUnion _ fun l hl => ?_
    rw [Finset.mem_filter] at hl
    exact S.ℱ.mono hl.2 _ (hCm l)
  have hgk' : ∀ k y j, 0 ≤ y → g (k + 1) y j < m.κ → g (k + 1) y j =
      ∫ ω', ((∫ t in (0 : ℝ)..(((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ), runCost m S Q y t ω')
        + Real.exp (-(m.ρ + m.δ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) *
          g k (Xbar m S y ((1 : ℝ≥0) / 2 ^ n) ω') (S.ε ((1 : ℝ≥0) / 2 ^ n) ω')) ∂(Pcond P S j) := by
    intro k y j _ hlt
    rw [hgk] at hlt ⊢
    exact min_eq_right (le_of_not_ge fun h => (min_eq_left h ▸ hlt).false)
  obtain ⟨hint, heq⟩ := Xbar_grid_attain m P S hρ hδ hS Q n M g hg K hgb hgk' x hx σ hσ hσg i
  obtain ⟨-, hv⟩ := vStop_le_payoff m P S hρ hδ hc hκ hφ hζ hA21 hS Q hQ x hx i σ hσ
  exact ⟨σ, hσ, hσg, hint, heq, heq ▸ hv⟩

end MFIrrevGVAL

open MFIrrev.Equilibrium in
theorem solution (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω)
    (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c)
    (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (n M : ℕ) (g : ℕ → ℝ → Fin 2 → ℝ)
    (hg : ∀ k, Measurable fun q : ℝ × Fin 2 => g k q.1 q.2) (K : ℝ)
    (hgb : ∀ k y j, 0 ≤ y → |g k y j| ≤ K * (1 + y)) (hg0 : ∀ y j, g 0 y j = m.κ)
    (hgk : ∀ k y j, g (k + 1) y j = min m.κ
        (∫ ω', ((∫ t in (0 : ℝ)..(((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ), runCost m S Q y t ω')
          + Real.exp (-(m.ρ + m.δ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) *
            g k (Xbar m S y ((1 : ℝ≥0) / 2 ^ n) ω') (S.ε ((1 : ℝ≥0) / 2 ^ n) ω'))
          ∂(Pcond P S j)))
    (x : ℝ) (hx : 0 ≤ x) (i : Fin 2) :
    ∃ σ : Ω → WithTop ℝ≥0, IsStoppingTime S.ℱ σ ∧
      (∀ ω, ∃ k ≤ M, σ ω = (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0) ∧
        g (M - k) (Xbar m S x ((k : ℝ≥0) / 2 ^ n) ω) (S.ε ((k : ℝ≥0) / 2 ^ n) ω) = m.κ ∧
        ∀ l < k, g (M - l) (Xbar m S x ((l : ℝ≥0) / 2 ^ n) ω) (S.ε ((l : ℝ≥0) / 2 ^ n) ω) < m.κ) ∧
      Integrable (stopPayoff m S Q x σ) (Pcond P S i) ∧
      g M x i = ∫ ω, stopPayoff m S Q x σ ω ∂(Pcond P S i) ∧
      vStop m P S Q x i ≤ g M x i :=
  MFIrrevGVAL.gval_main m P S hρ hδ hc hκ hφ hζ hA21 hS Q hQ n M g hg K hgb hg0 hgk x hx i
