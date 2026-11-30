-- Prove2me | solution 1 for DensityHalesJewett.line_or_iterated_density_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:11:11.523838+00:00
-- url     : https://prove2.me/submissions/11282195-41ee-42a2-b544-ee449e623ce2

module
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.LinearCombination
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
public import Theorems.hex_81.hex_ea.Thm_DensityHalesJewett_exists_density_preserving_subspace_of_le
public import Theorems.hex_7f.hex_c0.Thm_DensityHalesJewett_line_or_density_increment_chain

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k R n : ℕ} (hk : 2 ≤ k) (hDHJ : HasDensityHJ k)
    {δ : ℝ} (hδ : 0 < δ) (d : ℕ → ℕ)
    (hd : ∀ j, j ≤ R → 1 ≤ d j)
    (hstep : ∀ j, j < R →
      incrementBound k (d (j + 1)) (δ + (j : ℝ) * (Parameters.γ k δ / 2)) ≤ d j)
    (hn : d 0 ≤ n) (A : Finset (Fin n → Fin (k + 1))) (hA : δ ≤ (A.dens : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      δ + (R : ℝ) * (Parameters.γ k δ / 2) ≤ 1 := by
  obtain ⟨V₀, hV₀⟩ :=
    exists_density_preserving_subspace_of_le hn A
  obtain hline | ⟨V, hV⟩ :=
    line_or_density_increment_chain hk hDHJ hδ d hd hstep A V₀ (hA.trans hV₀)
  · left
    exact hline
  · right
    exact hV.trans (mod_cast Finset.dens_le_one (s := pullback V A))
end DensityHalesJewett
