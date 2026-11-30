-- Prove2me | solution 1 for DensityHalesJewett.exists_subspace_many_lines
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:32.897569+00:00
-- url     : https://prove2.me/submissions/c13da01e-1c6d-4c81-8439-6c9ecad0a9d7

module
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
public import Definitions.hex_6b.hex_1d.Def_DensityHalesJewett_Insensitive
public import Mathlib.Tactic.Linarith
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Theorems.hex_45.hex_e8.Thm_DensityHalesJewett_exists_subspace_correlated_fibers
public import Theorems.hex_5a.hex_86.Thm_DensityHalesJewett_exists_suffix_many_lines
public import Theorems.hex_1a.hex_aa.Thm_DensityHalesJewett_Subspace_fixSuffixReindex_statistics
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
public import Theorems.hex_5c.hex_15.Thm_P2M_DensityHalesJewett_Parameters___pos_cbbd8dd6ec1a
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k : ℕ} (hk : 2 ≤ k) (hDHJ : HasDensityHJ k)
    (m : ℕ) [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    (hm : 1 ≤ m) (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (n : ℕ) (hn : manyLinesBound k m δ ≤ n)
    (A : Finset (Fin n → Fin (k + 1))) (hA : δ ≤ (A.dens : ℝ)) :
    (∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      δ + Parameters.η k δ ^ 2 / 2 ≤ (Subspace.relativeDensity V A : ℝ)) ∨
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      δ - 2 * Parameters.η k δ ≤ (Subspace.relativeDensity V A : ℝ) ∧
      Parameters.θ k δ / 2 ≤
        ((Finset.univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
          ∀ a, V (Fin.castSucc ∘ l a) ∈ A).dens : ℝ) := by
  classical
  have hε₀ : 0 < Parameters.η k δ ^ 2 / 2 := by
    positivity [Parameters.η_pos hk hδ₀]
  obtain ⟨p, q, e, _hq, U, hU⟩ :=
    Subspace.variableCutFibersBound_spec (k + 1) (correlatedFibersLines k m δ) n
      (le_max_left _ _) hε₀ (by simpa only [manyLinesBound, correlatedFibersBound] using hn) A
  let A' := Subspace.splitWords e A
  have hA' : δ ≤ (A'.dens : ℝ) := by
    simpa only [A', Subspace.dens_splitWords] using hA
  obtain ⟨W, hWfiber, hWlines⟩ :=
    exists_subspace_correlated_fibers hk hDHJ m hm δ hδ₀ hδ₁
      (ι := Fin p) (κ := Fin q) (M := correlatedFibersParameters k m δ)
      (L := correlatedFibersLines k m δ) (le_max_left _ _) (le_max_right _ _)
      (le_max_right _ _) A' hA' (fun _ ↦ ⟨U, fun x ↦ by
        simpa only [A', Subspace.dens_splitWords] using hU x⟩)
  obtain ⟨y, hy⟩ | ⟨y, hy, hylines⟩ :=
    exists_suffix_many_lines hk δ hδ₀ hδ₁ A' W hWfiber hWlines
  · left
    use Subspace.fixSuffixReindex e W y
    rw [(Subspace.fixSuffixReindex_statistics e A W y).1]
    simpa only [A', Subspace.splitWords] using hy
  · right
    refine ⟨Subspace.fixSuffixReindex e W y, ?_, ?_⟩
    · rw [(Subspace.fixSuffixReindex_statistics e A W y).1]
      simpa only [A', Subspace.splitWords] using hy
    · rw [(Subspace.fixSuffixReindex_statistics e A W y).2]
      simpa only [A', Subspace.splitWords] using hylines
end DensityHalesJewett
