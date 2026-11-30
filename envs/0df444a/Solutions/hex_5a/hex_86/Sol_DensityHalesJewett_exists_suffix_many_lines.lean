-- Prove2me | solution 1 for DensityHalesJewett.exists_suffix_many_lines
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:04:25.263162+00:00
-- url     : https://prove2.me/submissions/b8221a86-9b5e-4e7b-b365-4a2fd58c1a27

module
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
public import Definitions.hex_6b.hex_1d.Def_DensityHalesJewett_Insensitive
public import Mathlib.Tactic.Linarith
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Theorems.hex_42.hex_fd.Thm_DensityHalesJewett_average_suffixPullback_lower
public import Theorems.hex_44.hex_3a.Thm_DensityHalesJewett_density_near_average
public import Theorems.hex_d6.hex_80.Thm_DensityHalesJewett_average_suffixLines_lower
public import Theorems.hex_dd.hex_8f.Thm_DensityHalesJewett_density_half_threshold
public import Theorems.hex_85.hex_ed.Thm_DensityHalesJewett_exists_mem_inter_of_large_density
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
public import Theorems.hex_09.hex_b2.Thm_P2M_DensityHalesJewett_Parameters___le___div_six_21b0ff8b6ec6
public import Theorems.hex_5d.hex_a8.Thm_P2M_DensityHalesJewett_Parameters___le_one_102c1e3893ae
public import Theorems.hex_f2.hex_69.Thm_P2M_DensityHalesJewett_Parameters___lt___div_two_78cb3efbfa1f
public import Theorems.hex_5a.hex_5d.Thm_P2M_DensityHalesJewett_Parameters___pos_23b606dc2fe4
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
theorem _root_.solution {k m : ℕ} (hk : 2 ≤ k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι κ : Type*} [Fintype (Fin m → Fin (k + 1))]
    [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (A : Finset (ι ⊕ κ → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι)
    (hfiber : ∀ x, δ - Parameters.η k δ ^ 2 / 2 ≤ ((fiber A (V x)).dens : ℝ))
    (hlines : ∀ l : Combinatorics.Line (Fin k) (Fin m),
      Parameters.θ k δ ≤
        ((Finset.univ.filter fun y ↦
          ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)) :
    (∃ y, δ + Parameters.η k δ ^ 2 / 2 ≤
      ((suffixPullback V A y).dens : ℝ)) ∨
    ∃ y, δ - 2 * Parameters.η k δ ≤ ((suffixPullback V A y).dens : ℝ) ∧
      Parameters.θ k δ / 2 ≤ ((suffixLines V A y).dens : ℝ) := by
  classical
  let f := fun y : κ → Fin (k + 1) ↦ ((suffixPullback V A y).dens : ℝ)
  let g := fun y : κ → Fin (k + 1) ↦ ((suffixLines V A y).dens : ℝ)
  by_cases hinc : ∃ y, δ + Parameters.η k δ ^ 2 / 2 ≤ f y
  · exact .inl hinc
  right
  have hη₀ : 0 < Parameters.η k δ := Parameters.η_pos hk hδ₀
  have hη₁ : Parameters.η k δ ≤ 1 :=
    (Parameters.η_le_δ_div_six k δ).trans (by linarith)
  have havgf : δ - Parameters.η k δ ^ 2 / 2 ≤ 𝔼 y, f y :=
    average_suffixPullback_lower V A _ hfiber
  have hupper : ∀ y, f y < δ + Parameters.η k δ ^ 2 / 2 := by
    intro y
    exact lt_of_not_ge fun hy ↦ hinc ⟨y, hy⟩
  have hmostly : 1 - Parameters.η k δ ≤
      ((Finset.univ.filter fun y ↦ δ - 2 * Parameters.η k δ ≤ f y).dens : ℝ) :=
    density_near_average f δ (Parameters.η k δ) hη₀ havgf hupper
  have havgg : Parameters.θ k δ ≤ 𝔼 y, g y :=
    average_suffixLines_lower V A (Parameters.θ k δ) hlines
  have hmany : Parameters.θ k δ / 2 ≤
      ((Finset.univ.filter fun y ↦ Parameters.θ k δ / 2 ≤ g y).dens : ℝ) := by
    refine density_half_threshold g (Parameters.θ k δ) (Parameters.θ_pos hk hδ₀)
      (Parameters.θ_le_one hk hδ₁) ?_ havgg
    intro y
    dsimp only [g]
    exact_mod_cast Finset.dens_le_one (s := suffixLines V A y)
  obtain ⟨y, hy₁, hy₂⟩ := exists_mem_inter_of_large_density
    (Finset.univ.filter fun y ↦ δ - 2 * Parameters.η k δ ≤ f y)
    (Finset.univ.filter fun y ↦ Parameters.θ k δ / 2 ≤ g y)
    (Parameters.η k δ) (Parameters.θ k δ) hmostly hmany
    (Parameters.η_lt_θ_div_two hk hδ₀)
  refine ⟨y, ?_, ?_⟩
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, f] using hy₁
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, g] using hy₂
end DensityHalesJewett
