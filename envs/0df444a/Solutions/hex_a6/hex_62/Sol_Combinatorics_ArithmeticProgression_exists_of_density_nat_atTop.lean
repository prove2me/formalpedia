-- Prove2me | solution 1 for Combinatorics.ArithmeticProgression.exists_of_density_nat_atTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:14:55.861353+00:00
-- url     : https://prove2.me/submissions/8cfa18bf-4338-447d-8e0e-970be280210f

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Definitions.hex_ad.hex_bc.Def_DensityHalesJewett_Solution
public import Theorems.hex_31.hex_36.Thm_Combinatorics_ArithmeticProgression_exists_of_density_nat
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
public import Theorems.hex_78.hex_a8.Thm_DensityHalesJewett_prefixCoordinateSubspace_apply
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber
attribute [local simp] DensityHalesJewett.prefixCoordinateSubspace_apply



set_option autoImplicit true
@[expose] public section
public section
open Filter Finset
open Combinatorics
open Combinatorics Combinatorics.ArithmeticProgression
namespace Combinatorics.ArithmeticProgression
theorem _root_.solution (k : ℕ) (hk : 3 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ A : Finset ℕ, A ⊆ range n → δ * n ≤ #A →
      ∃ a d : ℕ, d ≠ 0 ∧ ∀ i : Fin k, a + i * d ∈ A := by
  refine eventually_atTop.2 ⟨densityTheoremBound k δ, ?_⟩
  intro n hn A hAn hAδ
  obtain ⟨P, hP⟩ := exists_of_density_nat k hk δ hδ n hn A hAn hAδ
  refine ⟨P.start, P.diff, P.diff_ne_zero, ?_⟩
  intro i
  simpa [term, nsmul_eq_mul] using hP i
end Combinatorics.ArithmeticProgression
