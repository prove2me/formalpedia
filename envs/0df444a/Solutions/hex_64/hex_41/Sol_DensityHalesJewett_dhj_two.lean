-- Prove2me | solution 1 for DensityHalesJewett.dhj_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:02.894638+00:00
-- url     : https://prove2.me/submissions/c55a9b27-4280-4d55-8b36-4044ea60251a

module
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.LinearCombination
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
public import Theorems.hex_67.hex_53.Thm_DensityHalesJewett_binary_line_iff_ssubset
public import Theorems.hex_d0.hex_7f.Thm_DensityHalesJewett_binarySupport_injective
public import Theorems.hex_f6.hex_3e.Thm_DensityHalesJewett_exists_middleBinomial_lt
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution : HasDensityHJ 2 := by
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_middleBinomial_lt δ hδ
  refine ⟨N, ?_⟩
  intro n hn A hA
  by_contra hline
  let B := A.image binarySupport
  have hB : IsAntichain (· ⊆ ·) (B : Set (Finset (Fin n))) := by
    intro s hs t ht hst hsub
    change s ∈ B at hs
    change t ∈ B at ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
    apply hline
    obtain ⟨l, hlx, hly⟩ := (binary_line_iff_ssubset x y).2 <|
      Finset.ssubset_iff_subset_ne.2 ⟨hsub, hst⟩
    refine ⟨l, ?_⟩
    intro a
    obtain rfl | ⟨i, rfl⟩ := a.eq_zero_or_eq_succ
    · rw [hlx]
      exact hx
    · simp only [Fin.eq_zero i]
      change l 1 ∈ A
      rwa [hly]
  have hcard : #A ≤ n.choose (n / 2) := by
    rw [← Finset.card_image_of_injective A binarySupport_injective]
    simpa only [B, Fintype.card_fin] using hB.sperner
  exact (not_lt_of_ge (hA.trans <| by exact_mod_cast hcard)) (hN n hn)
end DensityHalesJewett
