-- Prove2me | solution 2 for Auto.mem_convexHull_perm_of_forall_dot_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:04:03.317731+00:00
-- url     : https://prove2.me/submissions/4ba10028-c200-4b29-9042-116eda82b740

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_ba.hex_09.Thm_Auto_strongDual_apply_eq_sum
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (b x : Fin n → ℝ)
    (h : ∀ c : Fin n → ℝ, ∃ σ : Equiv.Perm (Fin n),
      ∑ i, c i * x i ≤ ∑ i, c i * b (σ i)) :
    x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ fun i ↦ b (σ i)) := by
  classical
  let s : Set (Fin n → ℝ) := Set.range fun σ : Equiv.Perm (Fin n) ↦ fun i ↦ b (σ i)
  let C : Set (Fin n → ℝ) := convexHull ℝ s
  have hclosed : IsClosed C := by
    exact (Set.finite_range (fun σ : Equiv.Perm (Fin n) ↦ fun i ↦ b (σ i))).isClosed_convexHull
      (𝕜 := ℝ)
  by_contra hx
  have hxC : x ∉ C := by
    simpa only [C, s] using hx
  obtain ⟨f, u, hfC, hfx⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ s) hclosed hxC
  let c : Fin n → ℝ := fun i ↦ f (Pi.single i 1)
  obtain ⟨σ, hσ⟩ := h c
  have hfx' : f x = ∑ i, c i * x i := by
    exact strongDual_apply_eq_sum f x
  have hfσ : f (fun i ↦ b (σ i)) = ∑ i, c i * b (σ i) := by
    exact strongDual_apply_eq_sum f _
  have hmem : (fun i ↦ b (σ i)) ∈ C := by
    apply subset_convexHull ℝ s
    exact ⟨σ, rfl⟩
  have hlt := hfC _ hmem
  rw [hfx'] at hfx
  rw [hfσ] at hlt
  linarith
end Auto
