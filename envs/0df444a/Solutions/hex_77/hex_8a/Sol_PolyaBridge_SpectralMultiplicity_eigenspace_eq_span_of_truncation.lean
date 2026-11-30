-- Prove2me | solution 1 for PolyaBridge.SpectralMultiplicity.eigenspace_eq_span_of_truncation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:39.772189+00:00
-- url     : https://prove2.me/submissions/bc2e3eb3-b1dd-44d3-a156-a21d03c18a69

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ef.hex_9e.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_orthonormal
public import Theorems.hex_60.hex_1d.Thm_PolyaBridge_SpectralMultiplicity_inner_eq_zero_of_distinct_eigenvalues

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open PolyaBridge PolyaBridge.SpectralMultiplicity
open Set Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.SpectralMultiplicity
theorem _root_.solution {T : H →L[ℝ] H}
    (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {n : ℕ} (hn : 0 < n) (f : CompactSpectral.PositiveEigenFamily T n)
    {μ : ℝ} (hBelow : f.values (n - 1) < μ) :
    Module.End.eigenspace T.toLinearMap μ = Submodule.span ℝ
      (Set.range (fun i : {i : Fin n // f.values i = μ} => f.vectors i.val)) := by
  classical
  let W : Submodule ℝ H := Submodule.span ℝ
    (Set.range (fun i : {i : Fin n // f.values i = μ} => f.vectors i.val))
  have hW : W ≤ Module.End.eigenspace T.toLinearMap μ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    change T (f.vectors i.val) = μ • f.vectors i.val
    rw [f.eigenvector i.val i.val.isLt, i.property]
  refine le_antisymm ?_ hW
  intro x hx
  have hxT : T x = μ • x := Module.End.mem_eigenspace_iff.mp hx
  let c : Fin n → ℝ := fun i => ⟪f.vectors i, x⟫_ℝ
  let y : H := ∑ i : Fin n, c i • f.vectors i
  have hcoeff0 : ∀ i : Fin n, f.values i ≠ μ → c i = 0 := by
    intro i hi
    exact inner_eq_zero_of_distinct_eigenvalues hSymmetric
      (f.eigenvector i i.isLt) hxT hi
  have hyW : y ∈ W := by
    apply W.sum_mem
    intro i _
    by_cases hi : f.values i = μ
    · apply W.smul_mem
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · rw [hcoeff0 i hi, zero_smul]
      exact W.zero_mem
  have hyT : T y = μ • y := Module.End.mem_eigenspace_iff.mp (hW hyW)
  let r : H := x - y
  have hrT : T r = μ • r := by
    change T (x - y) = μ • (x - y)
    rw [map_sub, hxT, hyT, smul_sub]
  have hrOrth : ∀ i < n - 1, ⟪f.vectors i, r⟫_ℝ = 0 := by
    intro i hi
    let k : Fin n := ⟨i, by omega⟩
    change ⟪f.vectors k, x - ∑ l : Fin n, c l • f.vectors l⟫_ℝ = 0
    rw [inner_sub_right, f.orthonormal.inner_right_fintype c k]
    exact sub_self _
  have hr0 : r = 0 := by
    by_contra hne
    have hNormPos : 0 < ‖r‖ ^ 2 := by positivity
    have hUpper := f.maximal (n - 1) (by omega) r hrOrth
    rw [hrT, real_inner_smul_left, real_inner_self_eq_norm_sq] at hUpper
    exact (not_le_of_gt hBelow) (le_of_mul_le_mul_right hUpper hNormPos)
  have hxy : x = y := sub_eq_zero.mp hr0
  simpa only [hxy] using hyW
end PolyaBridge.SpectralMultiplicity
