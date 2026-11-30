-- Prove2me | solution 1 for SYK.MatrixAnalysis.sum_eigenvalues_eq_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:37:40.95116+00:00
-- url     : https://prove2.me/submissions/79764e9f-afd3-498c-9891-4a40c43ca263

module
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Theorems.hex_f5.hex_0f.Thm_SYK_MatrixAnalysis_eigenvalues_eq_of_basis

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open SYK SYK.MatrixAnalysis
open scoped InnerProductSpace
open Finset
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
namespace SYK.MatrixAnalysis
theorem _root_.solution (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) {ι : Type*}
    [Fintype ι] (e : OrthonormalBasis ι 𝕜 E) (ν : ι → ℝ) (he : ∀ j, T (e j) = (ν j : 𝕜) • e j)
    (f : ℝ → ℝ) :
    ∑ i, f (hT.eigenvalues rfl i) = ∑ j, f (ν j) := by
  have hcard : Fintype.card ι = Module.finrank 𝕜 E :=
    (Module.finrank_eq_card_basis e.toBasis).symm
  let σ₀ : Fin (Module.finrank 𝕜 E) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let ν' : Fin (Module.finrank 𝕜 E) → ℝ := ν ∘ σ₀
  let τ : Fin (Module.finrank 𝕜 E) ≃ ι := Fin.revPerm.trans ((Tuple.sort ν').trans σ₀)
  have hanti : Antitone (ν ∘ τ) := by
    intro i j hij
    have := Tuple.monotone_sort ν' (Fin.rev_le_rev.mpr hij)
    simpa [τ, ν', Function.comp_apply] using this
  have heig : hT.eigenvalues rfl = ν ∘ τ := by
    refine eigenvalues_eq_of_basis T hT rfl (e.reindex τ.symm) (ν ∘ τ) hanti fun j => ?_
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    exact he (τ j)
  rw [heig]
  exact Equiv.sum_comp τ (fun j => f (ν j))
end SYK.MatrixAnalysis
