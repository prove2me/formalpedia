-- Prove2me | solution 1 for DirichletTransform.mem_convexHull_range_iff_carlsonAffineForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:26.613905+00:00
-- url     : https://prove2.me/submissions/4f159099-3d0b-4652-ad16-1d120229ae3c

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.Convex.Combination
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Theorems.hex_e7.hex_3e.Thm_DirichletTransform_carlsonAffineForm_mem_convexHull

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (z : ι → ℂ) (x : ℂ) :
    x ∈ convexHull ℝ (Set.range z) ↔
      ∃ u : Convexity.StdSimplex ℝ ι, carlsonAffineForm z u.coordinates = x := by
  constructor
  · intro hz
    obtain ⟨κ, _, w, y, hw₀, hw₁, hy, hsum⟩ :=
      (mem_convexHull_iff_exists_fintype (R := ℝ) (E := ℂ)).1 hz
    choose i hi using fun k : κ => (hy k)
    let u : ι → ℝ := fun j => ∑ k, if i k = j then w k else 0
    refine ⟨Convexity.StdSimplex.ofCoordinates u ⟨?_, ?_⟩, ?_⟩
    · intro j
      exact Finset.sum_nonneg fun k _ => by split_ifs <;> simp [hw₀]
    · have hsumu : ∑ j, u j = ∑ k, w k := by
        simp only [u]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Finset.sum_ite_eq]
      simpa [hsumu] using hw₁
    · change (∑ j, (u j : ℂ) * z j) = x
      have hswap :
          ∑ j, (∑ k, (if i k = j then w k else 0 : ℂ)) * z j =
            ∑ k, (w k : ℂ) * z (i k) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Finset.sum_ite_eq]
      calc
        ∑ j, (u j : ℂ) * z j = ∑ j, (∑ k, (if i k = j then w k else 0 : ℂ)) * z j := by
          apply Finset.sum_congr rfl
          intro j _
          congr 1
          simp only [u, Complex.ofReal_sum, apply_ite Complex.ofReal, ofReal_zero]
        _ = ∑ k, (w k : ℂ) * z (i k) := hswap
        _ = ∑ k, (w k : ℂ) * y k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hi k]
        _ = ∑ k, w k • y k := by
          apply Finset.sum_congr rfl
          intro k _
          simp [Complex.real_smul]
        _ = x := hsum
  · rintro ⟨u, hzero⟩
    rw [← hzero]
    exact carlsonAffineForm_mem_convexHull z u.coordinates_mem
end DirichletTransform
