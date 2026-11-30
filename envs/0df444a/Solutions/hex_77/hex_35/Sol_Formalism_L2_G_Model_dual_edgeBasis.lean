-- Prove2me | solution 1 for Formalism.L2.G.Model.dual_edgeBasis
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T06:52:59.901743+00:00
-- url     : https://prove2.me/submissions/0308c991-dd21-4d05-b4f8-dfc8f9e21535

import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_78.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideEdge
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.MainNotions.Pf14

section
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}

theorem aux_invT (g : Matrix (Fin k) (Fin k) Qq) (hg : IsUnit g.det) : (((g⁻¹).transpose)⁻¹).transpose = g := by
  rw [← Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv g hg, Matrix.transpose_transpose]

theorem aux_mem_colSpan (g : Matrix (Fin k) (Fin k) Qq) (x : Fin k → Qq) :
    x ∈ colSpan W g ↔ ∃ c : Fin k → W, g *ᵥ (fun i => algebraMap W Qq (c i)) = x := by
  unfold colSpan
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr (fun c => ?_)
  have : ∑ i, c i • (fun j => g j i) = g *ᵥ (fun i => algebraMap W Qq (c i)) := by
    funext j
    rw [Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Algebra.smul_def]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [this]

theorem aux_latDual (g : Matrix (Fin k) (Fin k) Qq) (hg : IsUnit g.det) :
    latDual (colSpan W g) = colSpan W (g⁻¹).transpose := by
  have hgt : IsUnit (g.transpose).det := by rwa [Matrix.det_transpose]
  apply le_antisymm
  · intro x hx
    rw [aux_mem_colSpan]
    have hcol : ∀ j : Fin k, ∃ a : W, algebraMap W Qq a = (g.transpose *ᵥ x) j := by
      intro j
      have hy : (fun i => g i j) ∈ colSpan W g := Submodule.subset_span ⟨j, rfl⟩
      obtain ⟨a, ha⟩ := hx _ hy
      refine ⟨a, ha.trans ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    choose a ha using hcol
    refine ⟨a, ?_⟩
    have e : (fun i => algebraMap W Qq (a i)) = g.transpose *ᵥ x := funext ha
    rw [e, Matrix.mulVec_mulVec, Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_mul _ hgt, Matrix.one_mulVec]
  · intro x hx y hy
    rw [aux_mem_colSpan] at hx hy
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    refine ⟨∑ i, c i * d i, ?_⟩
    have key : ∑ i, ((g⁻¹).transpose *ᵥ (fun i => algebraMap W Qq (c i))) i * (g *ᵥ fun i => algebraMap W Qq (d i)) i
        = (fun i => algebraMap W Qq (c i)) ⬝ᵥ (fun i => algebraMap W Qq (d i)) := by
      change ((g⁻¹).transpose *ᵥ (fun i => algebraMap W Qq (c i))) ⬝ᵥ (g *ᵥ fun i => algebraMap W Qq (d i)) = _
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul g hg, Matrix.one_mulVec]
    rw [key]
    simp only [dotProduct, map_sum, map_mul]

theorem aux_det_invT (g : Matrix (Fin k) (Fin k) Qq) (hg : IsUnit g.det) : IsUnit ((g⁻¹).transpose).det := by
  rw [Matrix.det_transpose]
  exact g.isUnit_nonsing_inv_det hg
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.MainNotions.Pf14
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
theorem _root_.solution (p r : ℕ) (hp : (p : Qq) ≠ 0) (e : Edge W Qq k) (g : Matrix (Fin k) (Fin k) Qq)
    (h : IsEdgeBasis p r e g) : IsEdgeBasis p r e.dual ((g⁻¹).transpose * dE k r (p : Qq))  := by
  obtain ⟨hg, hsrc, htgt⟩ := h
  set D : Matrix (Fin k) (Fin k) Qq := Matrix.diagonal fun c => if c.val < r then ((p : Qq))⁻¹ else 1 with hD
  have hE : D * dE k r (p : Qq) = 1 := by
    unfold dE
    rw [hD, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext c
    split_ifs
    · exact inv_mul_cancel₀ hp
    · exact mul_one 1
  have hDdet : IsUnit D.det := Matrix.isUnit_det_of_right_inverse hE
  have hDt : D.transpose = D := Matrix.diagonal_transpose _
  have hDinv : D⁻¹ = dE k r (p : Qq) := Matrix.inv_eq_right_inv hE
  have hgD : IsUnit (g * D).det := by rw [Matrix.det_mul]; exact hg.mul hDdet
  have hEdet : IsUnit (dE k r (p : Qq)).det := Matrix.isUnit_det_of_left_inverse hE
  have key : ((g * D)⁻¹).transpose = (g⁻¹).transpose * dE k r (p : Qq) := by
    rw [Matrix.mul_inv_rev, Matrix.transpose_mul, hDinv]
    congr 1
    exact Matrix.diagonal_transpose _
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_mul]; exact (aux_det_invT g hg).mul hEdet
  · show latDual e.tgt = _
    rw [htgt, aux_latDual _ hgD, key]
  · show latDual e.src = _
    rw [hsrc, aux_latDual g hg, Matrix.mul_assoc, ← hD]
    have : dE k r (p : Qq) * D = 1 := mul_eq_one_comm.mp hE
    rw [this, Matrix.mul_one]

