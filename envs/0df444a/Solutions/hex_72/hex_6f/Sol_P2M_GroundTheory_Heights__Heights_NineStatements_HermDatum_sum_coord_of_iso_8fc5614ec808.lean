-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_sum_coord_of_iso_8fc5614ec808
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:37:49.968645+00:00
-- url     : https://prove2.me/submissions/090486a7-2270-4deb-a18e-9eae67466868

import Mathlib
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
import Definitions.hex_f9.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexConjugate ComplexOrder
open GroundTheory.Heights₂.Heights.NineStatements.HermDatum
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
  (A : HermDatum Em Ψ N j)
namespace GroundTheory.Heights₂.Heights.NineStatements.HermDatum
theorem _root_.solution (hj : j ≤ N) {P : Matrix (Fin N) (Fin N) ℂ} (τ : Ψ)
    (hP : Pᴴ * A.H.map (A.emb τ) * P = signMat N j) {x y : Fin N → Em}
    (hxy : hermForm Em A.H x y = 0) :
    ∑ a, conj ((P⁻¹ *ᵥ fun b => A.emb τ (x b)) a) * (P⁻¹ *ᵥ fun b => A.emb τ (y b)) a =
      2 * ∑ c : Fin (N - j), conj ((P⁻¹ *ᵥ fun b => A.emb τ (x b)) (tailIdx hj c)) *
        (P⁻¹ *ᵥ fun b => A.emb τ (y b)) (tailIdx hj c) := by
  set X := P⁻¹ *ᵥ fun b => A.emb τ (x b) with hXdef
  set Y := P⁻¹ *ᵥ fun b => A.emb τ (y b) with hYdef
  have hdet : IsUnit P.det := by
    have h1 := congrArg Matrix.det hP
    rw [Matrix.det_mul, Matrix.det_mul] at h1
    have hS : (signMat N j).det ≠ 0 := by
      rw [signMat, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun a _ => by split_ifs <;> norm_num
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, mul_zero] at h1
    exact hS h1.symm
  have hx : (fun b => A.emb τ (x b)) = P *ᵥ X := by
    rw [hXdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hy : (fun b => A.emb τ (y b)) = P *ᵥ Y := by
    rw [hYdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hτ0 : A.emb τ (hermForm Em A.H x y) = star (fun b => A.emb τ (x b)) ⬝ᵥ
      (A.H.map (A.emb τ) *ᵥ fun b => A.emb τ (y b)) := by
    simp [hermForm, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, map_sum, map_mul]
  have hτ : A.emb τ (hermForm Em A.H x y) = star X ⬝ᵥ (signMat N j *ᵥ Y) := by
    rw [hτ0, hx, hy, ← hP, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec (star X) Pᴴ, Matrix.star_mulVec]
  have hτ' : ∑ a, conj (X a) * ((if (a : ℕ) < j then (1 : ℂ) else -1) * Y a) = 0 := by
    have h0 := hτ.symm
    rw [hxy, map_zero] at h0
    simpa [signMat, dotProduct, Matrix.mulVec_diagonal] using h0
  have hsplit : ∑ a, conj (X a) * Y a =
      ∑ a ∈ Finset.univ.filter (fun a : Fin N => ¬ (a : ℕ) < j), 2 * (conj (X a) * Y a) := by
    rw [Finset.sum_filter]
    have : ∑ a, conj (X a) * Y a =
        ∑ a, conj (X a) * Y a - ∑ a, conj (X a) * ((if (a : ℕ) < j then (1 : ℂ) else -1) * Y a) := by
      rw [hτ', sub_zero]
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [hsplit, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun c _ => tailIdx hj c) ?_ ?_ ?_ ?_
  · intro c _
    simp [tailIdx]
  · intro c₁ _ c₂ _ h
    simp only [tailIdx, Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
    exact ⟨⟨a - j, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [tailIdx]; omega)⟩
  · intro c _
    rfl
end GroundTheory.Heights₂.Heights.NineStatements.HermDatum
