-- Prove2me | solution 1 for ModelDimension.Near.exists_left_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:22:44.263576+00:00
-- url     : https://prove2.me/submissions/fabb2917-f0b9-4ead-bad8-ed140f8c5d40

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open Formalism.L2.Pj Filter Topology
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {n r : ℕ}
namespace ModelDimension.Near
theorem _root_.solution {u u' : Matrix (Fin n) (Fin r) V} (hu : Prim u)
    (hc : ∀ i j, u' i j - u i j ∈ IsLocalRing.maximalIdeal V) : ∃ B : Matrix (Fin r) (Fin n) V, B * u' = 1 := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hmax := hπ.maximalIdeal_eq
  have hπm : IsLocalRing.residue V π = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, hmax]
    exact Ideal.mem_span_singleton_self π
  have hinj : LinearMap.ker (Matrix.toLin' (u.map (IsLocalRing.residue V))) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    rw [Matrix.toLin'_apply] at hx
    choose a ha using fun j => IsLocalRing.residue_surjective (x j)
    have hm : ∀ i, u.mulVec a i ∈ IsLocalRing.maximalIdeal V := by
      intro i
      rw [← IsLocalRing.residue_eq_zero_iff, RingHom.map_mulVec]
      have e1 : (⇑(IsLocalRing.residue V) ∘ a) = x := funext ha
      rw [e1]
      exact congrFun hx i
    rw [hmax] at hm
    choose cv hcv using fun i => Ideal.mem_span_singleton'.mp (hm i)
    have hmul : u.mulVec a = π • cv := by
      funext i
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, hcv i]
    obtain ⟨a', ha'⟩ := hu π a cv hπ.ne_zero hmul
    funext j
    rw [← ha j, ha', Pi.smul_apply, smul_eq_mul, map_mul, hπm, zero_mul]
    rfl
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  have hBb : LinearMap.toMatrix' g * u.map (IsLocalRing.residue V) = 1 := by
    have h1 := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h1
  have hsurj : ∀ i j, ∃ b, IsLocalRing.residue V b = LinearMap.toMatrix' g i j :=
    fun i j => IsLocalRing.residue_surjective _
  choose B₁ hB₁ using hsurj
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : Matrix (Fin r) (Fin n) V,
      ∀ i j, IsLocalRing.residue V (B₀ i j) = LinearMap.toMatrix' g i j := ⟨Matrix.of B₁, hB₁⟩
  have hred : (B₀ * u').map (IsLocalRing.residue V) = 1 := by
    rw [Matrix.map_mul]
    have e1 : B₀.map (IsLocalRing.residue V) = LinearMap.toMatrix' g := by
      ext i j
      exact hB₀ i j
    have e2 : u'.map (IsLocalRing.residue V) = u.map (IsLocalRing.residue V) := by
      ext i j
      simp only [Matrix.map_apply]
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      exact hc i j
    rw [e1, e2, hBb]
  have hdet : IsUnit (B₀ * u').det := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, RingHom.map_det]
    have e3 : (IsLocalRing.residue V).mapMatrix (B₀ * u') = 1 := hred
    rw [e3, Matrix.det_one]
    exact one_ne_zero
  refine ⟨(B₀ * u')⁻¹ * B₀, ?_⟩
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
end ModelDimension.Near
