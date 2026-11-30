-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.integral_eq_zero_of_isEmpty_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:52:35.473906+00:00
-- url     : https://prove2.me/submissions/c1f18a7d-ec4d-45ff-8ef7-4104776b7aff

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_1e.hex_f1.Thm_GroundTheory_Automorphic_SchurOrthogonality_isInvInvariant_of_isMulRightInvariant
import Theorems.hex_4a.hex_af.Thm_GroundTheory_Automorphic_SchurOrthogonality_pairing_add_left
import Theorems.hex_87.hex_dc.Thm_GroundTheory_Automorphic_SchurOrthogonality_pairing_smul_left
import Theorems.hex_30.hex_cb.Thm_GroundTheory_Automorphic_SchurOrthogonality_pairing_add_right
import Theorems.hex_8e.hex_42.Thm_GroundTheory_Automorphic_SchurOrthogonality_pairing_smul_right
import Theorems.hex_91.hex_82.Thm_GroundTheory_Automorphic_SchurOrthogonality_pairing_apply_left
import Theorems.hex_96.hex_47.Thm_GroundTheory_Automorphic_SchurOrthogonality_eq_zero_of_intertwining

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution (hπ : IsAdmissible π) (hσ : IsAdmissible σ)
    [π.IsIrreducible] [σ.IsIrreducible] (hπ2 : IsSquareIntegrable Z ν π)
    (hσ2 : IsSquareIntegrable Z ν σ) (hc : SameCentralCharacter Z π σ)
    (hne : IsEmpty (π.Equiv σ)) (v : V) (φ : smoothVectors (Representation.dual π)) (w : W)
    (ψ : smoothVectors (Representation.dual σ)) :
    ∫ q : G ⧸ Z, (φ : Module.Dual ℂ V) (π q.out v) * (ψ : Module.Dual ℂ W) (σ q.out⁻¹ w) ∂ν =
      0 := by
  have := isInvInvariant_of_isMulRightInvariant Z ν
  let T : V →ₗ[ℂ] Module.Dual ℂ (smoothVectors (Representation.dual σ)) :=
    LinearMap.mk₂ ℂ (fun v ψ => pairing Z ν π σ v φ w ψ)
      (fun v₁ v₂ ψ => pairing_add_left hπ2 hσ2 hc hπ.1 hσ.1 v₁ v₂ φ w ψ)
      (fun c v ψ => by rw [smul_eq_mul]; exact pairing_smul_left c v φ w ψ)
      (fun v ψ₁ ψ₂ => pairing_add_right hπ2 hσ2 hc hπ.1 hσ.1 v φ w ψ₁ ψ₂)
      (fun c v ψ => by rw [smul_eq_mul]; exact pairing_smul_right c v φ w ψ)
  have hT : ∀ h v ψ, T (π h v) ψ = T v (contragredient σ h⁻¹ ψ) :=
    fun h v ψ => pairing_apply_left hc h v φ w ψ
  exact eq_zero_of_intertwining hπ.1 hσ hne T hT v ψ
end GroundTheory.Automorphic.SchurOrthogonality
