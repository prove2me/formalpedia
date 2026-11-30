-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__Ur_ext_spec_f408bcdd6fc4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:46:42.839907+00:00
-- url     : https://prove2.me/submissions/a0c444d5-2e9b-4041-a253-e468554812f3

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing
import Theorems.hex_e3.hex_c6.Thm_P2M_Formalism_BasicNotions_Examples__Ur_mem_max_50fcbf5845d8
import Theorems.hex_a3.hex_24.Thm_P2M_Formalism_BasicNotions_Examples__Ur_norm_le_of_integral_69c3103ed369
import Theorems.hex_3d.hex_61.Thm_P2M_Formalism_BasicNotions_Examples__Ur_lifts_of_coeff_f3d752f1dd10
import Theorems.hex_45.hex_80.Thm_P2M_Formalism_BasicNotions_Examples__Ur_isDVR_c36b3450d5fc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)
variable {M} {π : C} (hπ : π ∈ M) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (hD : Disc M π)
variable (M) (ζ : C)
variable {M}
include hπ h0 h1 hD
namespace Formalism.BasicNotions.Examples₂.Ur
theorem _root_.solution [CompleteSpace C] [CharZero C] (hc : IsClosed (M : Set C)) (hζ : IsIntegral M ζ) :
    Module.Finite (ball M) (ball (ext M ζ)) ∧ IsDiscreteValuationRing (ball (ext M ζ)) := by
  have := isDVR hπ h0 h1 hD
  let K := IntermediateField.adjoin M {ζ}
  have : FiniteDimensional M K := IntermediateField.adjoin.finiteDimensional hζ
  let _ : NontriviallyNormedField M := { (inferInstance : NormedField M) with
    non_trivial := ⟨⟨π, hπ⟩⁻¹, by
      show 1 < ‖π⁻¹‖
      rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr h0)).mpr h1⟩ }
  have : CompleteSpace M := hc.completeSpace_coe
  let _ : Algebra (ball (ext M ζ)) K := (toM (ext M ζ)).toAlgebra
  have : IsScalarTower (ball M) (ball (ext M ζ)) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsIntegralClosure (ball (ext M ζ)) (ball M) K := ⟨fun a b h => Subtype.ext (congrArg (fun t : K => (t : C)) h), fun {x} => by
    constructor
    · intro hx
      exact ⟨⟨x, x.2, norm_le_of_integral M (hx.map (K.val.restrictScalars (ball M)))⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      have hs := spectralNorm_unique_field_norm_ext (K := M) (L := K)
        (f := (NormedField.toAbsoluteValue C).comp (algebraMap K C).injective) (fun _ => rfl) (algebraMap _ K y)
      have hi : IsIntegral M (algebraMap _ K y) := Algebra.IsIntegral.isIntegral _
      have hv : spectralValue (minpoly M (algebraMap _ K y)) ≤ 1 := hs.symm.le.trans y.2.2
      obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic
        (lifts_of_coeff M _ ((spectralValue_le_one_iff (minpoly.monic hi)).mp hv)) (minpoly.monic hi)
      exact ⟨q, hqm, by rw [← aeval_def, ← aeval_map_algebraMap M, hq, minpoly.aeval]⟩⟩
  have hfin := IsIntegralClosure.finite (ball M) M K (ball (ext M ζ))
  have hded := IsIntegralClosure.isDedekindDomain (ball M) M K (ball (ext M ζ))
  have hnf : ¬ IsField (ball (ext M ζ)) := fun hf => by
    have hm : (⟨π, le_ext M ζ hπ, h1.le⟩ : ball (ext M ζ)) ∈ maximalIdeal _ := (mem_max _ _).mpr h1
    rw [isField_iff_maximalIdeal_eq.mp hf, Ideal.mem_bot] at hm
    exact h0 (congrArg Subtype.val hm)
  exact ⟨hfin, ((IsDiscreteValuationRing.TFAE _ hnf).out 0 2).mpr hded⟩
end Formalism.BasicNotions.Examples₂.Ur
