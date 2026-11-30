-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_lineIndex_mulVec_be5987de757d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:46:29.502391+00:00
-- url     : https://prove2.me/submissions/4bdecc92-3b6b-4996-a8f7-139a1d14ff8e

import Mathlib
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
import Theorems.hex_0b.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_linO_injective_b51591c58d8e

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open NumberField Matrix MeasureTheory
open scoped ENNReal ComplexOrder TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
theorem _root_.solution (V : HermSpace E N) (L : Submodule (𝓞 E) (Fin N → E))
    (g : unitaryGroup V) (hg : g ∈ stab V L) (v : Fin N → E) :
    lineIndex L (((g : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) *ᵥ v) = lineIndex L v := by
  set γ : GL (Fin N) E := (g : GL (Fin N) E)
  have h1 : Submodule.span (𝓞 E) {(γ : Matrix (Fin N) (Fin N) E) *ᵥ v} =
      (Submodule.span (𝓞 E) {v}).map (linO γ) := by
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  have h2 : (Submodule.span E {(γ : Matrix (Fin N) (Fin N) E) *ᵥ v}).restrictScalars (𝓞 E) =
      ((Submodule.span E {v}).restrictScalars (𝓞 E)).map (linO γ) := by
    ext u
    simp only [Submodule.restrictScalars_mem, Submodule.mem_span_singleton, Submodule.mem_map]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a • v, ⟨a, rfl⟩, by simp [linO]⟩
    · rintro ⟨w, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, by simp [linO]⟩
  have hL : L.map (linO γ) = L := hg
  have h3 : L ⊓ ((Submodule.span E {v}).restrictScalars (𝓞 E)).map (linO γ) =
      (L ⊓ (Submodule.span E {v}).restrictScalars (𝓞 E)).map (linO γ) := by
    rw [Submodule.map_inf _ (linO_injective γ), hL]
  unfold lineIndex
  rw [h1, h2, h3, Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup,
    AddSubgroup.relIndex_map_map_of_injective _ _ (linO_injective γ)]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
