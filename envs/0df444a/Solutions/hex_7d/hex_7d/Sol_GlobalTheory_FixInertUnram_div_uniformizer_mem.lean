-- Prove2me | solution 1 for GlobalTheory.FixInertUnram.div_uniformizer_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:20:12.035507+00:00
-- url     : https://prove2.me/submissions/d9e37ebe-f1ce-47a9-81e1-1568234bc70a

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_f5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertiaElementRestrictingToFiniteGaloisStatement
import Definitions.hex_7e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaFixedPosValuationDvdUniformiserStatement
import Definitions.hex_61.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaFixedFieldMaximalIdealDvdUniformizer
import Theorems.hex_96.hex_b4.Thm_GlobalTheory_T_exists_inertia_element_restricting_to_finite_galois
import Theorems.hex_9e.hex_a5.Thm_GlobalTheory_T_inertia_fixed_pos_valuation_dvd_uniformiser
import Theorems.hex_50.hex_6c.Thm_P2M_GlobalTheory_FixInertUnram_mem_nonunits_iff__b40c3b01846c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.FixInertUnram
theorem solution : ∀ (R K Ω : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [PerfectField (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K] [Field Ω] [Algebra K Ω]
    [IsSepClosure K Ω] (V : ValuationSubring Ω), IsAbove R K V.toSubring → ∀ π : R, Irreducible π →
    ∀ x : Ω, x ∈ IntermediateField.fixedField (inertia K V) → x ∈ V.nonunits →
      x / algebraMap K Ω (algebraMap R K π) ∈ V := by
  intro R K Ω _ _ _ _ _ _ _ _ _ _ V hV π hπ x hx hxV
  let L : IntermediateField K Ω :=
    (FiniteGaloisIntermediateField.adjoin K ({x} : Set Ω)).toIntermediateField
  have hxL : x ∈ L := FiniteGaloisIntermediateField.subset_adjoin K ({x} : Set Ω) rfl
  let W : ValuationSubring L := V.comap (algebraMap L Ω)
  have hW : IsAbove R K W.toSubring := by
    unfold IsAbove at hV ⊢
    rw [← hV]
    ext y
    rfl
  let y : L := ⟨x, hxL⟩
  have hfix : ∀ τ ∈ inertia K W, τ y = y := by
    intro τ hτ
    obtain ⟨σ, hσ, he⟩ := GlobalTheory.T.exists_inertia_element_restricting_to_finite_galois R K Ω V hV L τ hτ
    apply Subtype.ext
    rw [← he y]
    exact (IntermediateField.mem_fixedField_iff _ _).1 hx σ hσ
  have hyW : y ∈ W.nonunits := by
    rw [mem_nonunits_iff'] at hxV ⊢
    rcases hxV with h | h
    · exact Or.inl (Subtype.ext h)
    · refine Or.inr fun h' => h ?_
      have : ((y⁻¹ : L) : Ω) ∈ V := h'
      simpa using this
  have key := GlobalTheory.T.inertia_fixed_pos_valuation_dvd_uniformiser R K L W hW π hπ y hfix hyW
  have : ((y / algebraMap K L (algebraMap R K π) : L) : Ω) ∈ V := key
  simpa using this
