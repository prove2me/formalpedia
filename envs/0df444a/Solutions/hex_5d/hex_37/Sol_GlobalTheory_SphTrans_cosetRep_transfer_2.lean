-- Prove2me | solution 2 for GlobalTheory.SphTrans.cosetRep_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:45:18.672125+00:00
-- url     : https://prove2.me/submissions/bf99f053-c00d-45e0-b0a5-3096455e1730

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_5c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentPreservesLatticeHat
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_b6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchingLatticesMatchesSphericalOps
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
open GlobalTheory GlobalTheory.SphTrans
open GlobalTheory.HeckeTrans
variable {D : D7} {V V' : HSp D}
namespace GlobalTheory.SphTrans
theorem _root_.solution (Φ : GfC V ≃* GfC V') {K : Set (GA D V)} {K' : Set (GA D V')} (hK : ∀ k ∈ K, k ∈ GfC V)
    (hK' : ∀ k ∈ K', k ∈ GfC V') (hKK : ∀ k : GfC V, (k : GA D V) ∈ K ↔ (Φ k : GA D V') ∈ K')
    {R : Finset (GA D V)} {R' : Finset (GA D V')} (hR' : ∀ k ∈ R', k ∈ GfC V')
    (hRR : ∀ k : GfC V, (k : GA D V) ∈ R ↔ (Φ k : GA D V') ∈ R') (α : GfC V) (h : IsCosetRep V K α R) :
    IsCosetRep V' K' (Φ α) R' := by
  obtain ⟨ha, hb⟩ := h
  constructor
  · intro γ' hγ'
    refine ⟨hR' _ hγ', ?_⟩
    obtain ⟨γ, hγ⟩ := Φ.surjective ⟨γ', hR' _ hγ'⟩
    obtain rfl : γ' = (Φ γ : GA D V') := by rw [hγ]
    obtain ⟨-, k₁, h₁, k₂, h₂, e⟩ := ha _ ((hRR γ).2 hγ')
    refine ⟨_, (hKK ⟨k₁, hK _ h₁⟩).1 h₁, _, (hKK ⟨k₂, hK _ h₂⟩).1 h₂, ?_⟩
    have e' : γ = ⟨k₁, hK _ h₁⟩ * α * ⟨k₂, hK _ h₂⟩ := Subtype.ext e
    rw [e', map_mul, map_mul]
    rfl
  · rintro x ⟨k₁', h₁, k₂', h₂, rfl⟩
    obtain ⟨k₁, e₁⟩ := Φ.surjective ⟨k₁', hK' _ h₁⟩
    obtain rfl : k₁' = (Φ k₁ : GA D V') := by rw [e₁]
    obtain ⟨k₂, e₂⟩ := Φ.surjective ⟨k₂', hK' _ h₂⟩
    obtain rfl : k₂' = (Φ k₂ : GA D V') := by rw [e₂]
    obtain ⟨γ, ⟨hγ, hx⟩, hu⟩ := hb _ ⟨_, (hKK k₁).2 h₁, _, (hKK k₂).2 h₂, rfl⟩
    have key : ∀ g : GfC V, ((g : GA D V)⁻¹ * (k₁ * α * k₂) ∈ K) ↔
        ((Φ g : GA D V')⁻¹ * (Φ k₁ * Φ α * Φ k₂) ∈ K') := fun g => by
      have := hKK (g⁻¹ * (k₁ * α * k₂))
      rw [map_mul, map_mul, map_mul, map_inv] at this
      exact this
    refine ⟨Φ ⟨γ, (ha γ hγ).1⟩, ⟨(hRR ⟨γ, _⟩).1 hγ, (key ⟨γ, _⟩).1 hx⟩, ?_⟩
    rintro γ' ⟨h3, h4⟩
    obtain ⟨g, e₃⟩ := Φ.surjective ⟨γ', hR' _ h3⟩
    obtain rfl : γ' = (Φ g : GA D V') := by rw [e₃]
    have : g = ⟨γ, (ha γ hγ).1⟩ := Subtype.ext (hu g ⟨(hRR g).2 h3, (key g).2 h4⟩)
    rw [this]
end GlobalTheory.SphTrans
