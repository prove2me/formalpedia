-- Prove2me | solution 1 for PositivityTheory.Xgn.ModelPushforward.ffield_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:31:36.68642+00:00
-- url     : https://prove2.me/submissions/de8d6690-f8da-4fbd-b6f6-af9744b6d683

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_4e.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpVerticalFibre
import Definitions.hex_85.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_5a.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericDimGe
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_de.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PSemilocalFiniteRank
import Definitions.hex_14.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectionFormulaDegree
import Definitions.hex_0d.hex_25.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSDivcyclehomloc
import Definitions.hex_7e.hex_1d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ModelPushforwardFibreDegree
import Theorems.hex_25.hex_5d.Thm_PositivityTheory_Xgn_ModelPushforward_mem_ffield
import Theorems.hex_d1.hex_36.Thm_PositivityTheory_Xgn_ModelPushforward_div_mem_ffield
import Theorems.hex_f2.hex_0b.Thm_PositivityTheory_Xgn_ModelPushforward_dehom_eq
import Theorems.hex_aa.hex_7e.Thm_PositivityTheory_Xgn_ModelPushforward_homX
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ModelPushforward
noncomputable section
variable {R : Type} [CommRing R] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {L : Type} [Field L]
  {φ : MRing ι R →+* L} {𝒲 : Set (Ideal (MRing ι R))} {P : Ideal (MRing ι R)}
namespace PositivityTheory.Xgn.ModelPushforward
theorem _root_.solution {O : Type} [CommRing O] [Algebra O L] (y : (Σ k, ι k) → L)
    (hy : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) :
    ffield (aeval y : MRing ι O →ₐ[O] L).toRingHom = fnField O y := by
  set φ := (aeval y : MRing ι O →ₐ[O] L).toRingHom
  have hX : ∀ v, φ (X v) = y v := fun v => aeval_X y v
  have hC : ∀ a, φ (C a) = algebraMap O L a := fun a => aeval_C y a
  apply le_antisymm
  · choose c hc using hy
    have hc' : ∀ k, φ (X ⟨k, c k⟩) ≠ 0 := fun k => by rw [hX]; exact hc k
    have hd : ∀ p, dehom φ c p ∈ fnField O y := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [dehom, eval₂Hom_C, RingHom.comp_apply, hC]
        exact Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p v hp =>
        rw [map_mul]
        refine mul_mem hp ?_
        rw [dehom, eval₂Hom_X', hX, hX]
        exact Subfield.subset_closure (Or.inr ⟨⟨v.1, v.2, c v.1⟩, rfl⟩)
    intro x hx
    obtain ⟨F, G, h⟩ := mem_ffield.mp hx
    obtain ⟨b, hF, hG⟩ := h.hom
    have hmon : φ (powMonomial b c) ≠ 0 := by
      simp only [powMonomial, map_prod, map_pow]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc' k)
    rw [h.eq, ← div_div_div_cancel_right₀ hmon, ← dehom_eq hc' hF, ← dehom_eq hc' hG]
    exact div_mem (hd F) (hd G)
  · unfold fnField
    rw [Subfield.closure_le]
    rintro x (⟨a, rfl⟩ | ⟨q, rfl⟩)
    · rw [← hC]
      exact (rep_C (φ := φ) (𝒲 := ∅) (by simp) a).mem
    · dsimp only
      rw [← hX, ← hX]
      exact div_mem_ffield (homX ⟨q.1, q.2.1⟩) (homX ⟨q.1, q.2.2⟩)
end PositivityTheory.Xgn.ModelPushforward
