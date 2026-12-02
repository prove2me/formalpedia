-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Change.isAdapted_iff_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T17:40:01.062715+00:00
-- url     : https://prove2.me/submissions/92453b6d-7d04-4ece-b8a1-e1d84fec1284

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_da.hex_35.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameChangeUnitary
import Theorems.hex_84.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Change_unitary_of_blocks
import Theorems.hex_ba.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Change_blocks_of_unitary
import Theorems.hex_af.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Change_mul_cinv
import Theorems.hex_bc.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Change_change_isSgU
import Theorems.hex_a5.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Change_inr_eq_zero
import Theorems.hex_3f.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Change_inl_eq_zero
import Theorems.hex_35.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Change_mulVec_inl
import Theorems.hex_ba.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Change_mulVec_inr
import Theorems.hex_04.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Change_mulVec_diag_inl
import Theorems.hex_da.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Change_mulVec_diag_inr
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Change
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Change
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Type) [Fintype Ψ] (j j' n g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (F : UnivFam E Ψ j j' n g Λ) (C : LatEmb F) (R : RiemLat E g Λ) (A A' : Ψ → Matrix (Fin (j + j')) (Sg j j') ℂ), R.form = F.form → C.IsAdapted R A → (∀ τ, (A' τ)ᴴ * C.sgr τ * A' τ = sgI j j') → (C.IsAdapted R A' ↔ ∀ τ, (C.cinv (A τ) τ * A' τ)ᴴ * (C.cinv (A τ) τ * A' τ) = 1) := by
  intro E _ _ _ Ψ _ j j' n g Λ _ _ F C R A A' _ hA hA'
  have hmul : ∀ τ, A τ * (C.cinv (A τ) τ * A' τ) = A' τ := fun τ => by
    rw [← Matrix.mul_assoc, mul_cinv (hA.unit τ), Matrix.one_mul]
  constructor
  · intro hAd τ
    have h21 : (C.cinv (A τ) τ * A' τ).toBlocks₂₁ = 0 := by
      ext i k
      have hw : C.pPart R τ (A τ *ᵥ ((C.cinv (A τ) τ * A' τ) *ᵥ Sum.elim (Pi.single k 1) (0 : Fin j' → ℂ))) = 0 := by
        rw [mulVec_mulVec, hmul]
        exact hAd.ker τ _
      have := inr_eq_zero R hA τ _ hw i
      rwa [mulVec_inl] at this
    have h12 : (C.cinv (A τ) τ * A' τ).toBlocks₁₂ = 0 := by
      ext i k
      have hw : C.pBar R τ (A τ *ᵥ ((C.cinv (A τ) τ * A' τ) *ᵥ Sum.elim (0 : Fin j → ℂ) (Pi.single k 1))) = 0 := by
        rw [mulVec_mulVec, hmul]
        exact hAd.kerBar τ _
      have := inl_eq_zero R hA τ _ hw i
      rwa [mulVec_inr] at this
    exact unitary_of_blocks _ (change_isSgU (hA.unit τ) (hA' τ)) h21 h12
  · intro hu
    have hb := fun τ => blocks_of_unitary _ (change_isSgU (hA.unit τ) (hA' τ)) (hu τ)
    refine ⟨hA', fun τ v => ?_, fun τ v => ?_⟩
    · rw [← hmul τ, ← mulVec_mulVec, mulVec_diag_inl _ (hb τ).1]
      exact hA.ker τ _
    · rw [← hmul τ, ← mulVec_mulVec, mulVec_diag_inr _ (hb τ).2]
      exact hA.kerBar τ _
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Change
