-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Dict.AdaptedLen.perExt_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T17:36:52.951513+00:00
-- url     : https://prove2.me/submissions/37cc3f48-3261-4c9f-acc1-fde00e608b2f

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_76.hex_25.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormSqEqAdaptedFrameSum
import Theorems.hex_3d.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_AdaptedLen_mul_cinv
import Theorems.hex_c3.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_AdaptedLen_perExt_single_tw
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.AdaptedLen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] {j j' n g : ℕ} {Λ : Type}
  [AddCommGroup Λ] [Module (𝓞 E) Λ] {F : UnivFam E Ψ j j' n g Λ} (C : LatEmb F) (R : RiemLat E g Λ)
  {A : Ψ → Matrix (Fin (j + j')) (Sg j j') ℂ}
variable {C R}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict.AdaptedLen
theorem _root_.solution (h : C.IsAdapted R A) (y : Ψ → Fin (j + j') → ℂ) :
    C.perExt R (fun τ => A τ *ᵥ tw (C.cinv (A τ) τ *ᵥ y τ)) = Complex.I • C.perExt R y := by
  classical
  have hs : ∀ u : Ψ → Fin (j + j') → ℂ, u = ∑ τ, Pi.single τ (u τ) := fun u => (Finset.univ_sum_single u).symm
  conv_lhs => rw [hs (fun τ => A τ *ᵥ tw (C.cinv (A τ) τ *ᵥ y τ))]
  conv_rhs => rw [hs y]
  rw [map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [perExt_single_tw h]
  have : A τ *ᵥ (C.cinv (A τ) τ *ᵥ y τ) = y τ := by
    rw [mulVec_mulVec, mul_cinv h, one_mulVec]
  rw [this]
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict.AdaptedLen
