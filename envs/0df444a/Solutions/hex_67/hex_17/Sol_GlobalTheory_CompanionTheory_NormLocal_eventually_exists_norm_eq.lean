-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormLocal.eventually_exists_norm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:21:54.238549+00:00
-- url     : https://prove2.me/submissions/8f8e715b-18ba-48c9-9855-9d562894d2a9

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_bb.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormImageNeighbourhoodEventually
import Theorems.hex_aa.hex_cd.Thm_P2M_GlobalTheory_CompanionTheory_NormLocal_isOpenEmbedding_units_val__2bb312dfb8c1
import Theorems.hex_dc.hex_bd.Thm_GlobalTheory_CompanionTheory_NormLocal_isOpenMap_normUnits_of_isOpen_range
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_af.hex_3c.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_isOpen_range_normUnits
import Theorems.hex_13.hex_48.Thm_GroundTheory_LocalField_isOpen_range_normUnits


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormLocal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]
namespace GlobalTheory.CompanionTheory.NormLocal
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)] (t₀ : Eˣ) (T : Set Eˣ), T ∈ 𝓝 t₀ → ∀ᶠ a in 𝓝 (Algebra.norm F (t₀ : E)), ∃ t ∈ T, Algebra.norm F (t : E) = a := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ _ _ _ _ _ t₀ T hT
  have hopen : IsOpenMap (normUnits F E) := isOpenMap_normUnits_of_isOpen_range
    (GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep.isOpen_range_normUnits (K := F) (E := E))
  have hF : IsOpenMap (fun t : Eˣ => ((normUnits F E t : Fˣ) : F)) :=
    isOpenEmbedding_units_val'.isOpenMap.comp hopen
  have hmem := hF.image_mem_nhds hT
  filter_upwards [hmem]
  rintro a ⟨t, ht, rfl⟩
  exact ⟨t, ht, rfl⟩
end GlobalTheory.CompanionTheory.NormLocal
