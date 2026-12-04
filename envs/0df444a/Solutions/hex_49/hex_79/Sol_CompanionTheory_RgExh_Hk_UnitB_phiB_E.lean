-- Prove2me | solution 1 for CompanionTheory.RgExh.Hk.UnitB.phiB_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:15:41.596151+00:00
-- url     : https://prove2.me/submissions/2585ad93-9f11-4c31-9139-6fe508572890

import Definitions.hex_5f.hex_2b.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_HeckeUnitTensors_OmegaProjectionScalarCharacter
import Definitions.hex_01.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeDualityFactsStatement
import Definitions.hex_c2.hex_67.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_HeckeUnits_Unitarity
import Theorems.hex_1e.hex_00.Thm_CompanionTheory_RgExh_Hk_UnitB_coeY_tensVd
import Theorems.hex_1a.hex_07.Thm_CompanionTheory_RgExh_Hk_UnitPf_Pr_tensE
import Theorems.hex_f6.hex_4c.Thm_CompanionTheory_RgExh_Hk_UnitPf_coeY_injective
import Theorems.hex_20.hex_12.Thm_CompanionTheory_RgExh_Hk_UnitPf_coe_projection_scalar_character
import Theorems.hex_d8.hex_8b.Thm_CompanionTheory_RgExh_Hk_UnitPf_tensE_single
import Theorems.hex_e6.hex_13.Thm_GlobalTheory_CompanionTheory_RgExhHecke_StepCharPf_Rs_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Hk CompanionTheory.RgExh.Hk.UnitB
open Formalism.REAL (qdet GlRel)
open Formalism.QuantumDeterminants (capP)
open CompanionTheory.RgExh CompanionTheory.RgExh.Hk.UnitPf
variable {m : ℕ} {X : GMod (m + 1)} {χ : Fin (m + 1) → ℂ} {s : Fin (m + 1)}
namespace CompanionTheory.RgExh.Hk.UnitB
theorem _root_.solution (hS : ScalChar X χ) (hB : BackStable) (a b : Fin (m + 1)) (v : X.V) :
    phiBk χ s hS hB (X.E a b v) = (back (step X (χ s)) (χ s + 1) (hB (m + 1) _ _)).E a b (phiBk χ s hS hB v) := by
  apply Subtype.ext
  apply coeY_injective (X := X) (χ := χ) (s := s)
  funext c
  change coeY (phi0 χ s hS (X.E a b v)) c =
    coeY (ReciprocityTheory.ChartRestriction.DS.Lap.Capelli.tensVd (step X (χ s)).E a b (phi0 χ s hS v)) c
  rw [coeY_tensVd, coe_projection_scalar_character, coe_projection_scalar_character]
  dsimp only
  by_cases h : c = b
  · subst h
    rw [if_pos rfl, ← Pr_tensE, tensE_single, if_pos rfl, map_add, add_sub_cancel_right]
  · rw [if_neg h, sub_zero, ← Pr_tensE, tensE_single, if_neg (Ne.symm h), add_zero]
end CompanionTheory.RgExh.Hk.UnitB
