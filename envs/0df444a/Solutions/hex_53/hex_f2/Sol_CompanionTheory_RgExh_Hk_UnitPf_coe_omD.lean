-- Prove2me | solution 1 for CompanionTheory.RgExh.Hk.UnitPf.coe_omD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:03:03.631238+00:00
-- url     : https://prove2.me/submissions/4226c54c-8151-4cac-a996-e4b82d3fd354

import Definitions.hex_e0.hex_52.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_HeckeUnitTensors_RightCasimirMemSubmodule
import Definitions.hex_5f.hex_2b.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_HeckeUnitTensors_OmegaProjectionScalarCharacter
import Theorems.hex_c4.hex_f4.Thm_CompanionTheory_RgExh_Hk_UnitPf_toS_neg
import Theorems.hex_05.hex_de.Thm_CompanionTheory_RgExh_Hk_UnitPf_toS_sum
import Theorems.hex_41.hex_8d.Thm_CompanionTheory_RgExh_Hk_UnitPf_toS_E
import Theorems.hex_54.hex_86.Thm_CompanionTheory_RgExh_Hk_UnitPf_right_casimir_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Hk CompanionTheory.RgExh.Hk.UnitPf
open Formalism.REAL (qdet GlRel)
open Formalism.QuantumDeterminants (capP)
open CompanionTheory.RgExh
variable {m : ℕ} {X : GMod (m + 1)} {χ : Fin (m + 1) → ℂ} {s : Fin (m + 1)}
namespace CompanionTheory.RgExh.Hk.UnitPf
theorem _root_.solution (G : Fin (m + 1) → (step X (χ s)).V) :
    coeY (omD (step X (χ s)) G) = y2 X (coeY G) := by
  funext a
  rw [right_casimir_apply]
  have h : omD (step X (χ s)) G a = -∑ c, (step X (χ s)).E a c (G c) := by
    simp [omD, ReciprocityTheory.ChartRestriction.DS.Lap.Capelli.eeVd, LinearMap.pi_apply, LinearMap.sum_apply]
  show ((toS X χ s (omD (step X (χ s)) G a) : ↥(stepSub X (χ s))) : Fin (m + 1) → X.V) = _
  rw [h, toS_neg, toS_sum, Submodule.coe_neg, Submodule.coe_sum]
  simp only [toS_E]
  rfl
end CompanionTheory.RgExh.Hk.UnitPf
