-- Prove2me | solution 1 for GlobalTheory.FrobChainSeries.one_le_norm_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:55:20.224273+00:00
-- url     : https://prove2.me/submissions/3c42dab6-02a4-4720-a39f-183c2a0e3018

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_bc.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompatiblePowerSeriesValue
import Theorems.hex_63.hex_63.Thm_GlobalTheory_LTTilt_norm_OC_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.FrobChainSeries
open Finset
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.LTTilt
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.FrobChainSeries
theorem _root_.solution {c : OC l} (h : IsUnit c) : 1 ≤ ‖(c : ℂ_[l])‖ := by
  obtain ⟨d, hd⟩ := h.exists_right_inv
  have e : ‖(c : ℂ_[l])‖ * ‖(d : ℂ_[l])‖ = 1 := by
    rw [← norm_mul]
    have : (c : ℂ_[l]) * (d : ℂ_[l]) = 1 := congrArg Subtype.val hd
    rw [this, norm_one]
  have hd1 := norm_OC_le_one d
  nlinarith [norm_nonneg (c : ℂ_[l]), norm_nonneg (d : ℂ_[l])]
end GlobalTheory.FrobChainSeries
