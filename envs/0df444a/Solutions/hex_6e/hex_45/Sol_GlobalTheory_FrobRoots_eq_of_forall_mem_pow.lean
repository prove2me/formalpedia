-- Prove2me | solution 1 for GlobalTheory.FrobRoots.eq_of_forall_mem_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:55:25.050324+00:00
-- url     : https://prove2.me/submissions/318dac6a-6026-41f7-aff8-67194a7a9a7b

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_07.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfTiltCompatibleSequence
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_LTTilt_mem_span_iff_norm
import Theorems.hex_39.hex_a2.Thm_GlobalTheory_LTTilt_norm_lt_one_of_not_isUnit
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open GlobalTheory GlobalTheory.FrobRoots
open Ideal
open Formalism.BasicNotions
namespace GlobalTheory.FrobRoots
theorem _root_.solution {l : ℕ} [Fact l.Prime] {P a b : OC l} (hP : ¬ IsUnit P)
    (h : ∀ k, a - b ∈ (Ideal.span {P}) ^ (k + 1)) : a = b := by
  have hP1 := GlobalTheory.LTTilt.norm_lt_one_of_not_isUnit P hP
  have hk : ∀ k, ‖((a - b : OC l) : ℂ_[l])‖ ≤ ‖(P : ℂ_[l])‖ ^ (k + 1) := by
    intro k
    have := h k
    rw [Ideal.span_singleton_pow, GlobalTheory.LTTilt.mem_span_iff_norm, SubmonoidClass.coe_pow, norm_pow] at this
    exact this
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hP1).comp (Filter.tendsto_add_atTop_nat 1)
  have h0 := ge_of_tendsto' hlim fun k => hk k
  have h2 : ((a - b : OC l) : ℂ_[l]) = 0 := norm_le_zero_iff.1 h0
  have h3 : a - b = 0 := Subtype.ext h2
  exact sub_eq_zero.1 h3
end GlobalTheory.FrobRoots
