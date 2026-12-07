-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GaugeSpan.finite_mulSupport_bnd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:52.53656+00:00
-- url     : https://prove2.me/submissions/15f49005-933f-4aca-b350-64ef726ffa3b

import Mathlib
import Definitions.hex_c2.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GenStable
import Definitions.hex_d3.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteMulSupportBnd
import Theorems.hex_0e.hex_80.Thm_GlobalTheory_CompanionTheory_GaugeSpan_norm_le_one_of_mem
import Theorems.hex_e8.hex_31.Thm_GroundTheory_Automorphic_Reduction_norm_le_one_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaugeSpan
open Ad3 Ad3.GP
namespace GlobalTheory.CompanionTheory.GaugeSpan
theorem _root_.solution (y : FiniteAdeleRing (𝓞 ℚ) ℚ) :
    (Function.mulSupport fun v : Pl => max ‖y v‖ 1).Finite := by
  have h : ∀ᶠ v : Pl in cofinite, max ‖y v‖ 1 = 1 := by
    filter_upwards [y.2] with v hv
    exact max_eq_right (norm_le_one_of_mem hv)
  exact Filter.eventually_cofinite.1 h
end GlobalTheory.CompanionTheory.GaugeSpan
