-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RS.rankinSelberg_measure_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:43:27.073037+00:00
-- url     : https://prove2.me/submissions/b1a27581-296e-4b6e-8f58-ec91095b9699

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a5.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainIntegralCentralInvariance
import Theorems.hex_45.hex_23.Thm_GlobalTheory_CompanionTheory_RS_exists_unit_one_add_generator
import Theorems.hex_e2.hex_2c.Thm_GlobalTheory_CompanionTheory_RS_fundamental_domain_integral_invariance
import Theorems.hex_8d.hex_4f.Thm_GlobalTheory_CompanionTheory_RS_level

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
open GroundTheory.Global GroundTheory.Automorphic
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RS
theorem _root_.solution : Ad3.R.G1a := by
  intro μ 𝓕 mK 𝓓 h
  exact ⟨level h, exists_unit_one_add_generator, fun T hT => ⟨fun F _ hF => (fundamental_domain_integral_invariance h T hT).1 F hF,
    fun F _ hF => (fundamental_domain_integral_invariance h T hT).2 F hF⟩⟩
end GlobalTheory.CompanionTheory.RS
