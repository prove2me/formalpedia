-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.e6a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:18:37.66431+00:00
-- url     : https://prove2.me/submissions/1769fabe-c1b3-4573-996a-2c45576c2cce

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ca.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartial
import Theorems.hex_a4.hex_fe.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_core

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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
namespace GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
theorem _root_.solution : Loc2 → B0 → A10 → M0 → E4 → E0 → E1 → E2 → UnramifiedEulerProductIntegral := by
  intro h1 hB hA hM h4 h0 hE1 hE2 k N _ hk χ hχ f a hf ha ω φ hω hl μ₁ μ₂ φ₀ hm S hS c hc x h hxh s hs κ
  exact core h1 hB hA hM h4 hE1 hE2 hm (h0 k N hk χ hχ f a hf ha ω φ hω hl μ₁ μ₂ φ₀ hm) hS c hc hxh hs κ
end GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
