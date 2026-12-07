-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckePartial.rootNumber_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:39:55.841431+00:00
-- url     : https://prove2.me/submissions/e4511099-bcdc-4079-a0af-f9588146f3a0

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalFunctionalEquationH1
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_c7.hex_a7.Thm_GroundTheory_Automorphic_GodementSection_continuous_localChar
import Theorems.hex_dc.hex_df.Thm_GroundTheory_Global_HeckeCharacter_finiteFourier_mul_eq_finprod_localEpsilon
import Theorems.hex_d1.hex_1b.Thm_GroundTheory_Global_HeckeCharacter_toFractionalIdeal_conductorDifferentIdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar partialLFunction coe_localChar continuous_localChar)
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckePartial
namespace GlobalTheory.CompanionTheory.HeckePartial
theorem _root_.solution (c : HeckeCharacter ℚ) :
    c.rootNumber = (∏ w, (-Complex.I) ^ (c.infiniteWeight w).natAbs) *
      ∏ᶠ v, localEpsilon (localChar c v) (localAdelicChar ℚ v) (1 / 2) := by
  rw [HeckeCharacter.rootNumber, HeckeCharacter.fourierConst,
    ← c.finiteFourier_mul_eq_finprod_localEpsilon c.toFractionalIdeal_conductorDifferentIdele]
  ring
end GlobalTheory.CompanionTheory.HeckePartial
