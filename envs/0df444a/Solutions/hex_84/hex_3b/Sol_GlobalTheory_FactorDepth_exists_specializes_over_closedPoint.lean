-- Prove2me | solution 1 for GlobalTheory.FactorDepth.exists_specializes_over_closedPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:46:40.570549+00:00
-- url     : https://prove2.me/submissions/6d7c0b58-378b-43e7-ac76-02360792ac0f

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingPrimeDominanceStatement
import Definitions.hex_84.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteDvrPointLifting
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.FactorDepth
namespace GlobalTheory.FactorDepth
theorem _root_.solution (O : Type) [CommRing O] [IsLocalRing O] (X : Scheme.{0})
    (s : X ⟶ Sp O) [IsProper s] (x : X) : ∃ ξ : X, x ⤳ ξ ∧ s ξ = closedPoint O := by
  have h1 : s x ⤳ closedPoint O := IsLocalRing.specializes_closedPoint _
  obtain ⟨ξ, h2, h3⟩ := s.isClosedMap.specializingMap h1
  exact ⟨ξ, h2, h3⟩
end GlobalTheory.FactorDepth
