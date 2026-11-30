-- Prove2me | solution 1 for GlobalTheory.PDA.PDPoly.algebraMap_mem_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:53:51.181048+00:00
-- url     : https://prove2.me/submissions/7e7aed12-038b-48d1-97c0-49d55f73fff4

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] PDPoly.ring PDPoly.alg
set_option autoImplicit false
open DividedPowers
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] _root_.GlobalTheory.PDA.PDPoly.ring
  _root_.GlobalTheory.PDA.PDPoly.alg
namespace GlobalTheory.PDA
namespace _root_.GlobalTheory.PDA.PDPoly
theorem _root_.solution (Q : _root_.GlobalTheory.PDA.PDPoly B)
    {a : B} (ha : a ∈ J) :
    algebraMap B Q.P a ∈ Q.ext J :=
  Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha)
end _root_.GlobalTheory.PDA.PDPoly
end GlobalTheory.PDA
