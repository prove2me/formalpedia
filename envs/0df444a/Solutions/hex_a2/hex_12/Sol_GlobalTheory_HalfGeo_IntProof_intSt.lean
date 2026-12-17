-- Prove2me | solution 1 for GlobalTheory.HalfGeo.IntProof.intSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:35:19.712743+00:00
-- url     : https://prove2.me/submissions/f10e9bca-e354-44d9-a46f-846924a376ef

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_e5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityResult
import Theorems.hex_69.hex_52.Thm_GlobalTheory_HalfGeo_IntProof_intO_eq
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_4d.hex_c5.Thm_GlobalTheory_PadicComplexHost_not_isUnit_p
import Theorems.hex_54.hex_d1.Thm_GlobalTheory_henselianLocalRing_of_valuationRing_of_isAlgClosed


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
open GlobalTheory.HalfGeo
open Formalism.MainNotions.DIV.Cons (intO)
open scoped NNReal
open GlobalTheory GlobalTheory.HalfGeo GlobalTheory.HalfGeo.IntProof
namespace GlobalTheory.HalfGeo.IntProof
theorem _root_.solution : IntSt := by
  intro p _
  rw [intO_eq p]
  haveI : HenselianLocalRing 𝓞_ℂ_[p] := GlobalTheory.henselianLocalRing_of_valuationRing_of_isAlgClosed _ ℂ_[p]
  exact ⟨GlobalTheory.PadicComplexHost.not_isUnit_p p, GlobalTheory.PadicComplexHost.isAdicComplete p, inferInstance,
    PadicComplexInt.integers p, ⟨GlobalTheory.HTLat.padicIntHom p⟩⟩
end GlobalTheory.HalfGeo.IntProof
