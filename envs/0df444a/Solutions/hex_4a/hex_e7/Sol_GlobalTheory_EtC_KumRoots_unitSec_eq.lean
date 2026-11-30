-- Prove2me | solution 1 for GlobalTheory.EtC.KumRoots.unitSec_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:50:50.895147+00:00
-- url     : https://prove2.me/submissions/d40f7b44-bfe1-4fda-a1f8-bbc37a27a80f

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6e.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleLocalRootOfUnitOfKummer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KumRoots
namespace GlobalTheory.EtC.KumRoots
theorem _root_.solution {U : Scheme.{0}} (u : (Γ(U, ⊤))ˣ) :
    unitSec u = ((toSheafify Scheme.etaleTopology unitsP).app (op U)).hom (ULift.up (Additive.ofMul u)) := rfl
end GlobalTheory.EtC.KumRoots
