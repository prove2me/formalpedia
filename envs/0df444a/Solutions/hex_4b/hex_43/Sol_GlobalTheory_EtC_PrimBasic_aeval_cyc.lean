-- Prove2me | solution 1 for GlobalTheory.EtC.PrimBasic.aeval_cyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:16:17.217012+00:00
-- url     : https://prove2.me/submissions/8592d429-d069-47d0-930d-c3d12267d0ca

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties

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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PrimBasic
open Polynomial
namespace GlobalTheory.EtC.PrimBasic
theorem _root_.solution {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    aeval x (cyclotomic n ℤ) = eval x (cyclotomic n R) := by
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
end GlobalTheory.EtC.PrimBasic
