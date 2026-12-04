-- Prove2me | solution 1 for GlobalTheory.FunObj.StdDatum.cosetVec_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:50:40.99364+00:00
-- url     : https://prove2.me/submissions/7172749c-3c42-4ff0-b571-efa620329d1e

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FunObj.SqNum
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.StdDatum
variable (D : D7)
variable {D}
namespace GlobalTheory.FunObj.StdDatum
theorem _root_.solution {δ t0 : ℂ} {Q : ℕ} (P : Pair D ⊤ δ t0 Q) (𝔪 : Ideal (𝓞 D.host.E)) (o : ℕ) :
    cosetVec P 𝔪 o = cosetV D δ 𝔪 o P.a P.d P.e0 := rfl
end GlobalTheory.FunObj.StdDatum
