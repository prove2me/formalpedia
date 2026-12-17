-- Prove2me | solution 1 for GlobalTheory.Mean4O.CombGen.val_mkAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:41:56.719623+00:00
-- url     : https://prove2.me/submissions/a5cc9c92-13a5-421e-af1e-34eaa9c8e678

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_44.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGram
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAdelicMetricDivisorRelation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CombGen
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F} {σ : F →+* ℂ}
namespace GlobalTheory.Mean4O.CombGen
theorem _root_.solution {x : Y.X} (a : Y.Fn) (ha : UnitAt x a) : (((mkAt a ha : unitsAt x) : Y.Fnˣ) : Y.Fn) = a := rfl
end GlobalTheory.Mean4O.CombGen
