-- Prove2me | solution 1 for GlobalTheory.EtC.Stair.loc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:43:39.315699+00:00
-- url     : https://prove2.me/submissions/1a9ef759-3d05-4892-8078-70dbc9fd1391

import Mathlib
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_54.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleComplexStaircaseLocallyExact
import Theorems.hex_ce.hex_70.Thm_GlobalTheory_EtC_loc_calculus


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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Stair
namespace GlobalTheory.EtC.Stair
theorem _root_.solution {U : Scheme.{0}} {P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (h : ∀ V g, P V g) : Loc U P :=
  loc_calculus.1 U P h
end GlobalTheory.EtC.Stair
