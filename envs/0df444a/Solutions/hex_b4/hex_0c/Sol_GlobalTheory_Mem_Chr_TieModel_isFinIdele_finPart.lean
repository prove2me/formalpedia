-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.TieModel.isFinIdele_finPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:21:06.82567+00:00
-- url     : https://prove2.me/submissions/df93e39f-f161-466b-8dd8-7d8716fd28a2

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_36.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_8e.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ReferenceTupleNeBaseTuple
import Theorems.hex_29.hex_8a.Thm_GlobalTheory_Mem_Chr_TieModel_infDiag_fst
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.TieModel
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace GlobalTheory.Mem.Chr.TieModel
theorem _root_.solution {L : Type} [Field L] [NumberField L] (k : Lˣ) : IsFinIdele (finPart k) := by
  intro w
  rw [finPart, ← map_inv, Units.val_mul]
  show algebraMap L w.Completion (k : L) * ((infDiag k⁻¹ : Ideles L) : AdeleRing (𝓞 L) L).1 w = 1
  rw [infDiag_fst, ← map_mul, Units.mul_inv, map_one]
end GlobalTheory.Mem.Chr.TieModel
