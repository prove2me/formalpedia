-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.TieModel.eDt_finPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:10:38.254742+00:00
-- url     : https://prove2.me/submissions/c1ab1e74-1c5a-40ab-b991-7f9b178c58f3

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_36.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_8e.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ReferenceTupleNeBaseTuple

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
theorem _root_.solution (T : DtTied D C) (k : D.host.Eˣ) : T.eDt (finPart k) = T.eDt (diagUnits D.host.E k) := by
  have : T.eDt (infDiag k) = 1 := by
    unfold infDiag
    rw [MonoidHom.finset_prod_apply, map_prod]
    exact Finset.prod_eq_one fun w _ => T.inf w _
  rw [finPart, map_mul, map_inv, this, inv_one, mul_one]
end GlobalTheory.Mem.Chr.TieModel
