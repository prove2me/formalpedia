-- Prove2me | solution 1 for GlobalTheory.FinClsLoc.glueL_evalT_inC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:30:59.908461+00:00
-- url     : https://prove2.me/submissions/f5f05525-a122-426e-9c52-9b970e8a652a

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntCZero
import Definitions.hex_6b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalConjTrivializationAtPlaceAwayP
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.AwayOrb GlobalTheory.FinClsLoc
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FinClsLoc
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.FinClsLoc
theorem _root_.solution (G : HTGroup p) (w : AwayP p) (c : G.C) :
    Algebra.TensorProduct.map (AfP.eval w) (AlgHom.id ℚ G.C) (inC G (AfP p) c) =
      inC G (w.1.adicCompletion ℚ) c := by
  show Algebra.TensorProduct.map (AfP.eval w) (AlgHom.id ℚ G.C) ((1 : AfP p) ⊗ₜ c) = (1 : w.1.adicCompletion ℚ) ⊗ₜ c
  rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
end GlobalTheory.FinClsLoc
