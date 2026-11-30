-- Prove2me | solution 1 for GlobalTheory.HTBetti.realPointsToUnitaryGroup_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:54:55.863806+00:00
-- url     : https://prove2.me/submissions/1a14b409-6e4d-452c-b869-bcae1e140a5d

import Mathlib
import Definitions.hex_c6.hex_60.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FinrankPartTrivialMulRel
import Definitions.hex_d5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankGroupCohomologyFunRep
import Definitions.hex_82.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianCongrOfPositiveIndexEq
import Definitions.hex_f9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRealTensorToProdMatrixAlgebrasInfPlaces
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JmMulJm
import Definitions.hex_ef.hex_68.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealPointsToUnitaryGroupVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.LKTrip GlobalTheory.Mt.Adelic ReciprocityTheory.ChartRestriction.DS GlobalTheory.Kg
open scoped TensorProduct Matrix.Norms.L2Operator
open GlobalTheory GlobalTheory.HTBetti
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)
namespace GlobalTheory.HTBetti
theorem _root_.solution (g : G.GR) (v : InfinitePlace G.F) :
    ((realPointsToUnitaryGroup G g : (MatT (InfinitePlace G.F) G.n)ˣ) : MatT (InfinitePlace G.F) G.n) v =
      mat G (normR G g : ℝ ⊗[ℚ] G.C) v := rfl
end GlobalTheory.HTBetti
