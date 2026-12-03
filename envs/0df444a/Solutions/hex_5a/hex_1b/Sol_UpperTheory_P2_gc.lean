-- Prove2me | solution 1 for UpperTheory.P2.gc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T03:54:02.141216+00:00
-- url     : https://prove2.me/submissions/91663b41-48d3-4947-8bd7-b121809e6f31

import Definitions.hex_29.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingExistsUniqueAdditiveExact
import Definitions.hex_7f.hex_44.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingCupPullback
import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupHypercohomologyPullbackStatement
import Definitions.hex_b3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductGradedCommStatement
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupUnitAndPrimitiveRootClassesStatement
import Definitions.hex_13.hex_06.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoCore
import Theorems.hex_17.hex_66.Thm_UpperTheory_P2_cast_smul
import Theorems.hex_36.hex_72.Thm_UpperTheory_P2_cast_cast
import Theorems.hex_9b.hex_5c.Thm_UpperTheory_P2_cast_self
import Theorems.hex_29.hex_6f.Thm_GlobalTheory_T_tateTwistCupProduct_graded_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
open UpperTheory UpperTheory.P2
variable {q : ℕ} [NeZero q]
namespace UpperTheory.P2
theorem _root_.solution {E : Spc} {n m i j : ℤ} (a : Ht q E n i) (b : Ht q E m j) (hn : n + m = m + n) (hi : i + j = j + i) :
    (cup q a b).cast hn hi = (n * m).negOnePow • cup q b a := by
  rw [GlobalTheory.T.tateTwistCupProduct_graded_comm q E a b, cast_smul, cast_cast, cast_self]
end UpperTheory.P2
