-- Prove2me | solution 1 for GlobalTheory.SphTheta.TorusFirst.liftR_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:33:37.989214+00:00
-- url     : https://prove2.me/submissions/af46e51f-789f-40f1-b1f9-f4418f6fee25

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_c8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumOpTransversal
import Definitions.hex_72.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergQuotientOpSumVacuumCommensurableSelfDuStatement
import Definitions.hex_74.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeisenbergInvariantLinearFormIsotropicVacuStatement
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelFormValueTorusGeneratorFirstGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.TorusFirst
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
theorem solution (c : ResF L) : liftR c ∈ intL L := by
  exact (liftO c).2
