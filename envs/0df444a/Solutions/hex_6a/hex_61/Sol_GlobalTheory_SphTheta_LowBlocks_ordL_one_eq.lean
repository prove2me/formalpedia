-- Prove2me | solution 1 for GlobalTheory.SphTheta.LowBlocks.ordL_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:41:54.252079+00:00
-- url     : https://prove2.me/submissions/01f6824e-a071-4378-9722-e5c7fdb5eb49

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_e3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UpperTriangularUnitaryLowerHalfBlockTriangular
import Theorems.hex_5c.hex_bc.Thm_Formalism_UG_P_fIwasawa_ordL_unit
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
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.LowBlocks
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
theorem solution : Formalism.UG.ordL (1 : L) = 0 := by
  exact Formalism.UG.P.fIwasawa_ordL_unit 1 1 (by simp) (by simp) (by simp)
