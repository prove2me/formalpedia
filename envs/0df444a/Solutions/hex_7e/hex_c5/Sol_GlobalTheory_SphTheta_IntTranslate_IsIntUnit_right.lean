-- Prove2me | solution 1 for GlobalTheory.SphTheta.IntTranslate.IsIntUnit.right
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:04:23.950939+00:00
-- url     : https://prove2.me/submissions/8c431bfc-2936-421b-9a13-a2d9aa512bd3

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_29.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSymmetricElementaryDivisorsUnitary
import Definitions.hex_f2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumDiagOrderEqOfIntegralTranslateIndicatorRelati
import Theorems.hex_32.hex_31.Thm_GlobalTheory_SphTheta_IntTranslate_int_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.IntTranslate
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {m : ℕ}
theorem solution {g : GL (Fin m) L} (hg : IsIntUnit g) (X : Matrix (Fin m) (Fin m) L) :
    X * g.1 ∈ intMat L (Fin m) (Fin m) ↔ X ∈ intMat L (Fin m) (Fin m) := by
  unfold IsIntUnit at hg
  constructor
  · intro h
    have e : X = (X * g.1) * (g⁻¹).1 := by rw [mul_assoc, Units.mul_inv, mul_one]
    rw [e]
    exact int_mul h hg.2
  · intro h
    exact int_mul h hg.1
