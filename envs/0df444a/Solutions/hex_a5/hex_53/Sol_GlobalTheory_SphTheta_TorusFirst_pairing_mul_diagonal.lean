-- Prove2me | solution 1 for GlobalTheory.SphTheta.TorusFirst.pairing_mul_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:39:17.425504+00:00
-- url     : https://prove2.me/submissions/d93a7d94-28cf-45b8-8da0-8aa0d50c228f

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
theorem solution {σ : L →+* L} {δ : L} {ψ : AddChar L ℂ} {n n' : ℕ} (d : Fin n → L)
    (hd : ∀ j, d j * σ (d j.rev) = 1) (x y : Matrix (Fin n') (Fin n) L) :
    pairing σ δ ψ (x * diagonal d) (y * diagonal d) = pairing σ δ ψ x y := by
  have : ∀ i j, (x * diagonal d) i j * σ ((y * diagonal d) i.rev j.rev) = x i j * σ (y i.rev j.rev) := by
    intro i j
    rw [mul_diagonal, mul_diagonal, map_mul]
    calc x i j * d j * (σ (y i.rev j.rev) * σ (d j.rev)) = x i j * σ (y i.rev j.rev) * (d j * σ (d j.rev)) := by ring
      _ = _ := by rw [hd, mul_one]
  simp only [pairing, this]
