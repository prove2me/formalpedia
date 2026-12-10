-- Prove2me | solution 1 for GlobalTheory.SquareDict.AlgSmall.pr_cplxO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T13:48:51.357951+00:00
-- url     : https://prove2.me/submissions/5ba3b0b7-cb3f-45cd-9986-ee4c3651ac98

import Mathlib
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsGridFr
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsConjAdjointPullbackBijection
import Definitions.hex_03.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPolynomialFockThetaVectorOrthogonalBoxProduct
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
import Definitions.hex_23.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawOneSourceOrthogonalSumTargets
import Definitions.hex_3e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSquareProductRouteBEqExternalProduct
import Definitions.hex_b6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallRouteCombinationMulLiftByDegree
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_e7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallRouteDatumMemAlgebraicVectorsGridFrames
import Theorems.hex_1d.hex_a5.Thm_GlobalTheory_SquareDict_AlgSmall_prL_cart
import Theorems.hex_cc.hex_c5.Thm_GlobalTheory_SquareDict_AlgSmall_prR_cart
import Theorems.hex_4c.hex_62.Thm_GlobalTheory_Core_Rk_FockBoxT_mul_cplxO
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.RouteSeesaw GlobalTheory.ChainFr
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.SquareDict GlobalTheory.SquareDict.AlgSmall
open GlobalTheory.FockAdjoint GlobalTheory.PairLift
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
variable {S V : HSp D}
variable {U U' : HSp D} (B : Fr U) (B' : Fr U') (τ : D.what₂.Tau)
namespace GlobalTheory.SquareDict.AlgSmall
theorem _root_.solution {n : ℕ} (s : Matrix (Fin n) (Fin n) ℂ) (z : Matrix (Fin (U.rank + U'.rank)) (Fin n) ℂ) :
    prL U.rank U'.rank * cplxO (m := U.rank + U'.rank) s ((GlobalTheory.SquareComm.frSum B B').cart τ) z =
      cplxO s (B.cart τ) (prL U.rank U'.rank * z) ∧
    prR U.rank U'.rank * cplxO (m := U.rank + U'.rank) s ((GlobalTheory.SquareComm.frSum B B').cart τ) z =
      cplxO s (B'.cart τ) (prR U.rank U'.rank * z) :=
  ⟨GlobalTheory.Core.Rk.FockBoxT.mul_cplxO (prL_cart B B' τ) s z, GlobalTheory.Core.Rk.FockBoxT.mul_cplxO (prR_cart B B' τ) s z⟩
end GlobalTheory.SquareDict.AlgSmall
