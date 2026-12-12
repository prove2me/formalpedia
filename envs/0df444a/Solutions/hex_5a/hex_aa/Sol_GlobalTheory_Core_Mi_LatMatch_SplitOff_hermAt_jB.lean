-- Prove2me | solution 1 for GlobalTheory.Core.Mi.LatMatch.SplitOff.hermAt_jB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:04:49.672557+00:00
-- url     : https://prove2.me/submissions/c88e861f-f317-4249-896b-0ae2f7645092

import Mathlib
import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_22.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceLatticeCompletion
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitIdealCompletionAtPlaceEqIntegralAdelesAtPlac
import Definitions.hex_3d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoprimeScalingIdealValuationLe
import Definitions.hex_70.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeSplitsOffUnitNormLineAtPlace
import Theorems.hex_66.hex_de.Thm_GlobalTheory_Core_Mi_LatMatch_SplitOff_hermAt_eq
import Theorems.hex_74.hex_de.Thm_GlobalTheory_Core_Mi_LatMatch_SplitOff_hermAt_mulVec
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_89.Thm_GlobalTheory_MixModel_OrthDec_pB_eq
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (latV Moves MonoAt OrthAt PrimAt idAt intAt grpAt colMul Lat SplitPt GoodBF GluedCore IsSumFrame)
open GlobalTheory.SeeSaw (idV dI FI)
open ValuativeRel
open GlobalTheory.Core.Mi.LatMatch
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.LatMatch GlobalTheory.Core.Mi.LatMatch.SplitOff
variable {D : D7}
namespace GlobalTheory.Core.Mi.LatMatch.SplitOff
theorem _root_.solution {S A B : HSp D} (o : OrthDec S A B) (y : Fin S.rank → AE D) (l : Fin B.rank → AE D) :
    GlobalTheory.IwaPlace.hermAt S y (o.jB *ᵥ l) = GlobalTheory.IwaPlace.hermAt B (o.pB *ᵥ y) l := by
  rw [hermAt_mulVec, hermAt_eq, Matrix.mulVec_mulVec, o.pB_eq, ← Matrix.mul_assoc (gA B), gA_mul_giA, Matrix.one_mul]
end GlobalTheory.Core.Mi.LatMatch.SplitOff
