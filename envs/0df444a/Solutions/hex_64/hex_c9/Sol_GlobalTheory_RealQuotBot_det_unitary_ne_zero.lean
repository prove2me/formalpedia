-- Prove2me | solution 1 for GlobalTheory.RealQuotBot.det_unitary_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:01:28.307079+00:00
-- url     : https://prove2.me/submissions/f7a37a6a-8ee8-4f29-82ee-20b837d84817

import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrientedPairFockMapsLieEquivariant
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpDiv
import Definitions.hex_2a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalHermitianFrameSignsPosOfDefiniteStatement
import Definitions.hex_c1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleWeightNaturalStatement
import Definitions.hex_8c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnSubstitutionUnitaryOfKillsLieCoinvariantsStatement
import Definitions.hex_48.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomRowTransportContragredientStatement
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrientedPairFockMapsLieEquivariant
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpDiv
import Definitions.hex_2a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalHermitianFrameSignsPosOfDefiniteStatement
import Definitions.hex_c1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleWeightNaturalStatement
import Definitions.hex_8c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnSubstitutionUnitaryOfKillsLieCoinvariantsStatement
import Definitions.hex_48.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomRowTransportContragredientStatement
import Definitions.hex_b0.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainFrameSignatureData
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
namespace GlobalTheory.RealQuotBot
theorem _root_.solution {n : ℕ} (g : Matrix.unitaryGroup (Fin n) ℂ) :
    (g : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.1 g.2)
  rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at h1
  exact zero_ne_one h1
end GlobalTheory.RealQuotBot
