-- Prove2me | solution 1 for GlobalTheory.JacLineSplit.Eigen.firstBlockScalar_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:33:19.052418+00:00
-- url     : https://prove2.me/submissions/1c2bf6e8-0fc4-4eb6-b939-31284e766f13

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterLeviBlockExists
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_5a.hex_91.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LineCellScalars
import Theorems.hex_4e.hex_9d.Thm_GlobalTheory_JacLineSplit_Eigen_comm_of_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
noncomputable section
open GlobalTheory GlobalTheory.JacLineSplit GlobalTheory.JacLineSplit.Eigen
open GlobalTheory.LeviBlockExponentLocal GlobalTheory.SplitWeil
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k}
namespace GlobalTheory.JacLineSplit.Eigen
theorem _root_.solution (N : ℕ) (x : kˣ) (y : Levi k (fun j : Fin 3 => Fin (tripSizes 1 (N - 2) N j))) :
    y * firstBlockScalar k N x = firstBlockScalar k N x * y :=
  comm_of_scalar _ _ (firstBlockScalar_apply N x) y
end GlobalTheory.JacLineSplit.Eigen
