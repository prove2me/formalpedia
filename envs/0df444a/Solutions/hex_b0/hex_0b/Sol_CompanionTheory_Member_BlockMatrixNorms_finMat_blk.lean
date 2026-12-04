-- Prove2me | solution 1 for CompanionTheory.Member.BlockMatrixNorms.finMat_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:02:46.724772+00:00
-- url     : https://prove2.me/submissions/b8db5303-0521-4fcb-ac8c-75d0ef037001

import Mathlib
import Definitions.hex_35.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralRightTranslate
import Definitions.hex_f5.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightOrthogonalSumEmbeddingLeMul
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints GlobalTheory.SquareComm
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open CompanionTheory CompanionTheory.Member CompanionTheory.Member.BlockMatrixNorms
variable {D : D7}
namespace CompanionTheory.Member.BlockMatrixNorms
theorem _root_.solution (V V₁ : HSp D) (g : GA D V) (g₁ : GA D V₁) :
    finMat D.sp.cm.sig (hsum V V₁).gram (blk V V₁ (g, g₁)) =
      GlobalTheory.Doubling.blkMat finSumFinEquiv (finMat D.sp.cm.sig V.gram g) (finMat D.sp.cm.sig V₁.gram g₁) :=
  blkMat_map finSumFinEquiv _ (map_zero _) (Formalism.L2.Theta.mt V g) (Formalism.L2.Theta.mt V₁ g₁)
end CompanionTheory.Member.BlockMatrixNorms
