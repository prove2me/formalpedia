-- Prove2me | solution 1 for CompanionTheory.Member.BlockMatrixNorms.infNorm_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:46:46.738178+00:00
-- url     : https://prove2.me/submissions/85cf1052-a371-41ff-b0e4-128e0191530f

import Mathlib
import Definitions.hex_35.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralRightTranslate
import Definitions.hex_f5.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightOrthogonalSumEmbeddingLeMul
import Theorems.hex_a1.hex_49.Thm_CompanionTheory_Member_BlockMatrixNorms_opNorm_blk
import Theorems.hex_91.hex_21.Thm_CompanionTheory_Member_BlockMatrixNorms_infMat_blk
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk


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
theorem _root_.solution (θ : InfFam D) (V V₁ : HSp D) (τ : D.what₂.Tau) (g : GA D V) (g₁ : GA D V₁) :
    GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.infNorm θ (hsum V V₁) τ (blk V V₁ (g, g₁)) ≤
      max (GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.infNorm θ V τ g) (GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.infNorm θ V₁ τ g₁) := by
  unfold GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.infNorm
  rw [infMat_blk]
  exact opNorm_blk _ _ _
end CompanionTheory.Member.BlockMatrixNorms
