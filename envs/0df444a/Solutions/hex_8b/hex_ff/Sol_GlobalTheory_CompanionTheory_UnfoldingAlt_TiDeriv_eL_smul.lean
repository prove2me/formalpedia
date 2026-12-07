-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv.eL_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:29.371285+00:00
-- url     : https://prove2.me/submissions/23841e95-c578-4064-95cb-c3cd47bd97c4

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_cf.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionCompTransposeInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv
theorem _root_.solution (i j : Fin 3) (t : ℝ) :
    (((-t) • eL j i : archLie ℚ 3) : ArchMatrix ℚ 3) = archT (-((t • eL i j : archLie ℚ 3) : ArchMatrix ℚ 3)) := by
  change (-t) • (Matrix.single j i 1 : Matrix (Fin 3) (Fin 3) (mixedEmbedding.mixedSpace ℚ)) =
    Matrix.transpose (-(t • (Matrix.single i j 1 : Matrix (Fin 3) (Fin 3) (mixedEmbedding.mixedSpace ℚ))))
  rw [Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_single, neg_smul]
end GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv
