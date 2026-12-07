-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TiArch.tr_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:06.708744+00:00
-- url     : https://prove2.me/submissions/24368a5b-070e-44ab-8b94-de285e70045e

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_65.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchSmoothCompTransposeInv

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiArch
open scoped ContDiff
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.TiArch
theorem _root_.solution (A : ArchMatrix K n) : tr (-A) = -tr A :=
  Matrix.transpose_neg _
end GlobalTheory.CompanionTheory.TiArch
