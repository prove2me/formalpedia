-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Factorization.Dual.finAt_ti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:33:37.362183+00:00
-- url     : https://prove2.me/submissions/8d0d1468-39b3-4bf7-b1a7-888a67b0a865

import Mathlib
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_40.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualProductWhittakerFactor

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
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.Dual
namespace GlobalTheory.CompanionTheory.GL2Factorization.Dual
theorem _root_.solution {n : ℕ} (v : Pl) (g : GL (Fin n) 𝔸[ℚ]) :
    finAt v (ti g) = GL2LocalData.tinv (finAt v g) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  have h := congrArg (fun x : GL (Fin n) (Qv v) => x.val j i) (Reduction.finAt_inv v g)
  exact h
end GlobalTheory.CompanionTheory.GL2Factorization.Dual
