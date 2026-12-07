-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Factorization.Dual.gR_ti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:08:36.405757+00:00
-- url     : https://prove2.me/submissions/6b4a35c1-9029-4aea-badb-f5d842256c61

import Mathlib
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_40.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualProductWhittakerFactor
import Theorems.hex_20.hex_11.Thm_GlobalTheory_CompanionTheory_GL2Factorization_Dual_gR_inv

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
theorem _root_.solution (g : G3) : GP.gR (ti g) = GL2LocalData.tinvR (GP.gR g) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  change (GP.gR (ti g)).val i j = ((GP.gR g)⁻¹ : GL (Fin 3) ℝ).val j i
  rw [← gR_inv]
  rfl
end GlobalTheory.CompanionTheory.GL2Factorization.Dual
