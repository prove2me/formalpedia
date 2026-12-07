-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Factorization.Dual.gR_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:05:28.667296+00:00
-- url     : https://prove2.me/submissions/2384fcd4-614e-41b1-a5b7-dc605d960a9f

import Mathlib
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_40.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualProductWhittakerFactor
import Theorems.hex_b8.hex_9f.Thm_GlobalTheory_CompanionTheory_GL2Factorization_Dual_gR_mul
import Theorems.hex_4f.hex_09.Thm_GlobalTheory_CompanionTheory_GL2Factorization_Dual_gR_ti
import Theorems.hex_84.hex_a0.Thm_GlobalTheory_CompanionTheory_GL2Factorization_Dual_real_component_weyl_GL3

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
theorem _root_.solution (g : G3) : GP.gR (w3 * ti g) = GL2LocalData.w3R * GL2LocalData.tinvR (GP.gR g) := by
  rw [gR_mul, real_component_weyl_GL3, gR_ti]
end GlobalTheory.CompanionTheory.GL2Factorization.Dual
