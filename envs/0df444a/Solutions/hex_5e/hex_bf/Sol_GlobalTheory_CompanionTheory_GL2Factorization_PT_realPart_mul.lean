-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Factorization.PT.realPart_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:33:34.352551+00:00
-- url     : https://prove2.me/submissions/1339448c-9760-4fa8-9dca-bdd4ed911109

import Mathlib
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_47.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizationPureIntegrand
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.PT
namespace GlobalTheory.CompanionTheory.GL2Factorization.PT
theorem _root_.solution (x y : G2) : GroundTheory.Automorphic.GL2Classical.realPart (x * y) =
    GroundTheory.Automorphic.GL2Classical.realPart x * GroundTheory.Automorphic.GL2Classical.realPart y := by
  have h : (AdelicGLn.prodEquiv ℚ 2 (x * y)).1 =
      (AdelicGLn.prodEquiv ℚ 2 x).1 * (AdelicGLn.prodEquiv ℚ 2 y).1 := by
    rw [map_mul]; rfl
  change Matrix.GeneralLinearGroup.map RationalIdeles.realEquiv.toRingHom _ =
    Matrix.GeneralLinearGroup.map RationalIdeles.realEquiv.toRingHom _ *
    Matrix.GeneralLinearGroup.map RationalIdeles.realEquiv.toRingHom _
  rw [h, map_mul]
end GlobalTheory.CompanionTheory.GL2Factorization.PT
