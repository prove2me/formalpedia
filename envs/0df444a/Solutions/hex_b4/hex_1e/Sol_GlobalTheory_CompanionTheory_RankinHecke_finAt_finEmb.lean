-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinHecke.finAt_finEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:38:59.053864+00:00
-- url     : https://prove2.me/submissions/60e8e69b-5314-4845-9c5f-8b14eeedcc54

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_31.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftHeckeEigenvalues
import Theorems.hex_f3.hex_be.Thm_GroundTheory_Automorphic_AutomorphicForm_prodEquiv_finEmb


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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinHecke
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RankinHecke
theorem _root_.solution (y : AdelicGLn.FiniteAdelicGL ℚ 2) (v : Pl) :
    finAt v (finEmb ℚ 2 y) = AdelicGLn.finiteRestrictedEquiv ℚ 2 y v := by
  show (AdelicGLn.finiteRestrictedEquiv ℚ 2 (AdelicGLn.prodEquiv ℚ 2 (finEmb ℚ 2 y)).2) v = _
  rw [prodEquiv_finEmb]
end GlobalTheory.CompanionTheory.RankinHecke
