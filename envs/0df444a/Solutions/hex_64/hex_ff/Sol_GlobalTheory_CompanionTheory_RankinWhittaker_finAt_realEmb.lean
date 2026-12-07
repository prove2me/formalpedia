-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinWhittaker.finAt_realEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:06:45.331779+00:00
-- url     : https://prove2.me/submissions/7715bec8-e1a6-4515-a687-ca42b6067f5c

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_e7.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinEulerProduct
import Theorems.hex_e5.hex_9a.Thm_GlobalTheory_CompanionTheory_RankinWhittaker_prodEquiv_realEmb
import Theorems.hex_d6.hex_d7.Thm_GroundTheory_Automorphic_GL2Classical_prodEquiv_realEmb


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
open GroundTheory.Automorphic.GL2Classical (realEmb realPart)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3 Ad3.R
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinWhittaker
namespace GlobalTheory.CompanionTheory.RankinWhittaker
theorem _root_.solution (x : GL (Fin 2) ℝ) (v : Pl) : finAt v (realEmb x) = 1 := by
  have e : (AdelicGLn.prodEquiv ℚ 2 (realEmb x)).2 = 1 := by
    rw [prodEquiv_realEmb]
  change (AdelicGLn.finiteRestrictedEquiv ℚ 2 (AdelicGLn.prodEquiv ℚ 2 (realEmb x)).2) v = 1
  rw [e, map_one]
  rfl
end GlobalTheory.CompanionTheory.RankinWhittaker
