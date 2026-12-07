-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.chC_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:00:01.323618+00:00
-- url     : https://prove2.me/submissions/cb6469c9-77eb-49f0-91b0-9a3c6957adfd

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_6a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementFunctionalEquation
import Theorems.hex_0d.hex_79.Thm_GlobalTheory_CompanionTheory_GodementFE_e_ne
import Theorems.hex_d2.hex_0f.Thm_GlobalTheory_CompanionTheory_GodementFE_r_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE
namespace GlobalTheory.CompanionTheory.GodementFE
theorem _root_.solution (p q : ℤ) (s s' : ℂ) (a : ℂˣ) :
    chC p s a * chC q s' a = chC (p + q) (s + s') a := by
  unfold chC
  rw [zpow_add₀ (e_ne a), Complex.cpow_add _ _ (r_ne a)]
  ring
end GlobalTheory.CompanionTheory.GodementFE
