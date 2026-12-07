-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.measurable_chC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:33:34.659594+00:00
-- url     : https://prove2.me/submissions/af25025a-1c4d-4d20-8639-2c9c466914c8

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_6a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementFunctionalEquation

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
theorem _root_.solution (p : ℤ) (s : ℂ) : Measurable (chC p s) := by
  have hv : Measurable (Units.val : ℂˣ → ℂ) := val_measEmb.measurable
  unfold chC
  fun_prop
end GlobalTheory.CompanionTheory.GodementFE
