-- Prove2me | solution 1 for GlobalTheory.T.aestronglyMeasurable_whittaker_diag_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:37:12.221433+00:00
-- url     : https://prove2.me/submissions/36223e12-5d0b-4d3c-812a-57316fbca1bc

import Mathlib
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_dc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnitsStatement
import Theorems.hex_f2.hex_ae.Thm_GlobalTheory_CompanionTheory_GodementFE_aestronglyMeasurable_whittakerGL2_diag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : ℕ) (f : SchwartzMap (Fin 2 → ℂ) ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ),
    AEStronglyMeasurable (fun a : ℂˣ => W2 k f (d2 a * g)) mulC := by
  first | exact @GlobalTheory.CompanionTheory.GodementFE.aestronglyMeasurable_whittakerGL2_diag | exact GlobalTheory.CompanionTheory.GodementFE.aestronglyMeasurable_whittakerGL2_diag | (intros; apply GlobalTheory.CompanionTheory.GodementFE.aestronglyMeasurable_whittakerGL2_diag <;> assumption)
end _root_.GlobalTheory.T
