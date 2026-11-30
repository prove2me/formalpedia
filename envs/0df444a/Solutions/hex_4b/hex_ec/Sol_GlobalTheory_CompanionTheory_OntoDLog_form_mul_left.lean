-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoDLog.form_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:45:57.594136+00:00
-- url     : https://prove2.me/submissions/5bc09e5f-6493-47b7-9913-c13d4d1e86df

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_a5.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsEqSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoDLog
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
namespace GlobalTheory.CompanionTheory.OntoDLog
theorem _root_.solution {a : ℕ} (c g₀ : A) (g : Fin a → A) :
    form K (c * g₀) g = c • form K g₀ g := by
  simp only [form, mul_smul]
end GlobalTheory.CompanionTheory.OntoDLog
