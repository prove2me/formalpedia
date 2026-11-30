-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HaarUJ.haar_rinv_UJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:57:14.078727+00:00
-- url     : https://prove2.me/submissions/cf815b73-62e5-41e1-88bc-ec8ca79f63a2

import Mathlib
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_8b.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarRinvUJ
import Theorems.hex_26.hex_62.Thm_Formalism_REAL_indefinite_unitary_unimodular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HaarUJ
namespace GlobalTheory.CompanionTheory.HaarUJ
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (μ : Measure (Formalism.REAL.UJ ε)) [μ.IsHaarMeasure],
    μ.IsMulRightInvariant := by
  intro n ε μ _
  have hν : (Formalism.REAL.muG ε).IsMulRightInvariant := ⟨fun g => Formalism.REAL.indefinite_unitary_unimodular n ε g⟩
  have hμ : μ = Measure.haarScalarFactor μ (Formalism.REAL.muG ε) • Formalism.REAL.muG ε :=
    Measure.isMulLeftInvariant_eq_smul μ (Formalism.REAL.muG ε)
  refine ⟨fun g => ?_⟩
  rw [hμ, Measure.map_smul, map_mul_right_eq_self]
end GlobalTheory.CompanionTheory.HaarUJ
