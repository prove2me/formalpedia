-- Prove2me | solution 1 for GlobalTheory.T.ker_fontaineTheta_eq_span_of_distinguished
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:16:48.48858+00:00
-- url     : https://prove2.me/submissions/65b20a13-2e9f-4ed3-a43c-51bdcf070b6d

import Mathlib
import Definitions.hex_ef.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerFontaineThetaEqSpanOfDistinguished
import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_26.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerFontaineThetaEqSpanOfDistinguishedStatement
import Theorems.hex_97.hex_5d.Thm_GlobalTheory_ker_fontaineTheta_eq_span_of_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal WittVector
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R], IsSMulRegular R (p : R) → ∀ ξ : WittVector p (PreTilt R p), fontaineTheta R p ξ = 0 → (∀ c : PreTilt R p, PreTilt.coeff 0 c = 0 → WittVector.constantCoeff ξ ∣ c) → RingHom.ker (fontaineTheta R p) = Ideal.span {ξ} := by
  first | exact @GlobalTheory.ker_fontaineTheta_eq_span_of_dvd | exact GlobalTheory.ker_fontaineTheta_eq_span_of_dvd | (intros; apply GlobalTheory.ker_fontaineTheta_eq_span_of_dvd <;> assumption)
end _root_.GlobalTheory.T
