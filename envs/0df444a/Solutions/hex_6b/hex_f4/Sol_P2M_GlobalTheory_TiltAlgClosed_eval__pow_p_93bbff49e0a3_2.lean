-- Prove2me | solution 2 for P2M_GlobalTheory_TiltAlgClosed_eval__pow_p_93bbff49e0a3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:04:08.912168+00:00
-- url     : https://prove2.me/submissions/608aab42-ebc1-4896-81cc-37b209fe2701

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Ideal
open GlobalTheory GlobalTheory.TiltAlgClosed
variable {O : Type*} (K : Type*) [CommRing O] [IsDomain O] [ValuationRing O] [Field K]
  [IsAlgClosed K] [Algebra O K] [IsFractionRing O K] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : O)]
omit [IsDomain O] [ValuationRing O]
namespace GlobalTheory.TiltAlgClosed
theorem _root_.solution (P : (PreTilt O p)[X]) (n : ℕ) (x : ModP O p)
    (hx : P.eval₂ (PreTilt.coeff (n + 1)) x = 0) :
    P.eval₂ (PreTilt.coeff n) (x ^ p) = 0 := by
  have h := Polynomial.hom_eval₂ P (PreTilt.coeff (n + 1)) (frobenius (ModP O p) p) x
  have hc : (frobenius (ModP O p) p).comp (PreTilt.coeff (n + 1)) =
      (PreTilt.coeff n : PreTilt O p →+* ModP O p) := by
    ext z
    exact PreTilt.coeff_pow_p z n
  rw [hx, map_zero, hc, frobenius_def] at h
  exact h.symm
end GlobalTheory.TiltAlgClosed
