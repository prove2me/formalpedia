-- Prove2me | solution 1 for P2M_GlobalTheory_TiltAlgClosed_eval__pow_p_93bbff49e0a3
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:10:40.336025+00:00
-- url     : https://prove2.me/submissions/833c57a0-29e4-43bd-b20c-5a019ba2c79a

import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
theorem _root_.solution (P : (PreTilt O p)[X]) (n : ℕ) (x : ModP O p)
    (hx : P.eval₂ (PreTilt.coeff (n + 1)) x = 0) :
    P.eval₂ (PreTilt.coeff n) (x ^ p) = 0  := by
  classical
  have h := Polynomial.hom_eval₂ P (PreTilt.coeff (n + 1)) (frobenius (ModP O p) p) x
  have hc : (frobenius (ModP O p) p).comp (PreTilt.coeff (n + 1)) = PreTilt.coeff n := by
    ext f
    simpa [frobenius_def] using PreTilt.coeff_pow_p O p n f
  rw [hc, hx] at h
  simpa [frobenius_def, zero_pow (Fact.out (p := p.Prime)).ne_zero] using h.symm



