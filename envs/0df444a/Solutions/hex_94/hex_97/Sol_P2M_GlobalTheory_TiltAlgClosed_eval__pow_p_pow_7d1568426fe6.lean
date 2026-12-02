-- Prove2me | solution 1 for P2M_GlobalTheory_TiltAlgClosed_eval__pow_p_pow_7d1568426fe6
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:14:34.78371+00:00
-- url     : https://prove2.me/submissions/40dfbaf5-cf09-419d-923d-69b86357382c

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
theorem _root_.solution (P : (PreTilt O p)[X]) (k n : ℕ) (x : ModP O p)
    (hx : P.eval₂ (PreTilt.coeff (n + k)) x = 0) :
    P.eval₂ (PreTilt.coeff n) (x ^ p ^ k) = 0  := by
  induction k generalizing n with
  | zero => simpa using hx
  | succ k ih =>
    have h1 : P.eval₂ (PreTilt.coeff (n + 1)) (x ^ p ^ k) = 0 := ih (n + 1) (by rw [show n + 1 + k = n + (k + 1) by omega]; exact hx)
    have h := Polynomial.hom_eval₂ P (PreTilt.coeff (n + 1)) (frobenius (ModP O p) p) (x ^ p ^ k)
    have hc : (frobenius (ModP O p) p).comp (PreTilt.coeff (n + 1)) = PreTilt.coeff n := by
      ext f
      simpa [frobenius_def] using PreTilt.coeff_pow_p O p n f
    rw [hc, h1] at h
    have h2 : (frobenius (ModP O p) p) (x ^ p ^ k) = x ^ p ^ (k + 1) := by
      rw [frobenius_def, ← pow_mul, ← pow_succ]
    rw [h2] at h
    simpa [zero_pow (Fact.out (p := p.Prime)).ne_zero] using h.symm



