-- Prove2me | solution 1 for GlobalTheory.T.isArtinianRing_kummerAdjoinRoot_quotient_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:43:51.30415+00:00
-- url     : https://prove2.me/submissions/ccf1f73c-6b8c-4436-8439-903481e49507

import Mathlib
import Definitions.hex_4e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingKummerAdjoinRootQuotientRoot
import Mathlib
import Definitions.hex_c0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingKummerAdjoinRootQuotientRootStatement
import Theorems.hex_61.hex_5d.Thm_GlobalTheory_artinian_quot_root_adjoin_kummer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (ϖ : A) (u : Aˣ) (m k : ℕ), Irreducible ϖ → IsUnit (m : A) → 0 < k → IsArtinianRing (AdjoinRoot (Polynomial.X ^ k - Polynomial.C (AdjoinRoot.of (Polynomial.X ^ m - Polynomial.C (u : A) : Polynomial A) ϖ * AdjoinRoot.root (Polynomial.X ^ m - Polynomial.C (u : A) : Polynomial A)) : Polynomial (AdjoinRoot (Polynomial.X ^ m - Polynomial.C (u : A) : Polynomial A))) ⧸ Ideal.span {AdjoinRoot.root (Polynomial.X ^ k - Polynomial.C (AdjoinRoot.of (Polynomial.X ^ m - Polynomial.C (u : A) : Polynomial A) ϖ * AdjoinRoot.root (Polynomial.X ^ m - Polynomial.C (u : A) : Polynomial A)) : Polynomial (AdjoinRoot (Polynomial.X ^ m - Polynomial.C (u : A) : Polynomial A)))}) := by
  first | (exact @GlobalTheory.artinian_quot_root_adjoin_kummer) | (exact GlobalTheory.artinian_quot_root_adjoin_kummer) | (intros; apply GlobalTheory.artinian_quot_root_adjoin_kummer  <;> assumption)
end _root_.GlobalTheory.T
