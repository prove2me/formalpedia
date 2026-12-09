-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.symP_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T18:42:16.306104+00:00
-- url     : https://prove2.me/submissions/9bbd0437-b103-4f15-9ca8-6dc777e3be3c

import Definitions.hex_eb.hex_49.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemRed
import Definitions.hex_61.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aMonomial
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution (p : ℕ) {n' m r K : ℕ} [NeZero n'] (O : Type) [CommRing O] [IsDomain O] (hk : m + 1 = r + K)
    (hrk : r ≤ m + 1) (F : Frames n' r) (c' Q : ℕ) (P : RRing O n' (r + K)) :
    symP p O hk hrk F c' Q P = ∑ ga ∈ (SPR O p F hrk c' Q).support,
      algebraMap O (KK O) ((SPR O p F hrk c' Q).coeff ga) •
        MvPolynomial.map (algebraMap O (KK O)) (rename (castV hk) P * monomial ga 1) := by
  unfold symP
  conv_lhs => rw [(SPR O p F hrk c' Q).as_sum]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun ga _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, ← MvPolynomial.map_C, ← map_mul]
  congr 1
  rw [show (monomial ga) ((SPR O p F hrk c' Q).coeff ga) = C ((SPR O p F hrk c' Q).coeff ga) * monomial ga 1 by
    rw [C_mul_monomial, mul_one]]
  ring
end Formalism.MainNotions.TestSideWords
