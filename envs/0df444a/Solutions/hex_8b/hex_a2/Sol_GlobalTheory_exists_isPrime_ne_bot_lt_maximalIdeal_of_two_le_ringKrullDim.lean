-- Prove2me | solution 1 for GlobalTheory.exists_isPrime_ne_bot_lt_maximalIdeal_of_two_le_ringKrullDim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:47:09.33121+00:00
-- url     : https://prove2.me/submissions/662e0161-6aea-4093-b252-c65995409939

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFree
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_4e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoOfIsIntegrallyClosedOfIsRegularLoca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (R : Type) [CommRing R]
    [IsLocalRing R] (h : 2 ≤ ringKrullDim R) :
    ∃ q : Ideal R, q.IsPrime ∧ q ≠ ⊥ ∧ q < maximalIdeal R := by
  obtain ⟨l, hl⟩ : ∃ l : LTSeries (PrimeSpectrum R), l.length = 2 :=
    Order.le_krullDim_iff.mp (by exact_mod_cast h)
  let i0 : Fin l.length := ⟨0, by omega⟩
  let i1 : Fin l.length := ⟨1, by omega⟩
  have h01 : l i0.succ = l i1.castSucc := congrArg l (Fin.ext rfl)
  have s0 := l.step i0
  have s1 := l.step i1
  rw [h01] at s0
  refine ⟨(l i1.castSucc).asIdeal, (l i1.castSucc).isPrime, ?_, ?_⟩
  · intro h0
    have : (l i0.castSucc).asIdeal < (l i1.castSucc).asIdeal := s0
    rw [h0] at this
    exact not_lt_bot this
  · exact lt_of_lt_of_le (show (l i1.castSucc).asIdeal < (l i1.succ).asIdeal from s1)
      (le_maximalIdeal (l i1.succ).isPrime.ne_top)
end GlobalTheory
