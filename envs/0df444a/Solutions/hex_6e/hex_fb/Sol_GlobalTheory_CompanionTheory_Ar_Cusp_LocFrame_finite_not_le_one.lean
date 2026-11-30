-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.finite_not_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:17:05.497694+00:00
-- url     : https://prove2.me/submissions/090562ce-3b28-4bd4-9035-cb85a8ac2848

import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_28.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeLocalization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
theorem _root_.solution (a : L) : {w : FinitePlace L | ¬ w a ≤ 1}.Finite := by
  by_cases ha : a = 0
  · subst ha
    refine Set.finite_empty.subset fun w hw => hw ?_
    rw [map_zero]
    exact zero_le_one
  · refine (FinitePlace.mulSupport_finite ha).subset fun w hw => ?_
    intro h
    exact hw (le_of_eq h)
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
