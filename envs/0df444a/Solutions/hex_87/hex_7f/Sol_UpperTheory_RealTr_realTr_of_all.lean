-- Prove2me | solution 1 for UpperTheory.RealTr.realTr_of_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:58:19.619129+00:00
-- url     : https://prove2.me/submissions/fc4df080-2acc-4e5f-a7b8-eaf8f161fbaa

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_0d.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_RealTrOfAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary
open scoped InnerProductSpace ComplexConjugate ContDiff
open UpperTheory UpperTheory.RealTr
open PositivityTheory.RgTw (Mat G th IsThetaOp)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace UpperTheory.RealTr
theorem _root_.solution (hP : TrPass) (hB : Bridge) (hC : CoreAll) (reg : Bool) : RealTr reg := by
  intro n lam hlam _ E T hT _ _ μ _ U _ _ _ π A hu hirr hth hA2 hinf ⟨t, ht, ht0⟩
  obtain ⟨V, E1, E2, σ, A', hcore, hfin, hne, htr⟩ := hB n lam U π A hu hirr hth hA2 hinf E T hT.1
  obtain ⟨s, hs, hst⟩ := hC n lam hlam E T hT V E1 E2 σ A' hcore hfin
    (hne ((Submodule.ne_bot_iff _).2 ⟨t, ht, ht0⟩))
  refine ⟨s, hs, fun k val T' hk => ?_⟩
  have h := hP n lam E T hT μ U π A hu hirr hth hA2 hinf k val T' hk
  rwa [htr, hst, mul_comm] at h
end UpperTheory.RealTr
