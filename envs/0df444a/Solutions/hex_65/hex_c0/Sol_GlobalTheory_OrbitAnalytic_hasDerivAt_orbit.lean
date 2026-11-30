-- Prove2me | solution 1 for GlobalTheory.OrbitAnalytic.hasDerivAt_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:01:58.975001+00:00
-- url     : https://prove2.me/submissions/c5a77e8b-0368-466a-97cf-3490788df627

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_53.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnalyticOnNhdOrbitOfDerivSeqNormEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open Filter Topology
open GlobalTheory GlobalTheory.OrbitAnalytic
namespace GlobalTheory.OrbitAnalytic
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U : ℝ → H →L[ℂ] H) (hU : ∀ s t, U (s + t) = U s * U t) (v v' : H)
    (h : HasDerivAt (fun t : ℝ => U t v) v' 0) (t : ℝ) :
    HasDerivAt (fun t : ℝ => U t v) (U t v') t := by
  have h0 : HasDerivAt (fun s : ℝ => U t (U s v)) (U t v') (t - t) := by
    rw [sub_self]
    exact ((U t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  refine (h0.comp_sub_const t t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  show U x v = U t (U (x - t) v)
  rw [← ContinuousLinearMap.mul_apply, ← hU]
  congr 2
  ring
end GlobalTheory.OrbitAnalytic
