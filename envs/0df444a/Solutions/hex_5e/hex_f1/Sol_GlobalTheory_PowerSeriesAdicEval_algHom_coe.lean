-- Prove2me | solution 1 for GlobalTheory.PowerSeriesAdicEval.algHom_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:02:34.674149+00:00
-- url     : https://prove2.me/submissions/05a6e87f-5ff2-430a-b373-b07fc3752144

import Mathlib
import Definitions.hex_ac.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfIsHausdorff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PowerSeriesAdicEval
open PowerSeries
namespace GlobalTheory.PowerSeriesAdicEval
theorem _root_.solution {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (f : PowerSeries R →ₐ[R] A) (p : Polynomial R) :
    f (p : PowerSeries R) = Polynomial.aeval (f PowerSeries.X) p := by
  have : f.comp (Polynomial.coeToPowerSeries.algHom R) = Polynomial.aeval (f PowerSeries.X) := by
    apply Polynomial.algHom_ext
    simp
  have h := DFunLike.congr_fun this p
  simpa using h
end GlobalTheory.PowerSeriesAdicEval
