-- Prove2me | solution 1 for GlobalTheory.IoInj.idem_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:06:54.540255+00:00
-- url     : https://prove2.me/submissions/5ca5d85d-6346-485c-ab0e-c5edb4318483

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IoInj
open PowerSeries
variable {A E B W ι : Type} [CommRing A] [CommRing E] [CommRing B] [CommRing W] [Fintype ι]
namespace GlobalTheory.IoInj
theorem _root_.solution {R : Type} [CommRing R] {e : R} (he : e * e = e) (h : e ∈ Ideal.jacobson (⊥ : Ideal R)) :
    e = 0 := by
  have hu := Ideal.mem_jacobson_bot.mp h (-1)
  apply hu.mul_right_eq_zero.mp
  linear_combination -he
end GlobalTheory.IoInj
