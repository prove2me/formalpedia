-- Prove2me | solution 1 for GlobalTheory.IoInj.mem_jac_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:53.524642+00:00
-- url     : https://prove2.me/submissions/0bae3c5c-7962-4927-b44d-87785b7340c2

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
theorem _root_.solution {R : Type} [CommRing R] {t u : R} (hu : IsUnit u) {n : ℕ}
    (h : u * t ^ n ∈ Ideal.jacobson (⊥ : Ideal R)) (hn : n ≠ 0) : t ∈ Ideal.jacobson (⊥ : Ideal R) := by
  rw [Ideal.jacobson, Ideal.mem_sInf] at h ⊢
  intro J hJ
  haveI := hJ.2.isPrime
  exact Ideal.IsPrime.mem_of_pow_mem inferInstance n ((Ideal.unit_mul_mem_iff_mem J hu).mp (h hJ))
end GlobalTheory.IoInj
