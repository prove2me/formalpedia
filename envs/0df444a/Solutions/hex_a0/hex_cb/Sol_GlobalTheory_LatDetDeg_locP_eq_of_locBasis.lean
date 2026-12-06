-- Prove2me | solution 1 for GlobalTheory.LatDetDeg.locP_eq_of_locBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:57:18.907637+00:00
-- url     : https://prove2.me/submissions/ccb50252-3ec9-4b64-9aaa-321dae4cf7ce

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_c0.hex_d2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LcvBasis
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDeterminantLineTwoHermitianLattices
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatDetDeg
open NumberField IsDedekindDomain Module Formalism.BasicNotions GlobalTheory.FlatLine
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.LatDetDeg
theorem _root_.solution {𝔓 : HeightOneSpectrum (𝓞 K)} {L : Submodule (𝓞 K) (Fin n → K)} {m : ℕ}
    {b : Fin m → Fin n → K} (hb : GlobalTheory.PtDeg.LocBasis 𝔓 L b) :
    Formalism.HermitianLatticesTheory.localization₂ 𝔓.asIdeal L = Formalism.HermitianLatticesTheory.localization₂ 𝔓.asIdeal (Submodule.span (𝓞 K) (Set.range b)) := by
  ext x
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨d, hd, hdx⟩ := hb.2.2 _ hx
    exact ⟨d * s, fun h ↦ (𝔓.isPrime.mem_or_mem h).elim hd hs, by rw [mul_smul]; exact hdx⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨s, hs, Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hb.1 i) hx⟩
end GlobalTheory.LatDetDeg
