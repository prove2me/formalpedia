-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.card_quot_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:39:02.239705+00:00
-- url     : https://prove2.me/submissions/337fe39c-aabc-4c32-a030-f9f058f3bd26

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Theorems.hex_7f.hex_11.Thm_Formalism_MainNotions_Gaps_LevGap_liesOver_of_natCast_mem
import Theorems.hex_4b.hex_e5.Thm_Formalism_MainNotions_Gaps_LevGap_ram_inertia_of_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped Pointwise
variable {K : Type} [Field K] [NumberField K]
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (p : ℕ) (hp : p.Prime)
    (hs : {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}.ncard = Module.finrank ℚ K)
    (v : HeightOneSpectrum (𝓞 K)) (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    Nat.card (𝓞 K ⧸ v.asIdeal) = p := by
  have := v.isPrime
  have := liesOver_of_natCast_mem p hp v hv
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hpI : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hpZ.ne_zero).2 hpZ
  have hpM : (Ideal.span {(p : ℤ)}).IsMaximal :=
    hpI.isMaximal (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hpZ.ne_zero)
  have h1 : Ideal.absNorm v.asIdeal = p ^ ((Ideal.span {(p : ℤ)}).inertiaDeg' v.asIdeal) :=
    Ideal.absNorm_eq_pow_inertiaDeg' v.asIdeal hp
  rw [Ideal.inertiaDeg'_eq_inertiaDeg (Ideal.span {(p : ℤ)}) v.asIdeal,
    (ram_inertia_of_split p hp hs v hv).2, pow_one, Ideal.absNorm_apply, Submodule.cardQuot_apply] at h1
  exact h1
end Formalism.MainNotions.Gaps.LevGap
