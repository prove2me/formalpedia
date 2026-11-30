-- Prove2me | solution 1 for GroundTheory.Global.IdeleNorm.eventually_ramificationIdx_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:59:33.392688+00:00
-- url     : https://prove2.me/submissions/564e4ddc-bafc-4b80-958b-25270901fc46

import Mathlib
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField Filter
open AdeleBaseChange SemiLocal
noncomputable section
open GroundTheory.Global.IdeleNorm
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
attribute [local instance] FractionRing.liftAlgebra
variable (K L)
namespace GroundTheory.Global.IdeleNorm
theorem _root_.solution :
    ∀ᶠ w : HeightOneSpectrum (𝓞 L) in cofinite, w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  rw [eventually_cofinite]
  refine (Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 K) (B := 𝓞 L))).subset
    fun w hw ↦ ?_
  by_contra h
  have := w.isPrime
  have := not_dvd_differentIdeal_iff.1 h
  exact hw (Ideal.ramificationIdx_eq_one w.asIdeal (𝓞 K))
end GroundTheory.Global.IdeleNorm
