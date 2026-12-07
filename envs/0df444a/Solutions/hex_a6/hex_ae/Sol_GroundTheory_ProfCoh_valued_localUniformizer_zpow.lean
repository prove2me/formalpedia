-- Prove2me | solution 1 for GroundTheory.ProfCoh.valued_localUniformizer_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:53:59.665489+00:00
-- url     : https://prove2.me/submissions/bac27340-077a-4efc-98fb-14cbac25ccbe

import Mathlib
import Definitions.hex_19.hex_c7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSUnram
import Definitions.hex_29.hex_cc.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSPresentation
import Theorems.hex_46.hex_74.Thm_GroundTheory_ProfCoh_valued_localUniformizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup Function
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
namespace GroundTheory.ProfCoh
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (k : ℤ) :
    Valued.v (((localUniformizer v ^ k : (v.adicCompletion K)ˣ)) : v.adicCompletion K) =
      WithZero.exp (-k) := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, valued_localUniformizer, ← WithZero.exp_zsmul,
    smul_neg, zsmul_one, Int.cast_id]
end GroundTheory.ProfCoh
