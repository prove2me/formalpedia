-- Prove2me | solution 1 for GroundTheory.Global.IdeleNorm.eventually_map_integerUnitsOver_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:11:05.709394+00:00
-- url     : https://prove2.me/submissions/c616892a-1678-46d2-9efa-20a095b21dec

import Mathlib
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Theorems.hex_b4.hex_cd.Thm_GroundTheory_Global_IdeleNorm_eventually_ramificationIdx_eq_one
import Theorems.hex_4a.hex_d0.Thm_GroundTheory_Global_IdeleNorm_map_integerUnitsOver_eq_of_ramificationIdx_eq_one
import Theorems.hex_32.hex_d5.Thm_GroundTheory_Global_IdeleNorm_eventually_forall_placesOver
import Theorems.hex_4b.hex_6c.Thm_GroundTheory_Global_nonempty_placesOver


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
variable (L)
namespace GroundTheory.Global.IdeleNorm
theorem _root_.solution :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      (integerUnitsOver L v).map (finiteLocalNorm L v) =
        (Submonoid.ofClass (v.adicCompletionIntegers K)).units := by
  refine (eventually_forall_placesOver K (eventually_ramificationIdx_eq_one K L)).mono
    fun v hv ↦ ?_
  obtain ⟨w⟩ := nonempty_placesOver L v
  exact map_integerUnitsOver_eq_of_ramificationIdx_eq_one v w (hv w)
end GroundTheory.Global.IdeleNorm
