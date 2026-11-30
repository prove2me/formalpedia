-- Prove2me | solution 1 for GroundTheory.Global.AdeleBaseChange.comap_eq_inv_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:03:35.032394+00:00
-- url     : https://prove2.me/submissions/5105c284-de2f-4098-aedd-a64f4f160b7a

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places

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
open IsDedekindDomain NumberField
open scoped NumberField.AdeleRing NumberField.LiesOver
noncomputable section
open GroundTheory.Global.AdeleBaseChange
variable {L L' : Type*} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
variable {M M' : Type*} [Field M] [NumberField M] [Field M'] [NumberField M']
variable {K : Type*} [Field K] [NumberField K] [Algebra K M]
omit [NumberField K] [NumberField M]
namespace GroundTheory.Global.AdeleBaseChange
theorem _root_.solution (σ : M ≃ₐ[K] M) (w' : InfinitePlace M) :
    w'.comap ((σ : M ≃+* M) : M →+* M) = σ⁻¹ • w' := by
  ext y
  rw [InfinitePlace.comap_apply, InfinitePlace.smul_apply]
  rfl
end GroundTheory.Global.AdeleBaseChange
